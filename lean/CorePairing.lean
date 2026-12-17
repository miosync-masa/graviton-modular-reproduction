import HamiltonianFlow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The real L² pairing of the actual Schwartz components. Integration by
parts is over the full spatial slice. Complex notation is used for the Fourier
transform; the energy and variations use the real inner product. -/

noncomputable section

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Graviton.Axis

namespace Graviton.SchwartzFourier

def intoL2 : SMap →L[ℂ] Lp ℂ 2 (volume : Measure Space) :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

def pairing (f g : SMap) : ℝ := ⟪intoL2 f, intoL2 g⟫

private theorem intoL2_ae (f : SMap) :
    (intoL2 f : Space → ℂ) =ᵐ[volume] f := f.coeFn_toLp 2 volume

private theorem inner_ae (f g : SMap) :
    (fun x : Space => ⟪intoL2 f x, intoL2 g x⟫) =ᵐ[volume]
      fun x => ⟪f x, g x⟫ := by
  filter_upwards [intoL2_ae f, intoL2_ae g] with x hf hg
  rw [hf, hg]

theorem pairing_integral (f g : SMap) : pairing f g = ∫ x, ⟪f x, g x⟫ := by
  rw [pairing, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (inner_ae f g)

private theorem integrable_pair (f g : SMap) :
    Integrable (fun x : Space => ⟪f x, g x⟫) volume :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (intoL2 f) (intoL2 g)).congr (inner_ae f g)

theorem pairing_comm (f g : SMap) : pairing f g = pairing g f := by
  exact real_inner_comm (intoL2 g) (intoL2 f)

theorem pairing_add_right (f g h : SMap) : pairing f (g + h) = pairing f g + pairing f h := by
  simp only [pairing, map_add, inner_add_right]

theorem pairing_add_left (f g h : SMap) : pairing (f + g) h = pairing f h + pairing g h := by
  simp only [pairing, map_add, inner_add_left]

theorem pairing_neg_right (f g : SMap) : pairing f (-g) = -pairing f g := by
  simp only [pairing, map_neg, inner_neg_right]

theorem pairing_neg_left (f g : SMap) : pairing (-f) g = -pairing f g := by
  simp only [pairing, map_neg, inner_neg_left]

theorem pairing_partial (f g : SMap) (i : Axis) :
    pairing f (partialD i g) = -pairing (partialD i f) g := by
  rw [pairing_integral, pairing_integral]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (v := basis i)
    (integrable_pair (partialD i f) g) (integrable_pair f (partialD i g))
    (integrable_pair f g) f.differentiable g.differentiable

def vpair (f g : V) : ℝ := pairing f.val g.val

private theorem vpair_add_right (f g h : V) : vpair f (g + h) = vpair f g + vpair f h :=
  pairing_add_right _ _ _
private theorem vpair_add_left (f g h : V) : vpair (f + g) h = vpair f h + vpair g h :=
  pairing_add_left _ _ _
private theorem vpair_neg_right (f g : V) : vpair f (-g) = -vpair f g := pairing_neg_right _ _
private theorem vpair_neg_left (f g : V) : vpair (-f) g = -vpair f g := pairing_neg_left _ _

theorem vpair_partial (f g : V) (i : Axis) :
    vpair f (dV i g) = -vpair (dV i f) g := pairing_partial f.val g.val i

theorem vpair_negativeLap (f g : V) : vpair f (negativeLapV g) = vpair (negativeLapV f) g := by
  simp only [negativeLapV, vpair_neg_right, vpair_neg_left, vpair_add_right, vpair_add_left]
  have he (i : Axis) := vpair_partial f (dV i g) i
  have hf (i : Axis) := vpair_partial (dV i f) g i
  linarith [he x, he y, he z, hf x, hf y, hf z]

theorem vpair_inverseLap (f g : V) :
    vpair f (inverseNegativeLap g) = vpair (inverseNegativeLap f) g := by
  have h := vpair_negativeLap (inverseNegativeLap f) (inverseNegativeLap g)
  rw [negativeLapV_inverse, negativeLapV_inverse] at h
  exact h.symm

/-- Multiplication by a real scalar function is symmetric for the real integral. -/
private theorem real_multiplier_symmetric (f g wf wg : SMap) (q : Space → ℝ)
    (hf : ∀ x, wf x = q x • f x) (hg : ∀ x, wg x = q x • g x) :
    pairing f wg = pairing wf g := by
  rw [pairing_integral, pairing_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hf x, hg x, real_inner_smul_left, real_inner_smul_right]

theorem vpair_lapse (R : ℝ) (hR : R ≠ 0) (f g : V) :
    vpair f (nV R g) = vpair (nV R f) g := by
  apply real_multiplier_symmetric f.val g.val (lapseMul R f.val) (lapseMul R g.val)
    (fun x => (R^2 - ‖x‖^2) / (2 * R))
  · intro x
    rw [lapseMul_radial R hR, Complex.real_smul]
    push_cast
    rfl
  · intro x
    rw [lapseMul_radial R hR, Complex.real_smul]
    push_cast
    rfl

theorem intoL2_smulReal (c : ℝ) (f : SMap) :
    intoL2 ((c : ℂ) • f) = c • intoL2 f := by
  rw [map_smul]
  change (algebraMap ℝ ℂ c) • intoL2 f = c • intoL2 f
  exact IsScalarTower.algebraMap_smul ℂ c (intoL2 f)

theorem vpair_real_smul (c : ℝ) (f g : V) :
    vpair f ((c : ℂ) • g) = c * vpair f g := by
  change pairing f.val ((c : ℂ) • g.val) = _
  simp only [vpair, pairing, intoL2_smulReal, real_inner_smul_right]

theorem vpair_weighted (R : ℝ) (f g : V) :
    vpair (dV .x f) (nV R (dV .x g)) + vpair (dV .y f) (nV R (dV .y g)) +
    vpair (dV .z f) (nV R (dV .z g)) =
    vpair f (-(dV .x (nV R (dV .x g)) + dV .y (nV R (dV .y g)) +
      dV .z (nV R (dV .z g)))) := by
  simp only [vpair_neg_right, vpair_add_right, vpair_partial]
  ring

#print axioms pairing_partial
#print axioms vpair_inverseLap
#print axioms vpair_weighted

end Graviton.SchwartzFourier
