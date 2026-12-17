import CorePairing

/-! First variation of the integrated quadratic form. The energy is written
using the actual L² pairing, and the metric block is identified with the
gradient energy by integration by parts. -/

noncomputable section

open scoped RealInnerProductSpace
open Graviton.Axis

namespace Graviton.SchwartzFourier

private def dLin (i : Axis) : V →ₗ[ℂ] V where
  toFun := dV i
  map_add' f g := Subtype.ext (map_add (partialD i) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (partialD i) c f.val)

private def nLin (R : ℝ) (hR : R ≠ 0) : V →ₗ[ℂ] V where
  toFun := nV R
  map_add' := (ballOps R hR).n_add
  map_smul' c f := by
    apply Subtype.ext
    change lapseMul R (c • f.val) = c • lapseMul R f.val
    simp only [lapseMul, quadSum, map_smul, ← smul_add]
    rw [smul_comm (-(1 / (2 * (R : ℂ)))) c, smul_comm ((R : ℂ) / 2) c, ← smul_add]

private def invLin : V →ₗ[ℂ] V where
  toFun := inverseNegativeLap
  map_add' := inverseNegativeLap_add
  map_smul' c f := by
    apply negativeLapV_injective
    change negativeLapV (inverseNegativeLap (c • f)) = negativeLapLin (c • inverseNegativeLap f)
    rw [negativeLapV_inverse, map_smul]
    change c • f = c • negativeLapV (inverseNegativeLap f)
    rw [negativeLapV_inverse]

def metricLin (R : ℝ) (hR : R ≠ 0) : V →ₗ[ℂ] V :=
  -((dLin .x).comp ((nLin R hR).comp (dLin .x)) +
    (dLin .y).comp ((nLin R hR).comp (dLin .y)) +
    (dLin .z).comp ((nLin R hR).comp (dLin .z)))

def momentumLin (R : ℝ) (hR : R ≠ 0) : V →ₗ[ℂ] V :=
  nLin R hR - (1 / (R : ℂ)) • invLin

/-- The real L² form of the weighted derivative block is symmetric. -/
theorem metricLin_symmetric (R : ℝ) (hR : R ≠ 0) (f g : V) :
    vpair f (metricLin R hR g) = vpair g (metricLin R hR f) := by
  have hf := vpair_weighted R f g
  have hg := vpair_weighted R g f
  change _ = vpair f (metricLin R hR g) at hf
  change _ = vpair g (metricLin R hR f) at hg
  rw [← hf, ← hg]
  have he (i : Axis) : vpair (dV i f) (nV R (dV i g)) =
      vpair (dV i g) (nV R (dV i f)) :=
    (vpair_lapse R hR _ _).trans (pairing_comm _ _)
  simp only [he]

private theorem vp_comm (f g : V) : vpair f g = vpair g f := pairing_comm _ _
private theorem vp_add (f g h : V) : vpair f (g + h) = vpair f g + vpair f h :=
  pairing_add_right _ _ _
private theorem vp_sub (f g h : V) : vpair f (g - h) = vpair f g - vpair f h := by
  rw [sub_eq_add_neg, vp_add]
  have hz : vpair f (-h) = -vpair f h := pairing_neg_right _ _
  rw [hz, sub_eq_add_neg]

theorem momentumLin_symmetric (R : ℝ) (hR : R ≠ 0) (f g : V) :
    vpair f (momentumLin R hR g) = vpair g (momentumLin R hR f) := by
  change vpair f (nV R g - (1 / (R : ℂ)) • inverseNegativeLap g) =
    vpair g (nV R f - (1 / (R : ℂ)) • inverseNegativeLap f)
  have hr : 1 / (R : ℂ) = ((1 / R : ℝ) : ℂ) := by push_cast; rfl
  rw [vp_sub, vp_sub, hr, vpair_real_smul, vpair_real_smul]
  have ha : vpair f (nV R g) = vpair g (nV R f) :=
    (vpair_lapse R hR f g).trans (vp_comm _ _)
  have hb : vpair f (inverseNegativeLap g) = vpair g (inverseNegativeLap f) :=
    (vpair_inverseLap f g).trans (vp_comm _ _)
  rw [ha, hb]

def shift (f df : V) (t : ℝ) : V := f + (t : ℂ) • df

private theorem pair_shift_deriv (f df g dg : V) :
    HasDerivAt (fun t : ℝ => vpair (shift f df t) (shift g dg t))
      (vpair f dg + vpair df g) 0 := by
  have ha : HasDerivAt (fun t : ℝ => intoL2 f.val + t • intoL2 df.val) (intoL2 df.val) 0 := by
    simpa [id_def, add_comm] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (intoL2 df.val)).add_const (intoL2 f.val))
  have hb : HasDerivAt (fun t : ℝ => intoL2 g.val + t • intoL2 dg.val) (intoL2 dg.val) 0 := by
    simpa [id_def, add_comm] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (intoL2 dg.val)).add_const (intoL2 g.val))
  have hc := HasDerivAt.inner ℝ ha hb
  have he (u du : V) (t : ℝ) : intoL2 (shift u du t).val =
      intoL2 u.val + t • intoL2 du.val := by
    change intoL2 (u.val + (t : ℂ) • du.val) = _
    rw [map_add, intoL2_smulReal]
  simpa only [vpair, pairing, he, zero_smul, add_zero] using hc

private theorem quadratic_deriv (A : V →ₗ[ℂ] V) (f df : V)
    (hA : ∀ f g, vpair f (A g) = vpair g (A f)) :
    HasDerivAt (fun t : ℝ => vpair (shift f df t) (A (shift f df t)))
      (2 * vpair df (A f)) 0 := by
  have he (t : ℝ) : A (shift f df t) = shift (A f) (A df) t := by
    simp only [shift, map_add, map_smul]
  have hd := pair_shift_deriv f df (A f) (A df)
  have hr : vpair f (A df) + vpair df (A f) = 2 * vpair df (A f) := by
    rw [hA f df]
    ring
  simpa only [he, hr] using hd

def tensorPair (T U : CoreTensor) : ℝ :=
  Graviton51.sum3 (fun i => Graviton51.sum3 (fun j => vpair (T i j) (U i j)))

def tensorQuadratic (A : V →ₗ[ℂ] V) (T : CoreTensor) : ℝ :=
  tensorPair T (fun i j => A (T i j))

def tensorShift (T S : CoreTensor) (t : ℝ) : CoreTensor := fun i j => shift (T i j) (S i j) t

private theorem sum3_deriv (f : Axis → ℝ → ℝ) (g : Axis → ℝ)
    (h : ∀ i, HasDerivAt (f i) (g i) 0) :
    HasDerivAt (fun t => Graviton51.sum3 (fun i => f i t)) (Graviton51.sum3 g) 0 :=
  ((h .x).add (h .y)).add (h .z)

theorem tensor_quadratic_deriv (A : V →ₗ[ℂ] V) (T S : CoreTensor)
    (hA : ∀ f g, vpair f (A g) = vpair g (A f)) :
    HasDerivAt (fun t : ℝ => tensorQuadratic A (tensorShift T S t))
      (2 * tensorPair S (fun i j => A (T i j))) 0 := by
  have hh (i j : Axis) := quadratic_deriv A (T i j) (S i j) hA
  have hs := sum3_deriv
    (fun i t => Graviton51.sum3 (fun j => vpair (shift (T i j) (S i j) t)
      (A (shift (T i j) (S i j) t))))
    (fun i => Graviton51.sum3 (fun j => 2 * vpair (S i j) (A (T i j))))
    (fun i => sum3_deriv _ _ (hh i))
  convert hs using 1
  simp only [tensorPair, Graviton51.sum3]
  ring

def quadraticEnergy (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (h p : CoreTensor) : ℝ :=
  κ * ((1 / 4) * tensorQuadratic (metricLin R hR) h + tensorQuadratic (momentumLin R hR) p)

def metricDensityIntegral (R : ℝ) (h : CoreTensor) : ℝ :=
  Graviton51.sum3 (fun i => Graviton51.sum3 (fun j =>
    Graviton51.sum3 (fun k => vpair (dV k (h i j)) (nV R (dV k (h i j))))))

def momentumDensityIntegral (R : ℝ) (p : CoreTensor) : ℝ :=
  tensorPair p (fun i j => nV R (p i j))

def inverseDensityIntegral (R : ℝ) (p : CoreTensor) : ℝ :=
  tensorPair p (fun i j => cV R (inverseNegativeLap (p i j)))

/-- Identifies the form being differentiated with the three integrated blocks
of the paper. The inverse here is D⁻², so the Δ⁻¹ block has a minus sign. -/
theorem quadraticEnergy_integrated (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (h p : CoreTensor) :
    quadraticEnergy R hR κ h p =
      κ * ((1 / 4) * metricDensityIntegral R h + momentumDensityIntegral R p -
        inverseDensityIntegral R p) := by
  have hm (f g : V) : vpair f (metricLin R hR g) =
      Graviton51.sum3 (fun i => vpair (dV i f) (nV R (dV i g))) :=
    (vpair_weighted R f g).symm
  have hp (f g : V) : vpair f (momentumLin R hR g) =
      vpair f (nV R g) - vpair f (cV R (inverseNegativeLap g)) := vp_sub _ _ _
  simp only [quadraticEnergy, tensorQuadratic, tensorPair, metricDensityIntegral, momentumDensityIntegral,
    inverseDensityIntegral, hm, hp, Graviton51.sum3]
  ring

/-- Actual directional derivative of the integrated quadratic energy at zero.
The two blocks are the L² pairings with ½ L_N h and 2(Np − R⁻¹ D⁻²p). -/
theorem quadraticEnergy_firstVariation (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (h p dh dp : CoreTensor) :
    HasDerivAt (fun t : ℝ => quadraticEnergy R hR κ (tensorShift h dh t) (tensorShift p dp t))
      (κ * ((1 / 2) * tensorPair dh (fun i j => metricLin R hR (h i j)) +
        2 * tensorPair dp (fun i j => momentumLin R hR (p i j)))) 0 := by
  have hh := tensor_quadratic_deriv (metricLin R hR) h dh (metricLin_symmetric R hR)
  have hp := tensor_quadratic_deriv (momentumLin R hR) p dp (momentumLin_symmetric R hR)
  have hv := ((hh.const_mul (1 / 4)).add hp).const_mul κ
  convert hv using 1
  ring

#print axioms quadraticEnergy_integrated
#print axioms quadraticEnergy_firstVariation


/-- Same first variation stated directly for the three integrated blocks, with
no use of the operator notation for the input energy. -/
theorem integratedEnergy_firstVariation (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (h p dh dp : CoreTensor) :
    HasDerivAt (fun t : ℝ =>
      κ * ((1 / 4) * metricDensityIntegral R (tensorShift h dh t) +
        momentumDensityIntegral R (tensorShift p dp t) -
        inverseDensityIntegral R (tensorShift p dp t)))
      (κ * ((1 / 2) * tensorPair dh (fun i j => metricLin R hR (h i j)) +
         2 * tensorPair dp (fun i j => momentumLin R hR (p i j)))) 0 := by
  simpa only [quadraticEnergy_integrated] using
    quadraticEnergy_firstVariation R hR κ h p dh dp

#print axioms integratedEnergy_firstVariation

end Graviton.SchwartzFourier
