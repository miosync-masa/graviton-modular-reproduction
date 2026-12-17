import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Section5

/-! Fourier symbols on the actual Schwartz space. The transform has mathlib's
2π convention. The sign of the gradient symbol is verified from the theorem
on the Fourier integral of the Fréchet derivative. -/

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open MeasureTheory Complex

namespace Graviton.SchwartzFourier

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev SMap := 𝓢(Space, ℂ)
abbrev STensor := Tensor SMap

def ft : SMap →L[ℂ] SMap := SchwartzMap.fourierTransformCLM ℂ
def directional (v : Space) : SMap →L[ℂ] SMap := SchwartzMap.pderivCLM ℂ v

def symbol (v ξ : Space) : ℂ := (2 * (Real.pi : ℂ) * I) * (⟪v, ξ⟫ : ℂ)

/-- Fourier transform of an actual directional Schwartz derivative. -/
theorem ft_directional (f : SMap) (v ξ : Space) :
    ft (directional v f) ξ = symbol v ξ * ft f ξ := by
  have hd : Integrable (fderiv ℝ (f : Space → ℂ)) := by
    simpa only [SchwartzMap.fderivCLM_apply] using
      (SchwartzMap.fderivCLM ℂ f).integrable (μ := volume)
  change 𝓕 (fun x => fderiv ℝ (f : Space → ℂ) x v) ξ =
    symbol v ξ * 𝓕 (f : Space → ℂ) ξ
  rw [← Real.fourierIntegral_continuousLinearMap_apply hd,
    Real.fourierIntegral_fderiv f.integrable f.differentiable hd]
  have hi : ⟪ξ, v⟫ = ⟪v, ξ⟫ := real_inner_comm v ξ
  simp [VectorFourier.fourierSMulRight_apply, innerSL_apply, symbol, hi,
    Complex.real_smul, smul_eq_mul, mul_assoc]

def index : Axis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

def basis (i : Axis) : Space := EuclideanSpace.single (index i) 1

def partialD (i : Axis) : SMap →L[ℂ] SMap := directional (basis i)

def ftTensor (T : STensor) (ξ : Space) : Tensor ℂ := fun i j => ft (T i j) ξ

def gradSym (w : Vec SMap) (i j : Axis) : SMap := partialD i (w j) + partialD j (w i)

def divergence (T : STensor) (j : Axis) : SMap :=
  partialD .x (T .x j) + partialD .y (T .y j) + partialD .z (T .z j)

def stressTrace (T : STensor) : SMap := T .x .x + T .y .y + T .z .z

def TT (T : STensor) : Prop :=
  (∀ i j, T i j = T j i) ∧ (∀ j, divergence T j = 0) ∧ stressTrace T = 0

def negativeLap (T : STensor) (i j : Axis) : SMap :=
  -(partialD .x (partialD .x (T i j)) + partialD .y (partialD .y (T i j)) +
    partialD .z (partialD .z (T i j)))

def waveNumberSq (ξ : Space) : ℂ :=
  -(symbol (basis .x) ξ * symbol (basis .x) ξ +
    symbol (basis .y) ξ * symbol (basis .y) ξ +
    symbol (basis .z) ξ * symbol (basis .z) ξ)

/-- Two directional differentiations give the Laplacian multiplier. -/
theorem ft_negativeLap (T : STensor) (ξ : Space) (i j : Axis) :
    ftTensor (negativeLap T) ξ i j = waveNumberSq ξ * ftTensor T ξ i j := by
  simp only [ftTensor, negativeLap, map_neg, map_add, SchwartzMap.neg_apply,
    SchwartzMap.add_apply, partialD, ft_directional, waveNumberSq]
  ring

/-- Any unit-direction decomposition of the frequency yields the exact
longitudinal tensor for the Fourier transform of a symmetrized gradient. -/
theorem ft_gradSym (w : Vec SMap) (ξ : Space) (n : Vec ℂ) (factor : ℂ)
    (h : ∀ i, symbol (basis i) ξ = factor * n i) :
    ftTensor (gradSym w) ξ = longitudinal n (fun i => factor * ft (w i) ξ) := by
  funext i j
  simp only [ftTensor, gradSym, map_add, SchwartzMap.add_apply, partialD,
    ft_directional, h, longitudinal]
  ring

/-- A divergence-free, trace-free symmetric Schwartz tensor has transverse
trace-free Fourier components. A nonzero scalar factor is needed to recover
transversality from the divergence symbol. -/
theorem ft_TT (T : STensor) (ξ : Space) (n : Vec ℂ) (factor : ℂ)
    (hfactor : factor ≠ 0) (h : ∀ i, symbol (basis i) ξ = factor * n i) (hT : TT T) :
    (∀ i j, ftTensor T ξ i j = ftTensor T ξ j i) ∧
    (∀ i, row (ftTensor T ξ) n i = 0) ∧
    (∀ j, col (ftTensor T ξ) n j = 0) ∧ tr (ftTensor T ξ) = 0 := by
  have hs : ∀ i j, ftTensor T ξ i j = ftTensor T ξ j i := by
    intro i j
    simp only [ftTensor, hT.1 i j]
  have hc : ∀ j, col (ftTensor T ξ) n j = 0 := by
    intro j
    have hd := congrArg (fun f : SMap => ft f ξ) (hT.2.1 j)
    simp only [divergence, map_add, SchwartzMap.add_apply, partialD, ft_directional,
      h, map_zero, SchwartzMap.zero_apply] at hd
    apply (mul_eq_zero.mp (show factor * col (ftTensor T ξ) n j = 0 from ?_)).resolve_left hfactor
    unfold col dot sum3 ftTensor
    rw [← hd]
    ring
  have hr : ∀ i, row (ftTensor T ξ) n i = 0 := by
    intro i
    have he : row (ftTensor T ξ) n i = col (ftTensor T ξ) n i := by
      change ftTensor T ξ i .x * n .x + ftTensor T ξ i .y * n .y + ftTensor T ξ i .z * n .z =
        ftTensor T ξ .x i * n .x + ftTensor T ξ .y i * n .y + ftTensor T ξ .z i * n .z
      rw [hs i .x, hs i .y, hs i .z]
    rw [he, hc]
  refine ⟨hs, hr, hc, ?_⟩
  have ht := congrArg (fun f : SMap => ft f ξ) hT.2.2
  simpa only [stressTrace, map_add, SchwartzMap.add_apply, map_zero,
    SchwartzMap.zero_apply, tr, sum3, ftTensor] using ht

/-- Pointwise TT projection commutes with the scalar multiplier. In
particular this is the Fourier-symbol commutation with negative Laplacian. -/
theorem project_ft_negativeLap (T : STensor) (ξ : Space) (n : Vec ℂ) (i j : Axis) :
    project n (ftTensor (negativeLap T) ξ) i j =
      waveNumberSq ξ * project n (ftTensor T ξ) i j := by
  simp only [project, col, row, tr, scalar, dot, sum3, ft_negativeLap]
  ring

#print axioms ft_directional
#print axioms ft_gradSym
#print axioms ft_TT
#print axioms project_ft_negativeLap


def unitDirection (ξ : Space) (i : Axis) : ℂ := (ξ (index i) : ℂ) / (‖ξ‖ : ℂ)
def frequencyScale (ξ : Space) : ℂ := 2 * (Real.pi : ℂ) * I * (‖ξ‖ : ℂ)

private theorem normComplex_ne_zero {ξ : Space} (hξ : ξ ≠ 0) :
    (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)

theorem unitDirection_unit (ξ : Space) (hξ : ξ ≠ 0) :
    dot (unitDirection ξ) (unitDirection ξ) = 1 := by
  have hr : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  simp only [dot, sum3, unitDirection, index]
  field_simp [normComplex_ne_zero hξ]
  linear_combination -hc

theorem frequencyScale_ne_zero (ξ : Space) (hξ : ξ ≠ 0) : frequencyScale ξ ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
    (normComplex_ne_zero hξ)

theorem normalized_symbol (ξ : Space) (hξ : ξ ≠ 0) (i : Axis) :
    symbol (basis i) ξ = frequencyScale ξ * unitDirection ξ i := by
  simp only [symbol, basis, EuclideanSpace.inner_single_left, map_one, one_mul,
    frequencyScale, unitDirection]
  field_simp [normComplex_ne_zero hξ]

/-- In a nonzero actual Fourier mode the matrix projector removes the
symmetric-gradient difference between X and its TT representative T. -/
theorem ft_project_of_tt_minus_grad (X T : STensor) (w : Vec SMap)
    (hT : TT T) (hDecomp : ∀ i j, X i j + gradSym w i j = T i j)
    (ξ : Space) (hξ : ξ ≠ 0) (i j : Axis) :
    project (unitDirection ξ) (ftTensor X ξ) i j = ftTensor T ξ i j := by
  let n := unitDirection ξ
  let factor := frequencyScale ξ
  have hs := normalized_symbol ξ hξ
  obtain ⟨_, hr, hc, ht⟩ := ft_TT T ξ n factor (frequencyScale_ne_zero ξ hξ) hs hT
  let v : Vec ℂ := fun i => factor * ft (w i) ξ
  have hg : ftTensor (gradSym w) ξ = longitudinal n v := ft_gradSym w ξ n factor hs
  have he : ftTensor X ξ = fun i j => ftTensor T ξ i j + longitudinal n (fun k => -v k) i j := by
    funext a b
    have hh := congrArg (fun f : SMap => ft f ξ) (hDecomp a b)
    simp only [map_add, SchwartzMap.add_apply] at hh
    change ftTensor X ξ a b + ftTensor (gradSym w) ξ a b = ftTensor T ξ a b at hh
    rw [hg] at hh
    unfold longitudinal at *
    linear_combination hh
  change project n (ftTensor X ξ) i j = ftTensor T ξ i j
  rw [he]
  exact project_of_tt_plus_longitudinal n _ _ (unitDirection_unit ξ hξ) hr hc ht i j

#print axioms unitDirection_unit
#print axioms ft_project_of_tt_minus_grad


/-- In mathlib's cycles-per-unit convention the negative Laplacian symbol is
the square of the angular wave number, not the square of the cycle frequency. -/
theorem waveNumberSq_norm (ξ : Space) :
    waveNumberSq ξ = ((2 * (Real.pi : ℂ)) ^ 2) * (‖ξ‖ : ℂ) ^ 2 := by
  have hr : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  unfold waveNumberSq symbol basis
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, index]
  rw [hc]
  linear_combination -((2 * (Real.pi : ℂ)) ^ 2) *
    ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * hI

theorem project_ft_grad_zero (w : Vec SMap) (ξ : Space) (hξ : ξ ≠ 0) (i j : Axis) :
    project (unitDirection ξ) (ftTensor (gradSym w) ξ) i j = 0 := by
  rw [ft_gradSym w ξ (unitDirection ξ) (frequencyScale ξ) (normalized_symbol ξ hξ)]
  exact project_kills_longitudinal _ _ (unitDirection_unit ξ hξ) i j

theorem project_ft_TT (T : STensor) (ξ : Space) (hξ : ξ ≠ 0) (hT : TT T) (i j : Axis) :
    project (unitDirection ξ) (ftTensor T ξ) i j = ftTensor T ξ i j := by
  obtain ⟨_, hr, hc, ht⟩ := ft_TT T ξ (unitDirection ξ) (frequencyScale ξ)
    (frequencyScale_ne_zero ξ hξ) (normalized_symbol ξ hξ) hT
  exact project_fixes _ _ hr hc ht i j

#print axioms waveNumberSq_norm
#print axioms project_ft_grad_zero
#print axioms project_ft_TT

end Graviton.SchwartzFourier
