import Core
import Differential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

open scoped FourierTransform SchwartzMap Topology ContDiff RealInnerProductSpace
open MeasureTheory Filter Set Complex

namespace Graviton.SchwartzFourier

def coordCLM (i : Axis) : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (index i))

@[simp] theorem coordCLM_apply (i : Axis) (x : Space) :
    coordCLM i x = (x (index i) : ℂ) := rfl

def coordMul (i : Axis) : SMap →L[ℂ] SMap :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (coordCLM i).hasTemperateGrowth

@[simp] theorem coordMul_apply (i : Axis) (f : SMap) (x : Space) :
    coordMul i f x = f x * coordCLM i x := rfl

def gradientFactor : ℂ := -(2 * (Real.pi : ℂ) * I)

theorem gradientFactor_ne_zero : gradientFactor ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

/-- Fourier rule for multiplication by a coordinate; dual to the differentiation
rule in Fourier.lean. -/
theorem partial_ft (i : Axis) (f : SMap) (ξ : Space) :
    partialD i (ft f) ξ = gradientFactor * ft (coordMul i f) ξ := by
  let g := VectorFourier.fourierSMulRight (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)
    (f : Space → ℂ)
  have hm : Integrable (fun x : Space => ‖x‖ * ‖f x‖) := by
    simpa using f.integrable_pow_mul volume 1
  have hg : Integrable g := by
    apply (hm.const_mul (2 * Real.pi * ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖)).mono'
      f.integrable.1.fourierSMulRight
    filter_upwards [] with x
    simpa only [← mul_assoc, g] using
      VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) (f : Space → ℂ) x
  change fderiv ℝ (𝓕 (f : Space → ℂ)) ξ (basis i) = _
  rw [Real.fderiv_fourierIntegral f.integrable hm]
  change 𝓕 g ξ (basis i) = _
  rw [Real.fourierIntegral_continuousLinearMap_apply hg]
  have he : (fun x => g x (basis i)) = fun x =>
      (gradientFactor • coordMul i f) x := by
    funext x
    have hi : ⟪x, basis i⟫ = x (index i) := by
      rw [real_inner_comm (basis i) x]
      simp [basis, EuclideanSpace.inner_single_left]
    have hi' : ((innerSL ℝ) x) (basis i) = x (index i) := hi
    simp only [g, VectorFourier.fourierSMulRight_apply, hi', gradientFactor,
      Complex.real_smul, smul_eq_mul, SchwartzMap.smul_apply, coordMul_apply, coordCLM_apply]
    ring
  rw [he]
  change ft (gradientFactor • coordMul i f) ξ = _
  rw [map_smul, SchwartzMap.smul_apply]
  rfl

/-- Support always refers to the Fourier transform, not position support. -/
def FourierSupported (K : Set Space) (f : SMap) : Prop :=
  ∀ ξ, ξ ∉ K → ft f ξ = 0

private theorem supported_add {K : Set Space} {f g : SMap}
    (hf : FourierSupported K f) (hg : FourierSupported K g) : FourierSupported K (f + g) := by
  intro ξ hξ
  rw [map_add, SchwartzMap.add_apply, hf ξ hξ, hg ξ hξ, add_zero]

private theorem supported_neg {K : Set Space} {f : SMap}
    (hf : FourierSupported K f) : FourierSupported K (-f) := by
  intro ξ hξ
  rw [map_neg, SchwartzMap.neg_apply, hf ξ hξ, neg_zero]

private theorem supported_smul {K : Set Space} {f : SMap}
    (hf : FourierSupported K f) (c : ℂ) : FourierSupported K (c • f) := by
  intro ξ hξ
  rw [map_smul, SchwartzMap.smul_apply, hf ξ hξ, smul_zero]

private theorem supported_partial {K : Set Space} {f : SMap}
    (hf : FourierSupported K f) (i : Axis) : FourierSupported K (partialD i f) := by
  intro ξ hξ
  rw [partialD, ft_directional, hf ξ hξ, mul_zero]

theorem supported_coordMul {K : Set Space} {f : SMap}
    (hK : IsClosed K) (hf : FourierSupported K f) (i : Axis) :
    FourierSupported K (coordMul i f) := by
  intro ξ hξ
  have hnh : ∀ᶠ x in 𝓝 ξ, x ∉ K := hK.isOpen_compl.mem_nhds hξ
  have hnear : (ft f : Space → ℂ) =ᶠ[𝓝 ξ] fun _ => 0 :=
    hnh.mono (fun x hx => hf x hx)
  have hz : partialD i (ft f) ξ = 0 := by
    change fderiv ℝ (ft f : Space → ℂ) ξ (basis i) = 0
    rw [hnear.fderiv_eq]
    simp
  rw [partial_ft i f ξ] at hz
  exact (mul_eq_zero.mp hz).resolve_left gradientFactor_ne_zero

def quadSum (f : SMap) : SMap :=
  coordMul .x (coordMul .x f) + coordMul .y (coordMul .y f) +
    coordMul .z (coordMul .z f)

def lapseMul (R : ℝ) (f : SMap) : SMap :=
  ((R : ℂ) / 2) • f + (- (1 / (2 * (R : ℂ)))) • quadSum f

def lapseTensor (R : ℝ) (T : STensor) : STensor :=
  fun i j => lapseMul R (T i j)

def lapseContract (R : ℝ) (T : STensor) (j : Axis) : SMap :=
  (-(1 / (R : ℂ))) •
    (coordMul .x (T j .x) + coordMul .y (T j .y) + coordMul .z (T j .z))

theorem supported_lapseMul {K : Set Space} {f : SMap} (hK : IsClosed K)
    (hf : FourierSupported K f) (R : ℝ) : FourierSupported K (lapseMul R f) := by
  have hh (i : Axis) := supported_coordMul hK (supported_coordMul hK hf i) i
  exact supported_add (supported_smul hf _) (supported_smul
    (supported_add (supported_add (hh .x) (hh .y)) (hh .z)) _)

/-- Multiplication by the ball's quadratic lapse preserves the same compact
Fourier support, hence preserves the position core. -/
def lapseCore (R : ℝ) (T : PositionCore) : PositionCore := by
  refine ⟨lapseTensor R T.val, ?_⟩
  obtain ⟨K, hk, hz, hT⟩ := T.property
  exact ⟨K, hk, hz, fun i j => supported_lapseMul hk.isClosed (hT i j) R⟩

theorem lapseContract_grad_in_core (R : ℝ) (T : PositionCore) :
    Annular (fourierComponents (gradSym (lapseContract R T.val))) := by
  obtain ⟨K, hk, hz, hT⟩ := T.property
  have hw (j : Axis) : FourierSupported K (lapseContract R T.val j) :=
    supported_smul (supported_add (supported_add
      (supported_coordMul hk.isClosed (hT j .x) .x)
      (supported_coordMul hk.isClosed (hT j .y) .y))
      (supported_coordMul hk.isClosed (hT j .z) .z)) _
  exact ⟨K, hk, hz, fun i j => supported_add (supported_partial (hw j) i)
    (supported_partial (hw i) j)⟩

#print axioms partial_ft
#print axioms lapseCore
#print axioms lapseContract_grad_in_core


/-- L_N T = -∑ᵢ ∂ᵢ(N ∂ᵢT) with the actual weighted Schwartz operations. -/
def weightedSchwartz (R : ℝ) (T : STensor) (i j : Axis) : SMap :=
  -(partialD .x (lapseMul R (partialD .x (T i j))) +
    partialD .y (lapseMul R (partialD .y (T i j))) +
    partialD .z (lapseMul R (partialD .z (T i j))))

def weightedCore (R : ℝ) (T : PositionCore) : PositionCore := by
  refine ⟨weightedSchwartz R T.val, ?_⟩
  obtain ⟨K, hk, hz, hT⟩ := T.property
  refine ⟨K, hk, hz, ?_⟩
  intro i j
  have hh (k : Axis) := supported_partial
    (supported_lapseMul hk.isClosed (supported_partial (hT i j) k) R) k
  exact supported_neg (supported_add (supported_add (hh .x) (hh .y)) (hh .z))

#print axioms weightedCore

end Graviton.SchwartzFourier
