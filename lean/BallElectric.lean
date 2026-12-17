import SmoothRing
import Lapse

noncomputable section
open scoped SchwartzMap ContDiff

namespace Graviton.SchwartzFourier

def smoothCoord (i : Axis) : Smooth := ⟨coordCLM i, show ContDiff ℝ ∞ (coordCLM i) from (coordCLM i).contDiff⟩

def smoothLapse (R : ℝ) : Smooth :=
  smoothConst ((R : ℂ) / 2) +
    smoothConst (-(1 / (2 * (R : ℂ)))) *
      (smoothCoord .x * smoothCoord .x + smoothCoord .y * smoothCoord .y +
        smoothCoord .z * smoothCoord .z)

def smoothInverseRadius (R : ℝ) : Smooth := smoothConst (1 / (R : ℂ))
def smoothLapseGradient (R : ℝ) (i : Axis) : Smooth :=
  smoothConst (-(1 / (R : ℂ))) * smoothCoord i

private theorem smoothDeriv_coord (i j : Axis) :
    smoothDeriv i (smoothCoord j) = smoothConst (Differential.δ (K := ℂ) i j) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (coordCLM j : Space → ℂ) x (basis i) = _
  rw [ContinuousLinearMap.fderiv, coordCLM_apply]
  cases i <;> cases j <;>
    simp [smoothConst, basis, index, Differential.δ, EuclideanSpace.single_apply]

private theorem smoothDerivative_lapse (R : ℝ) (hR : R ≠ 0) (i : Axis) :
    smoothDerivatives.d i (smoothLapse R) = smoothLapseGradient R i := by
  have hc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  change smoothDeriv i (smoothLapse R) = smoothLapseGradient R i
  have ha := smoothDerivatives.add i
  have hm := smoothDerivatives.mul i
  change ∀ f g, smoothDeriv i (f + g) = smoothDeriv i f + smoothDeriv i g at ha
  change ∀ f g, smoothDeriv i (f * g) = smoothDeriv i f * g + f * smoothDeriv i g at hm
  simp only [smoothLapse, smoothLapseGradient, ha, hm, smoothDeriv_const, smoothDeriv_coord]
  apply Subtype.ext
  funext x
  cases i <;>
    simp [Differential.δ, Subring.coe_add, Subring.coe_mul] <;>
    field_simp [hc] <;> ring

private theorem smoothDerivative_hessian (R : ℝ) :
    Differential.Hessian smoothDerivatives (smoothLapseGradient R) (smoothInverseRadius R) := by
  intro i j
  change smoothDeriv i (smoothLapseGradient R j) = _
  have hm := smoothDerivatives.mul i
  change ∀ f g, smoothDeriv i (f * g) = smoothDeriv i f * g + f * smoothDeriv i g at hm
  simp only [smoothLapseGradient, hm, smoothDeriv_const, zero_mul, zero_add, smoothDeriv_coord]
  apply Subtype.ext
  funext x
  cases i <;> cases j <;>
    simp [Differential.δ, smoothInverseRadius, Subring.coe_mul]

theorem embed_lapseTensor (R : ℝ) (T : STensor) :
    embedTensor (lapseTensor R T) = Differential.scale (smoothLapse R) (embedTensor T) := by
  funext i j
  apply Subtype.ext
  funext x
  change lapseTensor R T i j x = (smoothLapse R).val x * T i j x
  simp [lapseTensor, lapseMul, quadSum, smoothLapse, smoothCoord, Subring.coe_add,
    Subring.coe_mul, smul_eq_mul]
  ring

theorem embed_lapseContract (R : ℝ) (T : STensor) :
    embedVec (lapseContract R T) =
      Differential.contract (smoothLapseGradient R) (embedTensor T) := by
  funext j
  apply Subtype.ext
  funext x
  change lapseContract R T j x =
    (Differential.contract (smoothLapseGradient R) (embedTensor T) j).val x
  simp [lapseContract, Differential.contract, Differential.sum, smoothLapseGradient,
    embedTensor, smoothCoord, Subring.coe_add, Subring.coe_mul, smul_eq_mul]
  ring

/-- Concrete Schwartz realization of -Δ(NT) plus the symmetric gradient of
(∇N)·T. Its compact Fourier support is established before using TT. -/
def electricRhs (R : ℝ) (T : PositionCore) : PositionCore := by
  let X := coreNegativeLap (lapseCore R T)
  let W : PositionCore := ⟨gradSym (lapseContract R T.val), lapseContract_grad_in_core R T⟩
  exact ⟨X.val + W.val, positionSubmodule.add_mem X.property W.property⟩

private theorem embed_electricRhs (R : ℝ) (T : PositionCore) :
    embedTensor (electricRhs R T).val =
      Differential.tAdd
        (Differential.negativeLapProduct smoothDerivatives (smoothLapse R) (embedTensor T.val))
        (Differential.gradSym smoothDerivatives
          (Differential.contract (smoothLapseGradient R) (embedTensor T.val))) := by
  funext i j
  change embed (negativeLap (lapseTensor R T.val) i j +
    gradSym (lapseContract R T.val) i j) = _
  rw [embed_add, embed_negativeLap, embed_gradSym, embed_lapseTensor, embed_lapseContract]
  rfl

theorem electricRhs_form (R : ℝ) (hR : R ≠ 0) (T : PositionCore) (hT : TT T.val) :
    embedTensor (electricRhs R T).val =
      Differential.tAdd
        (Differential.localElectric smoothDerivatives (smoothLapse R)
          (smoothLapseGradient R) (embedTensor T.val))
        (Differential.scale (smoothInverseRadius R) (embedTensor T.val)) := by
  rw [embed_electricRhs]
  exact Differential.electric_remainder smoothDerivatives _ _ _ _
    (smoothDerivative_lapse R hR) (smoothDerivative_hessian R) ((embedTensorTT T.val).mpr hT).1

theorem electricRhs_TT (R : ℝ) (hR : R ≠ 0) (T : PositionCore) (hT : TT T.val) :
    TT (electricRhs R T).val := by
  apply (embedTensorTT _).mp
  rw [electricRhs_form R hR T hT]
  exact Differential.electric_remainder_TT smoothDerivatives _ _ _ _
    (smoothDerivative_lapse R hR) (smoothDerivative_hessian R)
    (fun i => smoothDeriv_const i _) ((embedTensorTT T.val).mpr hT)

/-- The concrete ball-lapse electric identity of Lemma 5.1 on the Schwartz core.
No projector or derivative compatibility is passed as an extra assumption. -/
theorem ball_electric_operator (R : ℝ) (hR : R ≠ 0) (T : PositionCore) (hT : TT T.val) :
    embedTensor (coreNegativeLap (projectPosition (lapseCore R T))).val =
      Differential.tAdd
        (Differential.localElectric smoothDerivatives (smoothLapse R)
          (smoothLapseGradient R) (embedTensor T.val))
        (Differential.scale (smoothInverseRadius R) (embedTensor T.val)) := by
  rw [electric_operator_of_decomposition (lapseCore R T) (electricRhs R T)
    (lapseContract R T.val) (electricRhs_TT R hR T hT) (fun _ _ => rfl)]
  exact electricRhs_form R hR T hT

#print axioms ball_electric_operator


/-- Identification with the radial expression for the lapse in the paper. -/
theorem smoothLapse_radial (R : ℝ) (hR : R ≠ 0) (x : Space) :
    (smoothLapse R).val x = ((R : ℂ)^2 - (‖x‖ : ℂ)^2) / (2 * (R : ℂ)) := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
  have hnormC := congrArg Complex.ofReal hnorm
  push_cast at hnormC
  have hc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp [smoothLapse, smoothCoord, Subring.coe_add, Subring.coe_mul, index, hnormC]
  field_simp [hc]
  ring

theorem lapseMul_radial (R : ℝ) (hR : R ≠ 0) (f : SMap) (x : Space) :
    lapseMul R f x = (((R : ℂ)^2 - (‖x‖ : ℂ)^2) / (2 * (R : ℂ))) * f x := by
  let T : STensor := fun _ _ => f
  have h := congrFun (congrFun (embed_lapseTensor R T) Axis.x) Axis.x
  have hx := congrArg (fun f : Smooth => f.val x) h
  change lapseMul R f x = (smoothLapse R).val x * f x at hx
  rw [hx, smoothLapse_radial R hR]

#print axioms smoothLapse_radial
#print axioms lapseMul_radial


private theorem embed_lapseMul (R : ℝ) (f : SMap) :
    embed (lapseMul R f) = smoothLapse R * embed f := by
  let T : STensor := fun _ _ => f
  exact congrFun (congrFun (embed_lapseTensor R T) Axis.x) Axis.x

theorem embed_weightedSchwartz (R : ℝ) (T : STensor) :
    embedTensor (weightedSchwartz R T) =
      Differential.weightedL smoothDerivatives (smoothLapse R) (embedTensor T) := by
  funext i j
  change embed (weightedSchwartz R T i j) = _
  simp only [weightedSchwartz, embed_neg, embed_add, embed_partial, embed_lapseMul,
    Differential.weightedL, Differential.sum, embedTensor]
  rfl

def correctedWeighted (R : ℝ) (T : PositionCore) : PositionCore := by
  let X := weightedCore R T
  let W : PositionCore := ⟨gradSym (lapseContract R T.val), lapseContract_grad_in_core R T⟩
  exact ⟨X.val + W.val, positionSubmodule.add_mem X.property W.property⟩

theorem correctedWeighted_TT (R : ℝ) (hR : R ≠ 0) (T : PositionCore) (hT : TT T.val) :
    TT (correctedWeighted R T).val := by
  apply (embedTensorTT _).mp
  have he : embedTensor (correctedWeighted R T).val =
      Differential.tAdd
        (Differential.weightedL smoothDerivatives (smoothLapse R) (embedTensor T.val))
        (Differential.gradSym smoothDerivatives
          (Differential.contract (smoothLapseGradient R) (embedTensor T.val))) := by
    funext i j
    change embed (weightedSchwartz R T.val i j + gradSym (lapseContract R T.val) i j) = _
    rw [embed_add, ← show embedTensor (weightedSchwartz R T.val) i j =
        embed (weightedSchwartz R T.val i j) from rfl, embed_weightedSchwartz,
      embed_gradSym, embed_lapseContract]
    rfl
  rw [he]
  exact Differential.correctedL_TT smoothDerivatives _ _ _ _
    (smoothDerivative_lapse R hR) (smoothDerivative_hessian R)
    (fun i => smoothDeriv_const i _) ((embedTensorTT T.val).mpr hT)

/-- The first projected differential identity in Lemma 5.1, with the
same concrete quadratic lapse as the electric identity. -/
theorem ball_projected_weighted (R : ℝ) (hR : R ≠ 0) (T : PositionCore) (hT : TT T.val) :
    projectPosition (weightedCore R T) = correctedWeighted R T :=
  projectPosition_of_tt_minus_grad _ _ (lapseContract R T.val)
    (correctedWeighted_TT R hR T hT) (fun _ _ => rfl)

#print axioms ball_projected_weighted

end Graviton.SchwartzFourier
