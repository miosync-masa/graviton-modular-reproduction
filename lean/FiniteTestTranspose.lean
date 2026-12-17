import FiniteTestStrong
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import DiamondLorentz

/-!
# Finite transpose on the diamond

The inverse parameters are obtained directly from the rational flow.
In particular, transposition does not require a separate spin cocycle theorem.
-/

noncomputable section
open scoped SchwartzMap
open Set Complex MeasureTheory Graviton.Axis
open Graviton.CurvaturePairing Graviton.ConformalVariation
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 1200000

theorem flowParameter_neg (s : ℝ) : flowParameter (-s) = -flowParameter s := by
  have h := Real.exp_pos s
  unfold flowParameter
  rw [Real.exp_neg]
  field_simp
  ring

theorem diamond_inverse_time_param {R : ℝ} (hR : 0 < R) {q : Event}
    (hq : q ∈ diamond R) (s : ℝ) :
    1 + flowParameter (-s) * (diamondFinite R s q).1 / R =
      diamondScale R (flowParameter s) q * (1 + flowParameter s * q.1 / R) := by
  have hd := (diamondDen_positive hR (flowParameter_abs_lt_one s) hq).ne'
  rw [flowParameter_neg]
  simp only [diamondFinite, diamondTime, diamondScale]
  field_simp [hR.ne', hd]
  unfold diamondDen
  field_simp [hR.ne']
  ring

theorem diamond_inverse_space_param (R s : ℝ) (q : Event) (i : Axis) :
    flowParameter (-s) * (diamondFinite R s q).2 i / R =
      -(diamondScale R (flowParameter s) q * (flowParameter s * q.2 i / R)) := by
  rw [flowParameter_neg]
  change _ * (diamondScale R (flowParameter s) q * q.2 i) / R = _
  ring

private theorem spinDen_inverse_scaled (a c : ℂ) (v : Vec ℂ) :
    spinDen (c*a) (fun i => -(c*v i)) = c^2 * spinDen a v := by
  simp only [spinDen, sum3]
  ring

private theorem spinNumerator_inverse_scaled (a c : ℂ) (v : Vec ℂ) (i j : Axis) :
    spinNumerator (c*a) (fun k => -(c*v k)) i j = c^2 * spinNumerator a v j i := by
  cases i <;> cases j <;>
    simp [spinNumerator, spinEven, spinOdd, boostCross, eps, delta, sum3] <;> ring

theorem radialSpin_inverse_scaled (a c : ℂ) (hc : c ≠ 0) (v : Vec ℂ) (i j : Axis) :
    radialSpin (c*a) (fun k => -(c*v k)) i j = radialSpin a v j i := by
  unfold radialSpin
  rw [spinNumerator_inverse_scaled, spinDen_inverse_scaled, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem finiteSpin_inverse_eq_transpose {R : ℝ} (hR : 0 < R) {q : Event}
    (hq : q ∈ diamond R) (s : ℝ) (i j : Axis) :
    finiteSpin R (-s) (diamondFinite R s q) i j = finiteSpin R s q j i := by
  simp only [finiteSpin, diamond_inverse_time_param hR hq, diamond_inverse_space_param,
    Complex.ofReal_mul, Complex.ofReal_neg]
  exact radialSpin_inverse_scaled _ _
    (Complex.ofReal_ne_zero.mpr (diamondScale_positive hR (flowParameter_abs_lt_one s) hq).ne') _ _ _

theorem diamondScale_inverse_at_flow {R : ℝ} (hR : 0 < R) {q : Event}
    (hq : q ∈ diamond R) (s : ℝ) :
    diamondScale R (flowParameter (-s)) (diamondFinite R s q) *
      diamondScale R (flowParameter s) q = 1 := by
  let c := diamondScale R (flowParameter s) q
  have hc : 0 < c := diamondScale_positive hR (flowParameter_abs_lt_one s) hq
  have hd := (diamondDen_positive hR (flowParameter_abs_lt_one s) hq).ne'
  have hden : diamondDen R (flowParameter (-s)) (diamondFinite R s q) =
      c^2 * diamondDen R (flowParameter s) q := by
    apply Complex.ofReal_injective
    rw [← spinDen_finite]
    simp only [diamond_inverse_time_param hR hq, diamond_inverse_space_param,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    change spinDen ((c : ℂ) * _) (fun i => -((c : ℂ) * _)) = _
    rw [spinDen_inverse_scaled, spinDen_finite]
  change (1 - flowParameter (-s)^2) / _ * c = 1
  rw [hden, flowParameter_neg, neg_sq]
  have hn : 1 - flowParameter s^2 = c * diamondDen R (flowParameter s) q :=
    (div_mul_cancel₀ _ hd).symm
  rw [hn]
  field_simp [hc.ne', hd]


def chartScale (R s : ℝ) (w : SpacetimeFrequency) : ℝ :=
  diamondScale R (flowParameter s) (eventCoords w)

def complexCurvatureTest {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => φ.e i j w - I * φ.b i j w

def chartFiniteField (R s : ℝ) (W : ChartField) (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => (chartScale R s w : ℂ)^3 *
    spinTensor (finiteSpin R s (eventCoords w)) (W (chartFinite R s w)) i j

private theorem cContract_smul_left (c : ℂ) (P Z : Tensor ℂ) :
    cContract (fun i j => c * P i j) Z = c * cContract P Z := by
  simp only [cContract, sum3]
  ring

private theorem cContract_smul_right (c : ℂ) (P Z : Tensor ℂ) :
    cContract P (fun i j => c * Z i j) = c * cContract P Z := by
  simp only [cContract, sum3]
  ring

theorem finiteComplexTest_at_flow {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) (i j : Axis) :
    finiteComplexTest R s φ (chartFinite R s w) i j =
      (chartScale R s w : ℂ)⁻¹ *
        spinTensor (fun a b => finiteSpin R s (eventCoords w) b a)
          (complexCurvatureTest φ w) i j := by
  have hs := diamondScale_inverse_at_flow hR hw s
  have hp := diamondScale_positive hR (flowParameter_abs_lt_one s) hw
  have he : diamondScale R (flowParameter (-s)) (diamondFinite R s (eventCoords w)) =
      (chartScale R s w)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hp.ne').mpr
    exact hs
  rw [finiteComplexTest, if_pos (chartFinite_inside hR hw s)]
  dsimp only
  rw [chartFinite_inverse hR hw]
  have hq : eventCoords (chartFinite R s w) = diamondFinite R s (eventCoords w) :=
    eventCoords_eventToChart _
  rw [hq, he, Complex.ofReal_inv]
  congr 1
  exact congrArg (fun L => spinTensor L (complexCurvatureTest φ w) i j)
    (funext fun a => funext fun b => finiteSpin_inverse_eq_transpose hR hw s a b)

theorem finiteTest_pairing_at_flow {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (W : ChartField) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) :
    (chartScale R s w : ℂ)^4 *
      cContract (finiteComplexTest R s φ (chartFinite R s w)) (W (chartFinite R s w)) =
    cContract (complexCurvatureTest φ w) (chartFiniteField R s W w) := by
  have hp : (chartScale R s w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diamondScale_positive hR (flowParameter_abs_lt_one s) hw).ne'
  have he := funext fun i => funext fun j => finiteComplexTest_at_flow hR φ hw s i j
  rw [he, cContract_smul_left, ← spinTensor_bilinear_transpose]
  change _ = cContract _ (fun i j => (chartScale R s w : ℂ)^3 * _)
  rw [cContract_smul_right]
  field_simp [hp]

/-- Chart-level change of variables for the concrete field and test rules.
The input is only the chart differential and its absolute determinant. -/
theorem finiteTest_integral_transpose_of_jacobian {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (W : ChartField) (s : ℝ)
    (J : SpacetimeFrequency → SpacetimeFrequency →L[ℝ] SpacetimeFrequency)
    (hJ : ∀ w ∈ chartDiamond R, HasFDerivAt (chartFinite R s) (J w) w)
    (hdet : ∀ w ∈ chartDiamond R, |(J w).det| = chartScale R s w ^ 4) :
    (∫ w in chartDiamond R, cContract (finiteComplexTest R s φ w) (W w)) =
      ∫ w in chartDiamond R,
        cContract (complexCurvatureTest φ w) (chartFiniteField R s W w) := by
  have hinj : InjOn (chartFinite R s) (chartDiamond R) := by
    intro v hv w hw he
    simpa only [chartFinite_inverse hR hv, chartFinite_inverse hR hw] using
      congrArg (chartFinite R (-s)) he
  have himg : chartFinite R s '' chartDiamond R = chartDiamond R := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact chartFinite_inside hR hv s
    · intro hw
      exact ⟨chartFinite R (-s) w, chartFinite_inside hR hw _, by
        simpa only [neg_neg] using chartFinite_inverse hR hw (-s)⟩
  have hom := chartDiamond_isOpen R
  letI : (volume : Measure SpacetimeFrequency).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
    infer_instance
  let g : SpacetimeFrequency → ℂ := fun w => cContract (finiteComplexTest R s φ w) (W w)
  change (∫ w in chartDiamond R, g w) = _
  calc
    _ = ∫ w in chartFinite R s '' chartDiamond R, g w :=
      congrArg (fun U : Set SpacetimeFrequency => ∫ w in U, g w) himg.symm
    _ = ∫ w in chartDiamond R, |(J w).det| • g (chartFinite R s w) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hom.measurableSet
        (fun w hw => (hJ w hw).hasFDerivWithinAt) hinj g
    _ = _ := ?_

  apply setIntegral_congr_fun hom.measurableSet
  intro w hw
  dsimp only
  rw [hdet w hw, Complex.real_smul, Complex.ofReal_pow]
  exact finiteTest_pairing_at_flow hR φ W hw s

#print axioms finiteSpin_inverse_eq_transpose
#print axioms finiteTest_integral_transpose_of_jacobian

end Graviton.SchwartzFourier
