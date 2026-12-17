import DiamondJacobian
import DiamondWeyl

/-! Identifies the finite test rule with the transpose of the covariant
Weyl pullback of the chart flow, with the conformal weight of the field. -/
noncomputable section
open scoped SchwartzMap
open MeasureTheory Set Matrix Complex Graviton.Axis
open Graviton.CurvaturePairing Graviton.ConformalVariation
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 1500000

def chartBoost (R s : ℝ) (w : SpacetimeFrequency) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := cartesian w
  let b := flowParameter s
  boostMatrix (1+b*p 0/R) (b*p 1/R) (b*p 2/R) (b*p 3/R)

theorem cartFlowMatrix_eq_scaled_boost (R s : ℝ) (w : SpacetimeFrequency) :
    cartFlowMatrix R (flowParameter s) (cartesian w) = chartScale R s w • chartBoost R s w := rfl

private theorem radialSpin_eq_real_blocks (a u v w : ℝ) (i j : Axis) :
    radialSpin (a : ℂ) (fun k => (radialVec u v w k : ℂ)) i j =
      (realSpinEven a (boostNorm a u v w) (radialVec u v w) i j : ℂ) +
        I * (realSpinOdd a (boostNorm a u v w) (radialVec u v w) i j : ℂ) := by
  cases i <;> cases j <;>
    simp [radialSpin, spinNumerator, spinDen, spinEven, spinOdd, boostCross,
      realSpinEven, realSpinOdd, radialVec, boostNorm, eps, delta, sum3] <;>
    simp only [div_eq_mul_inv] <;> ring

theorem chartSpin_from_Weyl {R : ℝ} (hR : 0 < R) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) (E B : Tensor ℝ) (i j : Axis) :
    let C := pullBivector (wedgeEntry (chartBoost R s w)) (weylBlocks E B)
    (C (false,i) (false,j) : ℂ) - I * (C (false,i) (true,j) : ℂ) =
      spinTensor (finiteSpin R s (eventCoords w)) (selfDual E B) i j := by
  let p := cartesian w
  let b := flowParameter s
  let a := 1+b*p 0/R
  let X := b*p 1/R
  let Y := b*p 2/R
  let Z := b*p 3/R
  let d := boostNorm a X Y Z
  have hd : d ≠ 0 := by
    change boostNorm (1+b*p 0/R) (b*p 1/R) (b*p 2/R) (b*p 3/R) ≠ 0
    rw [boostNorm_cart, cartDen_chart]
    exact (diamondDen_positive hR (flowParameter_abs_lt_one s) hw).ne'
  let v := radialVec X Y Z
  have hspin : finiteSpin R s (eventCoords w) =
      fun i j => (realSpinEven a d v i j : ℂ) + I * (realSpinOdd a d v i j : ℂ) := by
    funext i j
    have he : (fun k => ((flowParameter s*(eventCoords w).2 k/R : ℝ) : ℂ)) =
        fun k => (v k : ℂ) := by
      funext k
      cases k <;> rfl
    unfold finiteSpin
    rw [he]
    exact radialSpin_eq_real_blocks _ _ _ _ _ _
  have hmatrix : wedgeEntry (chartBoost R s w) =
      boostBivector (realSpinEven a d v) (realSpinOdd a d v) := by
    funext i j
    exact wedge_boostMatrix _ _ _ _ hd i j
  simp only [hmatrix, hspin]
  exact selfDual_pullBivector _ _ _ _
    (realSpinEven_symmetric _ _ _) (realSpinOdd_skew _ _ _) _ _

def finiteWeylField (R s : ℝ) (E B : SpacetimeFrequency → Tensor ℝ) : ChartField :=
  fun w i j =>
    let v := chartFinite R s w
    let C := pullBivector (wedgeEntry (chartBoost R s w)) (weylBlocks (E v) (B v))
    (chartScale R s w : ℂ)^3 *
      ((C (false,i) (false,j) : ℂ) - I*(C (false,i) (true,j) : ℂ))

private theorem wedgeEntry_smul (c : ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (p q : BivectorIndex) : wedgeEntry (c • L) p q = c^2 * wedgeEntry L p q := by
  simp only [wedgeEntry, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem pullBivector_scale (c : ℝ) (H C : BivectorIndex → BivectorIndex → ℝ)
    (p q : BivectorIndex) :
    pullBivector (fun i j => c*H i j) C p q = c^2 * pullBivector H C p q := by
  simp only [pullBivector, sumBivector, sum3]
  ring

/-- Equivalently, use the full chart differential on the four Weyl
indices, and multiply the result by the inverse conformal scale. -/
theorem finiteWeylField_full_pullback {R : ℝ} (hR : 0 < R) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) (E B : SpacetimeFrequency → Tensor ℝ) (i j : Axis) :
    let v := chartFinite R s w
    let L := cartFlowMatrix R (flowParameter s) (cartesian w)
    let C := pullBivector (wedgeEntry L) (weylBlocks (E v) (B v))
    finiteWeylField R s E B w i j = (chartScale R s w : ℂ)⁻¹ *
      ((C (false,i) (false,j) : ℂ) - I*(C (false,i) (true,j) : ℂ)) := by
  have hW : wedgeEntry (cartFlowMatrix R (flowParameter s) (cartesian w)) =
      fun p q => chartScale R s w ^ 2 * wedgeEntry (chartBoost R s w) p q := by
    funext p q
    rw [cartFlowMatrix_eq_scaled_boost, wedgeEntry_smul]
  have hp : (chartScale R s w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diamondScale_positive hR (flowParameter_abs_lt_one s) hw).ne'
  simp only [hW, pullBivector_scale, finiteWeylField, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [hp]

theorem finiteLocalizedTest_complex (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (s : ℝ) (w : SpacetimeFrequency) :
    complexCurvatureTest (finiteLocalizedTest hR φ s) w = finiteComplexTest R s φ w := by
  funext i j
  let z := finiteComplexTest R s φ w i j
  change (z.re : ℂ) - I*((-z.im : ℝ) : ℂ) = z
  rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm I]
  exact Complex.re_add_im z

theorem finiteComplexTest_zero {R : ℝ} (φ : LocalTestPair (chartDiamond R))
    (w : SpacetimeFrequency) (i j : Axis) :
    finiteComplexTest R 0 φ w i j = complexCurvatureTest φ w i j := by
  by_cases hw : w ∈ chartDiamond R
  · rw [finiteComplexTest, if_pos hw]
    dsimp only
    simp only [neg_zero, chartFinite_zero, flowParameter_zero]
    have hscale : diamondScale R 0 (eventCoords w) = 1 := by
      simp [diamondScale, diamondDen]
    rw [hscale, Complex.ofReal_one, one_mul]
    cases i <;> cases j <;> simp [spinTensor, delta, sum3, complexCurvatureTest]
  · have he := image_eq_zero_of_notMem_tsupport (fun h => hw (φ.insideE i j h))
    have hb := image_eq_zero_of_notMem_tsupport (fun h => hw (φ.insideB i j h))
    rw [finiteComplexTest, if_neg hw]
    simp only [complexCurvatureTest, he, hb, mul_zero, sub_zero]

theorem finiteLocalizedTest_zero_of_real {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (hφ : φ.IsReal) :
    (finiteLocalizedTest hR φ 0).e = φ.e ∧ (finiteLocalizedTest hR φ 0).b = φ.b := by
  constructor <;> funext i j <;> ext w
  · change ((finiteComplexTest R 0 φ w i j).re : ℂ) = φ.e i j w
    rw [finiteComplexTest_zero]
    apply Complex.ext <;>
      simp [complexCurvatureTest, Complex.mul_re, hφ.1 i j w, hφ.2 i j w]
  · change ((-(finiteComplexTest R 0 φ w i j).im : ℝ) : ℂ) = φ.b i j w
    rw [finiteComplexTest_zero]
    apply Complex.ext <;>
      simp [complexCurvatureTest, Complex.mul_im, hφ.1 i j w, hφ.2 i j w]

/-- The finite compact test formula is the integral transpose of the
Weyl pullback. The normalized differential is used on the tensor
indices, with the field conformal scale cubed. -/
theorem finiteWeyl_integral_transpose {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (E B : SpacetimeFrequency → Tensor ℝ) (s : ℝ) :
    (∫ w in chartDiamond R, cContract (finiteComplexTest R s φ w) (selfDual (E w) (B w))) =
      ∫ w in chartDiamond R,
        cContract (complexCurvatureTest φ w) (finiteWeylField R s E B w) := by
  rw [finiteTest_integral_transpose hR φ (fun w => selfDual (E w) (B w)) s]
  apply setIntegral_congr_fun (chartDiamond_isOpen R).measurableSet
  intro w hw
  apply congrArg (cContract (complexCurvatureTest φ w))
  funext i j
  exact congrArg ((chartScale R s w : ℂ)^3 * ·)
    (chartSpin_from_Weyl hR hw s _ _ i j).symm

/-- The same transpose for the actual localized Schwartz path used in
the Hilbert-space strong derivative. -/
theorem finiteWeyl_localized_transpose {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (E B : SpacetimeFrequency → Tensor ℝ) (s : ℝ) :
    (∫ w in chartDiamond R,
      cContract (complexCurvatureTest (finiteLocalizedTest hR φ s) w) (selfDual (E w) (B w))) =
      ∫ w in chartDiamond R,
        cContract (complexCurvatureTest φ w) (finiteWeylField R s E B w) := by
  simp only [finiteLocalizedTest_complex]
  exact finiteWeyl_integral_transpose hR φ E B s

#print axioms finiteWeyl_localized_transpose

end Graviton.SchwartzFourier
