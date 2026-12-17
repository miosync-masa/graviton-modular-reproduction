import FiniteTestTranspose

/-! The chart differential of the diamond flow is a positive scale times
a real Lorentz boost. All formulas are Cartesian, including at the axis. -/
noncomputable section
open MeasureTheory Set Matrix Graviton.Axis Graviton.CurvaturePairing
open Graviton.LocalEnergy Graviton.ConformalVariation
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

abbrev Cartesian4 := Fin 4 → ℝ

def cartesianLinear : SpacetimeFrequency ≃ₗ[ℝ] Cartesian4 where
  toFun w := ![w.1, eventCoords w |>.2 x, eventCoords w |>.2 y, eventCoords w |>.2 z]
  invFun v := eventToChart (v 0, fun i => match i with | x => v 1 | y => v 2 | z => v 3)
  left_inv w := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' w v := by
    ext i
    fin_cases i <;> rfl
  map_smul' c w := by
    ext i
    fin_cases i <;> rfl

def cartesian := cartesianLinear.toContinuousLinearEquiv

def cartRadiusSq (v : Cartesian4) : ℝ := v 1^2 + v 2^2 + v 3^2

def cartDen (R b : ℝ) (v : Cartesian4) : ℝ :=
  (1 + b*v 0/R)^2 - b^2 * cartRadiusSq v / R^2

def cartScale (R b : ℝ) (v : Cartesian4) : ℝ := (1-b^2)/cartDen R b v

def cartNumerator (R b : ℝ) (v : Cartesian4) : ℝ :=
  (v 0 + R*b)*(1+b*v 0/R) - b*cartRadiusSq v/R

def cartFlow (R b : ℝ) (v : Cartesian4) : Cartesian4 :=
  ![cartNumerator R b v / cartDen R b v,
    cartScale R b v * v 1, cartScale R b v * v 2, cartScale R b v * v 3]

theorem cartFlow_chart (R s : ℝ) (w : SpacetimeFrequency) :
    cartFlow R (flowParameter s) (cartesian w) = cartesian (chartFinite R s w) := by
  funext i
  fin_cases i <;> rfl

theorem cartDen_chart (R s : ℝ) (w : SpacetimeFrequency) :
    cartDen R (flowParameter s) (cartesian w) = diamondDen R (flowParameter s) (eventCoords w) := rfl

def cartFlowMatrix (R b : ℝ) (v : Cartesian4) : Matrix (Fin 4) (Fin 4) ℝ :=
  cartScale R b v • boostMatrix (1+b*v 0/R) (b*v 1/R) (b*v 2/R) (b*v 3/R)

theorem boostNorm_cart (R b : ℝ) (v : Cartesian4) :
    boostNorm (1+b*v 0/R) (b*v 1/R) (b*v 2/R) (b*v 3/R) = cartDen R b v := by
  simp only [boostNorm, cartDen, cartRadiusSq, div_pow]
  ring

theorem cartFlow_hasFDerivAt (R b : ℝ) (v : Cartesian4) (hR : R ≠ 0)
    (hd : cartDen R b v ≠ 0) :
    HasFDerivAt (cartFlow R b) (Matrix.toLin' (cartFlowMatrix R b v)).toContinuousLinearMap v := by
  have e (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i v
  have hr := (((e 1).pow 2).add ((e 2).pow 2)).add ((e 3).pow 2)
  have ha := (((e 0).const_mul b).mul_const R⁻¹).const_add 1
  have hD := (ha.pow 2).sub ((hr.const_mul (b^2)).mul_const (R^2)⁻¹)
  have hN := (((e 0).add_const (R*b)).mul ha).sub ((hr.const_mul b).mul_const R⁻¹)
  have hi := (hasFDerivAt_inv hd).comp v hD
  have hΩ := hi.const_mul (1-b^2)
  have ht := hN.mul hi
  have hs (i : Fin 4) := hΩ.mul (e i)

  have matchDeriv {f g : Cartesian4 → ℝ} {F G : Cartesian4 →L[ℝ] ℝ}
      (h : HasFDerivAt g G v) (hf : f = g) (hF : ∀ u, F u = G u) :
      HasFDerivAt f F v := by
    rw [hf, ContinuousLinearMap.ext hF]
    exact h
  have hMat (u : Cartesian4) : (Matrix.toLin' (cartFlowMatrix R b v)) u =
      cartScale R b v •
        ((cartDen R b v)⁻¹ •
          (boostMatrixNum (1+b*v 0/R) (b*v 1/R) (b*v 2/R) (b*v 3/R) *ᵥ u)) := by
    rw [Matrix.toLin'_apply, cartFlowMatrix, boostMatrix, boostNorm_cart,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · apply matchDeriv ht
    · funext u
      simp [cartFlow, cartDen, cartNumerator, cartRadiusSq, div_eq_mul_inv]
    · intro u
      change ((Matrix.toLin' (cartFlowMatrix R b v)) u) 0 = _
      rw [hMat]
      simp [cartScale, boostMatrixNum, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        cartRadiusSq, div_eq_mul_inv]
      generalize hdval : cartDen R b v = d at hd ⊢
      field_simp [hR, hd]
      subst d
      simp only [cartDen, boostNorm, cartRadiusSq]
      field_simp [hR]
      ring
  all_goals
    first
    | change HasFDerivAt (fun u => cartFlow R b u 1) _ v
      apply matchDeriv (hs 1)
    | change HasFDerivAt (fun u => cartFlow R b u 2) _ v
      apply matchDeriv (hs 2)
    | change HasFDerivAt (fun u => cartFlow R b u 3) _ v
      apply matchDeriv (hs 3)
    · funext u
      simp [cartFlow, cartScale, div_eq_mul_inv]
    · intro u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap]
      have hm : (Matrix.toLin' (cartFlowMatrix R b v)).toContinuousLinearMap u = _ := hMat u
      rw [hm]
      simp [cartScale, boostMatrixNum, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        cartRadiusSq, div_eq_mul_inv]
      generalize hdval : cartDen R b v = d at hd ⊢
      field_simp [hR, hd]
      subst d
      simp only [cartDen, boostNorm, cartRadiusSq]
      field_simp [hR]
      ring

def chartFiniteJacobian (R s : ℝ) (w : SpacetimeFrequency) :
    SpacetimeFrequency →L[ℝ] SpacetimeFrequency :=
  cartesian.symm.toContinuousLinearMap.comp
    (((Matrix.toLin' (cartFlowMatrix R (flowParameter s) (cartesian w))).toContinuousLinearMap).comp
      cartesian.toContinuousLinearMap)

theorem chartFinite_hasFDerivAt {R : ℝ} (hR : 0 < R) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) :
    HasFDerivAt (chartFinite R s) (chartFiniteJacobian R s w) w := by
  have hd := (diamondDen_positive hR (flowParameter_abs_lt_one s) hw).ne'
  have h := cartFlow_hasFDerivAt R (flowParameter s) (cartesian w) hR.ne'
    (cartDen_chart R s w ▸ hd)
  have hh := cartesian.symm.toContinuousLinearMap.hasFDerivAt.comp w
    (h.comp w cartesian.toContinuousLinearMap.hasFDerivAt)
  convert hh using 1
  funext v
  change chartFinite R s v = cartesian.symm (cartFlow R (flowParameter s) (cartesian v))
  rw [cartFlow_chart, cartesian.symm_apply_apply]

theorem chartFiniteJacobian_abs_det {R : ℝ} (hR : 0 < R) {w : SpacetimeFrequency}
    (hw : w ∈ chartDiamond R) (s : ℝ) :
    |(chartFiniteJacobian R s w).det| = chartScale R s w ^ 4 := by
  change |LinearMap.det ((cartesianLinear.symm : Cartesian4 →ₗ[ℝ] SpacetimeFrequency) ∘ₗ
    Matrix.toLin' (cartFlowMatrix R (flowParameter s) (cartesian w)) ∘ₗ
    (cartesianLinear : SpacetimeFrequency →ₗ[ℝ] Cartesian4))| = _
  have he := LinearMap.det_conj (Matrix.toLin' (cartFlowMatrix R (flowParameter s) (cartesian w))) cartesianLinear.symm
  rw [LinearEquiv.symm_symm] at he
  rw [he, LinearMap.det_toLin', cartFlowMatrix, Matrix.det_smul, Fintype.card_fin,
    abs_mul, boostMatrix_abs_det _ _ _ _, mul_one]
  · change |chartScale R s w ^ 4| = _
    exact abs_of_nonneg (pow_nonneg (diamondScale_positive hR (flowParameter_abs_lt_one s) hw).le _)
  · rw [boostNorm_cart, cartDen_chart]
    exact (diamondDen_positive hR (flowParameter_abs_lt_one s) hw).ne'

theorem finiteTest_integral_transpose {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (W : ChartField) (s : ℝ) :
    (∫ w in chartDiamond R, cContract (finiteComplexTest R s φ w) (W w)) =
      ∫ w in chartDiamond R,
        cContract (complexCurvatureTest φ w) (chartFiniteField R s W w) :=
  finiteTest_integral_transpose_of_jacobian hR φ W s (chartFiniteJacobian R s)
    (fun _ hw => chartFinite_hasFDerivAt hR hw s)
    (fun _ hw => chartFiniteJacobian_abs_det hR hw s)

#print axioms finiteTest_integral_transpose

end Graviton.SchwartzFourier
