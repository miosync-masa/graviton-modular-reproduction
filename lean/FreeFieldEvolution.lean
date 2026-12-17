import FreeFieldPairing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Classical derivatives of the inverse-cone free curvature field. -/

noncomputable section

open scoped SchwartzMap ContDiff ComplexConjugate RealInnerProductSpace
open MeasureTheory Filter Set Complex Graviton.Axis
open Graviton.CurvaturePairing Graviton.CurvatureEnergy Graviton.ConformalVariation

namespace Graviton.SchwartzFourier

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

def phaseLinear (ξ : Space) : SpacetimeFrequency →L[ℝ] ℝ :=
  (2 * Real.pi) • (innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ Space) -
    kNorm ξ • ContinuousLinearMap.fst ℝ ℝ Space

def phaseExponent (ξ : Space) : SpacetimeFrequency →L[ℝ] ℂ :=
  I • Complex.ofRealCLM.comp (phaseLinear ξ)

theorem inverseConePhase_exp (ξ : Space) (w : SpacetimeFrequency) :
    inverseConePhase ξ w = exp (phaseExponent ξ w) := by
  rw [inverseConePhase, temporalPhase, spatialPhase, map_mul, ← Complex.exp_conj,
    ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [phaseExponent, phaseLinear, real_inner_comm, kNorm, map_ofNat]
  ring

theorem continuous_phaseExponent : Continuous phaseExponent := by
  unfold phaseExponent phaseLinear
  have h : Continuous (fun ξ : Space => (innerSL ℝ ξ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space)) :=
    ((ContinuousLinearMap.compL ℝ SpacetimeFrequency Space ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ Space)).continuous.comp (innerSL ℝ).continuous
  have h' : Continuous phaseLinear := by
    unfold phaseLinear
    exact (continuous_const.smul h).sub ((continuous_const.mul continuous_norm).smul continuous_const)
  exact continuous_const.smul (((ContinuousLinearMap.compL ℝ SpacetimeFrequency ℝ ℂ)
    Complex.ofRealCLM).continuous.comp h')

def inverseConeWaveDerivative (g : Space → ℂ) (w : SpacetimeFrequency) (ξ : Space) :
    SpacetimeFrequency →L[ℝ] ℂ :=
  (inverseConePhase ξ w * g ξ) • phaseExponent ξ

private theorem inverseCone_derivative_integrand (g : Space → ℂ) (w : SpacetimeFrequency)
    (ξ : Space) :
    HasFDerivAt (fun q => inverseConePhase ξ q * g ξ) (inverseConeWaveDerivative g w ξ) w := by
  simp_rw [inverseConeWaveDerivative, inverseConePhase_exp]
  have h := (((phaseExponent ξ).hasFDerivAt (x := w)).cexp).mul_const (g ξ) (𝕜 := ℝ)
  rw [← smul_smul, smul_comm]
  exact h

private theorem inverseCone_derivative_norm (g : Space → ℂ) (w : SpacetimeFrequency)
    (ξ : Space) :
    ‖inverseConeWaveDerivative g w ξ‖ ≤ ‖g ξ‖ * ‖phaseExponent ξ‖ := by
  rw [inverseConeWaveDerivative]
  simpa [norm_mul, inverseConePhase_norm] using
    (norm_smul_le (inverseConePhase ξ w * g ξ) (phaseExponent ξ))

private theorem inverseCone_derivative_measurable {g : Space → ℂ} (hg : Continuous g)
    (w : SpacetimeFrequency) :
    AEStronglyMeasurable (inverseConeWaveDerivative g w) volume := by
  apply Continuous.aestronglyMeasurable
  unfold inverseConeWaveDerivative
  simp_rw [inverseConePhase_exp]
  exact (((continuous_phaseExponent.clm_apply continuous_const).cexp).mul hg).smul
    continuous_phaseExponent

private theorem inverseCone_derivative_majorant {g : Space → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun ξ => ‖g ξ‖ * ‖phaseExponent ξ‖) := by
  apply (hg.norm.mul continuous_phaseExponent.norm).integrable_of_hasCompactSupport
  exact hgc.norm.mul_right

theorem inverseConeWave_hasFDerivAt {g : Space → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (w : SpacetimeFrequency) :
    HasFDerivAt (inverseConeWave g) (∫ ξ, inverseConeWaveDerivative g w ξ) w := by
  have hcont (q : SpacetimeFrequency) : Continuous (fun ξ => inverseConePhase ξ q * g ξ) := by
    simp_rw [inverseConePhase_exp]
    exact ((continuous_phaseExponent.clm_apply continuous_const).cexp).mul hg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ε := 1) zero_lt_one
    (Eventually.of_forall fun q => (hcont q).aestronglyMeasurable) ?_
    (inverseCone_derivative_measurable hg w)
    (Eventually.of_forall fun ξ q _ => inverseCone_derivative_norm g q ξ)
    (inverseCone_derivative_majorant hg hgc)
    (Eventually.of_forall fun ξ q _ => inverseCone_derivative_integrand g q ξ)
  apply (hg.integrable_of_hasCompactSupport hgc).norm.mono' (hcont w).aestronglyMeasurable
  filter_upwards with ξ
  simp [inverseConePhase_norm]

theorem inverseConeWave_C1 {g : Space → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContDiff ℝ 1 (inverseConeWave g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w => (inverseConeWave_hasFDerivAt hg hgc w).differentiableAt, ?_⟩
  have hd (w : SpacetimeFrequency) := (inverseConeWave_hasFDerivAt hg hgc w).fderiv
  rw [show fderiv ℝ (inverseConeWave g) = _ from funext hd]
  refine continuous_of_dominated (inverseCone_derivative_measurable hg)
    (fun w => Eventually.of_forall (inverseCone_derivative_norm g w))
    (inverseCone_derivative_majorant hg hgc) ?_
  filter_upwards with ξ
  unfold inverseConeWaveDerivative
  simp_rw [inverseConePhase_exp]
  exact (((phaseExponent ξ).continuous.cexp).mul continuous_const).smul continuous_const

#print axioms inverseConeWave_hasFDerivAt
#print axioms inverseConeWave_C1


private theorem inverseConeWave_fderiv_apply {g : Space → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (w d : SpacetimeFrequency) :
    fderiv ℝ (inverseConeWave g) w d =
      ∫ ξ, inverseConePhase ξ w * (phaseExponent ξ d * g ξ) := by
  rw [(inverseConeWave_hasFDerivAt hg hgc w).fderiv, ContinuousLinearMap.integral_apply]
  · apply integral_congr_ae
    filter_upwards with ξ
    simp [inverseConeWaveDerivative]
    ring
  · exact (inverseCone_derivative_majorant hg hgc).mono'
      (inverseCone_derivative_measurable hg w) (Eventually.of_forall (inverseCone_derivative_norm g w))

/-- One further derivative only multiplies the compact annular amplitude
by a continuous linear phase factor. -/
theorem inverseConeWave_C2 {g : Space → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContDiff ℝ 2 (inverseConeWave g) := by
  have h1 := inverseConeWave_C1 hg hgc
  have hn : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [hn, contDiff_succ_iff_fderiv_apply]
  refine ⟨h1.differentiable (by simp), by simp, fun d => ?_⟩
  have he : (fun w => fderiv ℝ (inverseConeWave g) w d) =
      inverseConeWave (fun ξ => phaseExponent ξ d * g ξ) :=
    funext fun w => inverseConeWave_fderiv_apply hg hgc w d
  rw [he]
  exact inverseConeWave_C1 ((continuous_phaseExponent.clm_apply continuous_const).mul hg)
    hgc.mul_left

@[simp] theorem phaseExponent_time (ξ : Space) :
    phaseExponent ξ (1,0) = -conePhase ξ := by
  simp [phaseExponent, phaseLinear, conePhase]
  ring

theorem phaseExponent_space (ξ : Space) (a : Axis) :
    phaseExponent ξ (0,basis a) = conePhase ξ * unitDirection ξ a := by
  have hinner : inner ℝ ξ (basis a) = ξ (index a) := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_left]
  by_cases h : ξ = 0
  · subst ξ
    simp [phaseExponent, phaseLinear, conePhase, kNorm]
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  simp [phaseExponent, phaseLinear, hinner, unitDirection, conePhase, kNorm]
  field_simp

private theorem inverseCone_derivative_component_integrable {g : Space → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (w d : SpacetimeFrequency) :
    Integrable (fun ξ => inverseConePhase ξ w * (phaseExponent ξ d * g ξ)) := by
  simp_rw [inverseConePhase_exp]
  refine ((((continuous_phaseExponent.clm_apply continuous_const).cexp).mul
    ((continuous_phaseExponent.clm_apply continuous_const).mul hg))).integrable_of_hasCompactSupport ?_
  exact (hgc.mul_left).mul_left

private theorem integral_sum3_space {f : Axis → Space → ℂ} (h : ∀ i, Integrable (f i)) :
    (∫ ξ, sum3 (fun i => f i ξ)) = sum3 (fun i => ∫ ξ, f i ξ) := by
  change (∫ ξ, (f x + f y) ξ + f z ξ) = _
  rw [integral_add ((h x).add (h y)) (h z), integral_add' (h x) (h y)]
  rfl

private theorem curl_inverseCone (g : Space → Tensor ℂ)
    (hg : ∀ i j, Continuous (fun ξ => g ξ i j) ∧ HasCompactSupport (fun ξ => g ξ i j))
    (w : SpacetimeFrequency) (i j : Axis) :
    fieldCurl (fun q a b => inverseConeWave (fun ξ => g ξ a b) q) w i j =
      ∫ ξ, inverseConePhase ξ w *
        (conePhase ξ * angularRotation (unitDirection ξ) (g ξ) i j) := by
  simp only [fieldCurl, fieldD, inverseConeWave_fderiv_apply (hg _ _).1 (hg _ _).2,
    ← integral_const_mul]
  let H (a b : Axis) (ξ : Space) :=
    eps i a b * (inverseConePhase ξ w * (phaseExponent ξ (0,basis a) * g ξ b j))
  have hH (a b : Axis) : Integrable (H a b) :=
    (inverseCone_derivative_component_integrable (hg b j).1 (hg b j).2 w (0,basis a)).const_mul _
  change (sum3 fun a => sum3 fun b => ∫ ξ, H a b ξ) = _
  simp_rw [← integral_sum3_space (fun b => hH _ b)]
  have hh (a : Axis) : Integrable (fun ξ => sum3 (fun b => H a b ξ)) :=
    ((hH a x).add (hH a y)).add (hH a z)
  rw [← integral_sum3_space hh]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [H, phaseExponent_space, angularRotation_apply, sum3]
  ring

theorem freeElectricWave_C1 (u : CoreTensor) : ChartC1 (freeElectricWave u) :=
  fun i j => inverseConeWave_C1 (freeElectricAmplitude_regular u i j).1
    (freeElectricAmplitude_regular u i j).2

theorem freeMagneticWave_C1 (u : CoreTensor) : ChartC1 (freeMagneticWave u) :=
  fun i j => inverseConeWave_C1 (freeMagneticAmplitude_regular u i j).1
    (freeMagneticAmplitude_regular u i j).2

theorem freeElectricWave_C2 (u : CoreTensor) (i j : Axis) :
    ContDiff ℝ 2 (fun w => freeElectricWave u w i j) :=
  inverseConeWave_C2 (freeElectricAmplitude_regular u i j).1
    (freeElectricAmplitude_regular u i j).2

theorem freeMagneticWave_C2 (u : CoreTensor) (i j : Axis) :
    ContDiff ℝ 2 (fun w => freeMagneticWave u w i j) :=
  inverseConeWave_C2 (freeMagneticAmplitude_regular u i j).1
    (freeMagneticAmplitude_regular u i j).2

theorem freeWaves_curl_system (u : CoreTensor) (hu : TT (pack u).val) (w : SpacetimeFrequency) :
    fieldD (1,0) (freeElectricWave u) w = fieldCurl (freeMagneticWave u) w ∧
    fieldD (1,0) (freeMagneticWave u) w = -fieldCurl (freeElectricWave u) w := by
  constructor <;> funext i j
  · rw [show fieldCurl (freeMagneticWave u) w i j = _ from
      curl_inverseCone _ (freeMagneticAmplitude_regular u) w i j]
    simp only [fieldD, freeElectricWave,
      inverseConeWave_fderiv_apply (freeElectricAmplitude_regular _ _ _).1
        (freeElectricAmplitude_regular _ _ _).2, phaseExponent_time]
    apply integral_congr_ae
    filter_upwards with ξ
    exact congrArg (fun T : Tensor ℂ => inverseConePhase ξ w * T i j)
      (freeAmplitudes_curl_system u hu ξ).1
  · change fieldD (1,0) (freeMagneticWave u) w i j = -fieldCurl (freeElectricWave u) w i j
    rw [show fieldCurl (freeElectricWave u) w i j = _ from
      curl_inverseCone _ (freeElectricAmplitude_regular u) w i j]
    simp only [fieldD, freeMagneticWave,
      inverseConeWave_fderiv_apply (freeMagneticAmplitude_regular _ _ _).1
        (freeMagneticAmplitude_regular _ _ _).2, phaseExponent_time,
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards with ξ
    have h := congrArg (fun T : Tensor ℂ => T i j) (freeAmplitudes_curl_system u hu ξ).2
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at h ⊢
    rw [h, mul_neg]

#print axioms freeWaves_curl_system


private def eventChartLinear : Event →ₗ[ℝ] SpacetimeFrequency where
  toFun := eventToChart
  map_add' := by
    intro p q
    apply Prod.ext rfl
    ext a
    rfl
  map_smul' := by
    intro c p
    apply Prod.ext rfl
    ext a
    rfl

private def eventChartCLM : Event →L[ℝ] SpacetimeFrequency :=
  eventChartLinear.toContinuousLinearMap

theorem freeElectricReal_C1 (u : CoreTensor) : ContDiff ℝ 1 (Function.uncurry (freeElectricReal u)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.reCLM.contDiff.comp ((freeElectricWave_C1 u i j).comp eventChartCLM.contDiff)

theorem freeMagneticReal_C1 (u : CoreTensor) : ContDiff ℝ 1 (Function.uncurry (freeMagneticReal u)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.reCLM.contDiff.comp ((freeMagneticWave_C1 u i j).comp eventChartCLM.contDiff)

private theorem amplitudeE_symm (u : CoreTensor) (hu : TT (pack u).val) (ξ : Space)
    (i j : Axis) : freeElectricAmplitude u ξ i j = freeElectricAmplitude u ξ j i :=
  congrArg (powerSymbol (3/2) ξ * ·) ((coreFiberTT u hu ξ).symm i j)

private theorem amplitudeB_symm (u : CoreTensor) (hu : TT (pack u).val) (ξ : Space)
    (i j : Axis) : freeMagneticAmplitude u ξ i j = freeMagneticAmplitude u ξ j i := by
  have h := congrArg ((powerSymbol (3/2) ξ * (-I)) * ·)
    ((coreFiberTT u hu ξ).unitCurl.symm i j)
  simpa [freeMagneticAmplitude, angularRotation, Pi.smul_apply, smul_eq_mul, mul_assoc] using h

theorem freeElectricReal_symm (u : CoreTensor) (hu : TT (pack u).val) (t : ℝ)
    (p : Position) (i j : Axis) : freeElectricReal u t p i j = freeElectricReal u t p j i := by
  unfold freeElectricReal freeElectricWave inverseConeWave
  simp_rw [amplitudeE_symm u hu _ i j]

theorem freeMagneticReal_symm (u : CoreTensor) (hu : TT (pack u).val) (t : ℝ)
    (p : Position) (i j : Axis) : freeMagneticReal u t p i j = freeMagneticReal u t p j i := by
  unfold freeMagneticReal freeMagneticWave inverseConeWave
  simp_rw [amplitudeB_symm u hu _ i j]

private theorem realWave_D {F : ChartField} (hF : ChartC1 F) (d w : SpacetimeFrequency)
    (i j : Axis) : fieldD d (realWave F) w i j = (fieldD d F w i j).re := by
  have h := ((hF i j).differentiable (by decide) w).hasFDerivAt
  have h' := Complex.ofRealCLM.hasFDerivAt.comp w (Complex.reCLM.hasFDerivAt.comp w h)
  change fderiv ℝ ((Complex.ofRealCLM : ℝ → ℂ) ∘
    ((Complex.reCLM : ℂ → ℝ) ∘ fun q => F q i j)) w d = _
  rw [h'.fderiv]
  rfl

private theorem realWave_curl {F : ChartField} (hF : ChartC1 F)
    (w : SpacetimeFrequency) (i j : Axis) :
    fieldCurl (realWave F) w i j = (fieldCurl F w i j).re := by
  cases i <;> simp [fieldCurl, realWave_D hF, sum3, eps, Complex.add_re,
    Complex.ofReal_add, Complex.ofReal_neg]

theorem chartElectric_real_eq (u : CoreTensor) :
    realChart (freeElectricReal u) = realWave (freeElectricWave u) := by
  funext w i j
  change ((freeElectricWave u (eventToChart (eventCoords w)) i j).re : ℂ) = _
  rw [eventToChart_eventCoords]
  rfl

theorem chartMagnetic_real_eq (u : CoreTensor) :
    realChart (freeMagneticReal u) = realWave (freeMagneticWave u) := by
  funext w i j
  change ((freeMagneticWave u (eventToChart (eventCoords w)) i j).re : ℂ) = _
  rw [eventToChart_eventCoords]
  rfl

theorem freeReal_residual_zero (u : CoreTensor) (hu : TT (pack u).val) :
    chartResidualE (realChart (freeElectricReal u)) (realChart (freeMagneticReal u)) = 0 ∧
    chartResidualB (realChart (freeElectricReal u)) (realChart (freeMagneticReal u)) = 0 := by
  rw [chartElectric_real_eq, chartMagnetic_real_eq]
  have hEs (w : SpacetimeFrequency) (i j : Axis) :
      fieldD (1,0) (freeElectricWave u) w i j = fieldD (1,0) (freeElectricWave u) w j i := by
    unfold fieldD
    rw [show (fun q => freeElectricWave u q i j) = (fun q => freeElectricWave u q j i) by
      funext q
      simp only [freeElectricWave, inverseConeWave, amplitudeE_symm u hu _ i j]]
  have hBs (w : SpacetimeFrequency) (i j : Axis) :
      fieldD (1,0) (freeMagneticWave u) w i j = fieldD (1,0) (freeMagneticWave u) w j i := by
    unfold fieldD
    rw [show (fun q => freeMagneticWave u q i j) = (fun q => freeMagneticWave u q j i) by
      funext q
      simp only [freeMagneticWave, inverseConeWave, amplitudeB_symm u hu _ i j]]
  constructor <;> funext w i j
  · simp only [chartResidualE, Pi.sub_apply, realWave_D (freeElectricWave_C1 u),
      symTensor, realWave_curl (freeMagneticWave_C1 u),
      ← (freeWaves_curl_system u hu w).1, ← hEs w i j, Pi.zero_apply]
    ring
  · simp only [chartResidualB, Pi.add_apply, realWave_D (freeMagneticWave_C1 u),
      symTensor, realWave_curl (freeElectricWave_C1 u), Pi.zero_apply]
    have h (a b : Axis) : (fieldCurl (freeElectricWave u) w a b).re =
        -(fieldD (1,0) (freeMagneticWave u) w a b).re := by
      have hh : fieldD (1,0) (freeMagneticWave u) w a b =
          -fieldCurl (freeElectricWave u) w a b := by
        rw [(freeWaves_curl_system u hu w).2]
        rfl
      rw [hh, Complex.neg_re, neg_neg]
    rw [h i j, h j i, ← hBs w i j]
    push_cast
    ring

theorem freeReal_system_in_diamond {R : ℝ} (u : CoreTensor) (hu : TT (pack u).val)
    {q : Event} (hq : q ∈ diamond R) :
    Nonempty (SymmetricSystemAt (freeElectricReal u) (freeMagneticReal u) q.1 q.2) := by
  refine system_of_chart_weak (freeElectricReal_C1 u) (freeMagneticReal_C1 u)
    (freeElectricReal_symm u hu) (freeMagneticReal_symm u hu) (fun φ _ => ?_) hq
  rw [(freeReal_residual_zero u hu).1, (freeReal_residual_zero u hu).2]
  simp [chartSmear, cContract, sum3]

#print axioms freeReal_system_in_diamond

end Graviton.SchwartzFourier
