import FreeFieldAmplitude
import CurvaturePairing

/-! The spatial Fourier Hilbert inner product equals the spacetime
pairing with the inverse-cone free field. -/

noncomputable section

open scoped SchwartzMap ContDiff ComplexConjugate BigOperators
open MeasureTheory Filter Set Complex Graviton.Axis

namespace Graviton.SchwartzFourier

/-- Inverse-cone phase: positive spatial frequency and negative
positive-energy time evolution, with no extra normalization factor. -/
def inverseConePhase (ξ : Space) (w : SpacetimeFrequency) : ℂ :=
  conj (temporalPhase (-‖ξ‖) w.1 * spatialPhase ξ w.2)

theorem inverseConePhase_norm (ξ : Space) (w : SpacetimeFrequency) :
    ‖inverseConePhase ξ w‖ = 1 := by
  simp [inverseConePhase, norm_spatialPhase, norm_temporalPhase]

private theorem inverseConePhase_continuous :
    Continuous (fun z : SpacetimeFrequency × Space => inverseConePhase z.2 z.1) := by
  unfold inverseConePhase temporalPhase spatialPhase
  fun_prop

/-- The ordinary inverse-cone integral, without polar coordinates. -/
def inverseConeWave (g : Space → ℂ) (w : SpacetimeFrequency) : ℂ :=
  ∫ ξ : Space, inverseConePhase ξ w * g ξ

private theorem inverseCone_pairKernel_integrable (f : SpacetimeSchwartz)
    {g : Space → ℂ} (hg : Integrable g) :
    Integrable (fun z : SpacetimeFrequency × Space =>
      conj (f z.1) * (inverseConePhase z.2 z.1 * g z.2))
      ((volume : Measure SpacetimeFrequency).prod (volume : Measure Space)) := by
  have hf : Integrable (f : SpacetimeFrequency → ℂ) (volume : Measure SpacetimeFrequency) := by
    rw [Measure.volume_eq_prod]
    exact f.integrable
  apply (hf.norm.mul_prod hg.norm).mono'
  · have hcont : Continuous (fun z : SpacetimeFrequency × Space => conj (f z.1)) :=
      continuous_conj.comp (f.continuous.comp continuous_fst)
    exact hcont.aestronglyMeasurable.mul (inverseConePhase_continuous.aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd)
  · filter_upwards with w
    simp [inverseConePhase_norm]

/-- Move the spacetime Fourier evaluation from the rapidly
decaying test to the inverse-cone field. The complex test is conjugated
because the Hilbert inner product is linear in its second argument. -/
theorem inverseCone_scalar_pairing (f : SpacetimeSchwartz) {g : Space → ℂ} (hg : Integrable g) :
    (∫ ξ, conj (coneTest f ξ) * g ξ) =
      ∫ w, conj (f w) * inverseConeWave g w := by
  let B := fun (w : SpacetimeFrequency) (ξ : Space) =>
    conj (f w) * (inverseConePhase ξ w * g ξ)
  have hI : Integrable (Function.uncurry B)
      ((volume : Measure SpacetimeFrequency).prod (volume : Measure Space)) :=
    inverseCone_pairKernel_integrable f hg
  calc
    (∫ ξ, conj (coneTest f ξ) * g ξ) = ∫ ξ, ∫ w, B w ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      change conj (spacetimeFourier f (-‖ξ‖,ξ)) * g ξ = _
      rw [spacetimeFourier_product, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with w
      simp [B, inverseConePhase]
      ring
    _ = ∫ w, ∫ ξ, B w ξ := (integral_integral_swap hI).symm
    _ = _ := by simp only [B, inverseConeWave, integral_const_mul]

/-- The physical free electric and magnetic spacetime waves associated
with annular initial momentum data. Their real parts are the real
curvature fields used by the classical pairing. -/
def freeElectricWave (u : CoreTensor) : ChartField :=
  fun w i j => inverseConeWave (fun ξ => freeElectricAmplitude u ξ i j) w

def freeMagneticWave (u : CoreTensor) : ChartField :=
  fun w i j => inverseConeWave (fun ξ => freeMagneticAmplitude u ξ i j) w

def conjugateTests (P : SpacetimeTensor) (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => conj (P i j w)

private theorem inner_toLp_component (f : Space → ℂ) (hf : MemLp f 2 volume) (g : SMap) :
    inner ℂ (hf.toLp f) (intoL2 g) = ∫ ξ, conj (f ξ) * g ξ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hg : (intoL2 g : Space → ℂ) =ᵐ[volume] g := g.coeFn_toLp 2 volume
  filter_upwards [hf.coeFn_toLp, hg] with ξ hξ hgξ
  rw [hξ,hgξ]
  exact RCLike.inner_apply' _ _

private theorem tensorAxisSum (f : Axis → ℂ) : (∑ i, f i) = sum3 f := by
  have hu : (Finset.univ : Finset Axis) = {x,y,z} := by
    ext i
    cases i <;> simp
  rw [hu]
  simp [sum3, Finset.sum_insert, add_assoc]

private theorem integral_sum3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Axis → X → ℂ} (h : ∀ i, Integrable (f i) μ) :
    (∫ w, sum3 (fun i => f i w) ∂μ) = sum3 (fun i => ∫ w, f i w ∂μ) := by
  change (∫ w, ((f x + f y) + f z) w ∂μ) = _
  rw [integral_add' ((h x).add (h y)) (h z), integral_add' (h x) (h y)]
  rfl

private theorem integrable_sum3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Axis → X → ℂ} (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun w => sum3 (fun i => f i w)) μ :=
  ((h x).add (h y)).add (h z)

/-- The actual L² inner product is the integral of the pointwise
Frobenius product, with the same representatives as the cone theorem. -/
theorem inner_timeSmearingL2_core (P Q : SpacetimeTensor) (hP : SymmetricTests P)
    (hQ : SymmetricTests Q) (u : CoreTensor) :
    inner ℂ (timeSmearingL2 P Q hP hQ) (coreFourierL2 u) =
      ∫ ξ, tensorInner (timeSmearedCurvature P Q ξ) (fun i j => ft (u i j).val ξ) := by
  let f : Axis → Axis → Space → ℂ := fun i j ξ => timeSmearedCurvature P Q ξ i j
  let g : Axis → Axis → SMap := fun i j => ft (u i j).val
  have hf (i j : Axis) : MemLp (f i j) 2 volume := timeSmearing_memLp P Q hP hQ i j
  have hi (i j : Axis) : Integrable (fun ξ => conj (f i j ξ) * g i j ξ) := by
    have hg : (intoL2 (g i j) : Space → ℂ) =ᵐ[volume] (g i j) := (g i j).coeFn_toLp 2 volume
    apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hf i j).toLp (f i j)) (intoL2 (g i j))).congr
    filter_upwards [(hf i j).coeFn_toLp, hg] with ξ hξ hξ'
    rw [hξ, hξ']
    exact RCLike.inner_apply' _ _
  simp only [timeSmearingL2, coreFourierL2, PiLp.inner_apply, PiLp.toLp_apply,
    inner_toLp_component, tensorAxisSum, tensorInner]
  rw [integral_sum3 (fun i => integrable_sum3 (hi i))]
  simp_rw [integral_sum3 (hi _)]
  rfl

#print axioms inverseCone_scalar_pairing
#print axioms inner_timeSmearingL2_core


private theorem integrable_inverse_pair_right (f : SpacetimeSchwartz) {g : Space → ℂ}
    (hg : Integrable g) : Integrable (fun w => conj (f w) * inverseConeWave g w) := by
  simpa only [inverseConeWave, integral_const_mul] using
    (inverseCone_pairKernel_integrable f hg).integral_prod_left

private theorem integrable_inverse_pair_left (f : SpacetimeSchwartz) {g : Space → ℂ}
    (hg : Integrable g) : Integrable (fun ξ => conj (coneTest f ξ) * g ξ) := by
  have hh := (inverseCone_pairKernel_integrable f hg).integral_prod_right
  apply hh.congr
  filter_upwards with ξ
  change (∫ w, conj (f w) * (inverseConePhase ξ w * g ξ)) =
    conj (spacetimeFourier f (-‖ξ‖,ξ)) * g ξ
  rw [spacetimeFourier_product, ← integral_conj, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  simp [inverseConePhase]
  ring

private theorem inverseCone_tensor_pairing (P : SpacetimeTensor) (G : Space → Tensor ℂ)
    (hG : ∀ i j, Integrable (fun ξ => G ξ i j)) :
    (∫ ξ, tensorInner (coneTestTensor P ξ) (G ξ)) =
      ∫ w, cContract (conjugateTests P w) (fun i j => inverseConeWave (fun ξ => G ξ i j) w) := by
  have hl (i j : Axis) := integrable_inverse_pair_left (P i j) (hG i j)
  have hr (i j : Axis) := integrable_inverse_pair_right (P i j) (hG i j)
  change (∫ ξ, sum3 (fun i => sum3 (fun j => conj (coneTest (P i j) ξ) * G ξ i j))) =
    ∫ w, sum3 (fun i => sum3 (fun j => conj (P i j w) * inverseConeWave (fun ξ => G ξ i j) w))
  rw [integral_sum3 (fun i => integrable_sum3 (hl i)),
    integral_sum3 (fun i => integrable_sum3 (hr i))]
  simp_rw [integral_sum3 (hl _), integral_sum3 (hr _), inverseCone_scalar_pairing (P _ _) (hG _ _)]

/-- Complex identity before restricting the component tests to be real.
The left-hand side really is the L² inner product with the already
constructed spacetime smear, not a new pairing definition. -/
theorem inner_timeSmearing_freeWaves (P Q : SpacetimeTensor) (hP : SymmetricTests P)
    (hQ : SymmetricTests Q) (u : CoreTensor) (hu : TT (pack u).val) :
    inner ℂ (timeSmearingL2 P Q hP hQ) (coreFourierL2 u) =
      ∫ w, cContract (conjugateTests P w) (freeElectricWave u w) +
        cContract (conjugateTests Q w) (freeMagneticWave u w) := by
  rw [inner_timeSmearingL2_core]
  simp_rw [inner_cone_amplitudes P Q u _ (coreFiberTT u hu _)]
  have hPe (i j : Axis) :=
    integrable_inverse_pair_left (P i j) (freeElectricAmplitude_integrable u i j)
  have hQb (i j : Axis) :=
    integrable_inverse_pair_left (Q i j) (freeMagneticAmplitude_integrable u i j)
  have hPe' (i j : Axis) :=
    integrable_inverse_pair_right (P i j) (freeElectricAmplitude_integrable u i j)
  have hQb' (i j : Axis) :=
    integrable_inverse_pair_right (Q i j) (freeMagneticAmplitude_integrable u i j)
  have hL : Integrable (fun ξ => tensorInner (coneTestTensor P ξ) (freeElectricAmplitude u ξ)) :=
    integrable_sum3 (fun i => integrable_sum3 (hPe i))
  have hL' : Integrable (fun ξ => tensorInner (coneTestTensor Q ξ) (freeMagneticAmplitude u ξ)) :=
    integrable_sum3 (fun i => integrable_sum3 (hQb i))
  have hR : Integrable (fun w => cContract (conjugateTests P w) (freeElectricWave u w)) :=
    integrable_sum3 (fun i => integrable_sum3 (hPe' i))
  have hR' : Integrable (fun w => cContract (conjugateTests Q w) (freeMagneticWave u w)) :=
    integrable_sum3 (fun i => integrable_sum3 (hQb' i))
  rw [integral_add hL hL', inverseCone_tensor_pairing P _ (freeElectricAmplitude_integrable u),
    inverseCone_tensor_pairing Q _ (freeMagneticAmplitude_integrable u)]
  exact (integral_add hR hR').symm


def realWave (F : ChartField) : ChartField := fun w i j => (F w i j).re

abbrev RealTests (P : SpacetimeTensor) : Prop := ∀ i j w, (P i j w).im = 0

/-- The real smearing/inner-product correspondence on symmetric real
spacetime tests and the concrete annular TT core. -/
theorem re_inner_timeSmearing_freeWaves (P Q : SpacetimeTensor) (hP : SymmetricTests P)
    (hQ : SymmetricTests Q) (hPr : RealTests P) (hQr : RealTests Q)
    (u : CoreTensor) (hu : TT (pack u).val) :
    (inner ℂ (timeSmearingL2 P Q hP hQ) (coreFourierL2 u)).re =
      (chartSmear P Q (realWave (freeElectricWave u)) (realWave (freeMagneticWave u))).re := by
  rw [inner_timeSmearing_freeWaves P Q hP hQ u hu]
  have hreal (P' : SpacetimeTensor) (hR : RealTests P') (F : ChartField) (w : SpacetimeFrequency) :
      (cContract (conjugateTests P' w) (F w)).re =
        (cContract (evalTests P' w) (realWave F w)).re := by
    simp [cContract, sum3, conjugateTests, evalTests, realWave, Complex.mul_re, hR]
  have hPe (i j : Axis) :=
    integrable_inverse_pair_right (P i j) (freeElectricAmplitude_integrable u i j)
  have hQb (i j : Axis) :=
    integrable_inverse_pair_right (Q i j) (freeMagneticAmplitude_integrable u i j)
  have hI : Integrable (fun w =>
      cContract (conjugateTests P w) (freeElectricWave u w) +
        cContract (conjugateTests Q w) (freeMagneticWave u w)) :=
    (integrable_sum3 (fun i => integrable_sum3 (hPe i))).add
      (integrable_sum3 (fun i => integrable_sum3 (hQb i)))
  have hJ : Integrable (fun w =>
      cContract (evalTests P w) (realWave (freeElectricWave u) w) +
        cContract (evalTests Q w) (realWave (freeMagneticWave u) w)) := by
    have haux (f : SpacetimeSchwartz) (hf : ∀ w, (f w).im = 0) {g : Space → ℂ}
        (hg : Integrable g) : Integrable (fun w => f w * ((inverseConeWave g w).re : ℂ)) := by
      apply (Complex.ofRealCLM.integrable_comp (Complex.reCLM.integrable_comp
        (integrable_inverse_pair_right f hg))).congr
      filter_upwards with w
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hf]
    exact (integrable_sum3 (fun i => integrable_sum3 (fun j =>
      haux (P i j) (hPr i j) (freeElectricAmplitude_integrable u i j)))).add
        (integrable_sum3 (fun i => integrable_sum3 (fun j =>
          haux (Q i j) (hQr i j) (freeMagneticAmplitude_integrable u i j))))
  change Complex.reCLM (∫ w, _) = Complex.reCLM (∫ w, _)
  rw [← Complex.reCLM.integral_comp_comm hI, ← Complex.reCLM.integral_comp_comm hJ]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Complex.reCLM_apply, Complex.add_re, hreal P hPr, hreal Q hQr]

#print axioms inner_timeSmearing_freeWaves
#print axioms re_inner_timeSmearing_freeWaves


open Graviton.CurvaturePairing

/-- These are the real fields in the coordinates of the local
uniqueness theorem, not a second choice of Fourier convention. -/
def freeElectricReal (u : CoreTensor) : Graviton.CurvatureEnergy.Field :=
  fun t p i j => (freeElectricWave u (eventToChart (t,p)) i j).re

def freeMagneticReal (u : CoreTensor) : Graviton.CurvatureEnergy.Field :=
  fun t p i j => (freeMagneticWave u (eventToChart (t,p)) i j).re

@[simp] theorem eventToChart_eventCoords (w : SpacetimeFrequency) :
    eventToChart (eventCoords w) = w := by
  refine Prod.ext ?_ ?_
  · rfl
  · ext i
    fin_cases i <;> rfl

private theorem realChart_freeElectricReal (u : CoreTensor) :
    realChart (freeElectricReal u) = realWave (freeElectricWave u) := by
  funext w i j
  change ((freeElectricWave u (eventToChart (eventCoords w)) i j).re : ℂ) = _
  rw [eventToChart_eventCoords]
  rfl

private theorem realChart_freeMagneticReal (u : CoreTensor) :
    realChart (freeMagneticReal u) = realWave (freeMagneticWave u) := by
  funext w i j
  change ((freeMagneticWave u (eventToChart (eventCoords w)) i j).re : ℂ) = _
  rw [eventToChart_eventCoords]
  rfl

/-- The smearing-representation input of the local-pairing theorem,
proved against a canonical annular TT vector in the physical chart.
An isometric embedding relates this ambient Fourier inner product
to the physical Hilbert-space inner product. -/
theorem localTest_real_pairing {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    (he : RealTests φ.e) (hb : RealTests φ.b) (u : CoreTensor) (hu : TT (pack u).val) :
    (chartSmear φ.e φ.b (realChart (freeElectricReal u)) (realChart (freeMagneticReal u))).re =
      (inner ℂ φ.vector (coreFourierL2 u)).re := by
  rw [realChart_freeElectricReal, realChart_freeMagneticReal]
  exact (re_inner_timeSmearing_freeWaves φ.e φ.b φ.symE φ.symB he hb u hu).symm

#print axioms localTest_real_pairing


theorem coreFourierL2_smul (c : ℂ) (u : CoreTensor) :
    coreFourierL2 (c • u) = c • coreFourierL2 u := by
  apply WithLp.ofLp_injective
  funext i
  apply WithLp.ofLp_injective
  funext j
  change intoL2 (ft (c • (u i j).val)) = c • intoL2 (ft (u i j).val)
  rw [map_smul, map_smul]

theorem TT_pack_smul (c : ℂ) (u : CoreTensor) (hu : TT (pack u).val) :
    TT (pack (c • u)).val := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact congrArg (c • ·) (hu.1 i j)
  · intro j
    change partialD x (c • (u x j).val) + partialD y (c • (u y j).val) +
      partialD z (c • (u z j).val) = 0
    simp only [map_smul, ← smul_add]
    change c • divergence (pack u).val j = 0
    rw [hu.2.1, smul_zero]
  · change c • (u x x).val + c • (u y y).val + c • (u z z).val = 0
    simp only [← smul_add]
    change c • stressTrace (pack u).val = 0
    rw [hu.2.2, smul_zero]

/-- Pairing with the free curvature evolution of the canonical
velocity, with the opposite signs on the two generator slots visible. -/
theorem localTest_velocity_pairing {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    (he : RealTests φ.e) (hb : RealTests φ.b) (R : ℝ) (hR : R ≠ 0)
    (u : CoreTensor) (hu : TT (pack u).val) :
    (chartSmear φ.e φ.b (realChart (freeElectricReal ((-I) • kCore R hR u)))
        (realChart (freeMagneticReal ((-I) • kCore R hR u)))).re =
      (inner ℂ φ.vector ((-I) • coreFourierL2 (kCore R hR u))).re := by
  rw [← coreFourierL2_smul]
  exact localTest_real_pairing φ he hb _ (TT_pack_smul _ _ (kCore_TT R hR u hu))

#print axioms localTest_velocity_pairing

end Graviton.SchwartzFourier
