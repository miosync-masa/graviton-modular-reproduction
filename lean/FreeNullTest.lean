import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import FreeNullCone

/-! The free curvature equation transposed on the actual spacetime
Schwartz tests, and its vanishing positive-energy smear. -/
noncomputable section

open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff
open MeasureTheory Complex Graviton.Axis

namespace Graviton.SchwartzFourier

def spacetimeDirectional (v : SpacetimeFrequency) : SpacetimeSchwartz →L[ℂ] SpacetimeSchwartz :=
  SchwartzMap.pderivCLM ℂ v

private theorem derivative_pullback (f : SpacetimeSchwartz) (v : SpacetimeFrequency) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeCoords (spacetimeDirectional v f) =
      SchwartzMap.pderivCLM ℂ (spacetimeCoords.symm v)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeCoords f) := by
  ext z
  change fderiv ℝ (f : SpacetimeFrequency → ℂ) (spacetimeCoords z) v =
    fderiv ℝ (fun q : EuclideanSpacetime => f (spacetimeCoords q)) z (spacetimeCoords.symm v)
  have hh := (f.differentiable (spacetimeCoords z)).hasFDerivAt.comp z spacetimeCoords.hasFDerivAt
  change _ = fderiv ℝ ((f : SpacetimeFrequency → ℂ) ∘ spacetimeCoords) z (spacetimeCoords.symm v)
  rw [hh.fderiv]
  simp

/-- The derivative theorem for the *same* spacetime Fourier transform
used to identify the time smeared curvature. -/
theorem spacetimeFourier_directional (f : SpacetimeSchwartz) (v w : SpacetimeFrequency) :
    spacetimeFourier (spacetimeDirectional v f) w =
      ((2 * (Real.pi : ℂ) * I) *
        (inner ℝ (spacetimeCoords.symm v) (spacetimeCoords.symm w) : ℂ)) *
        spacetimeFourier f w := by
  unfold spacetimeFourier
  rw [derivative_pullback]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeCoords f
  let a := spacetimeCoords.symm v
  let b := spacetimeCoords.symm w
  have hd : Integrable (fderiv ℝ (g : EuclideanSpacetime → ℂ)) := by
    simpa only [SchwartzMap.fderivCLM_apply] using
      (SchwartzMap.fderivCLM ℂ g).integrable (μ := volume)
  change 𝓕 (fun q => fderiv ℝ (g : EuclideanSpacetime → ℂ) q a) b =
    ((2 * (Real.pi : ℂ) * I) * (inner ℝ a b : ℂ)) * 𝓕 (g : EuclideanSpacetime → ℂ) b
  rw [← Real.fourierIntegral_continuousLinearMap_apply hd,
    Real.fourierIntegral_fderiv g.integrable g.differentiable hd]
  simp [VectorFourier.fourierSMulRight_apply, innerSL_apply, real_inner_comm b a,
    Complex.real_smul, smul_eq_mul, mul_assoc]
  ring

def testTime : SpacetimeSchwartz →L[ℂ] SpacetimeSchwartz := spacetimeDirectional (1,0)
def testSpace (a : Axis) : SpacetimeSchwartz →L[ℂ] SpacetimeSchwartz :=
  spacetimeDirectional (0,basis a)

private theorem time_inner (s : ℝ) (ξ : Space) :
    inner ℝ (spacetimeCoords.symm (1,0)) (spacetimeCoords.symm (s,ξ)) = s := by
  simp [WithLp.prod_inner_apply, spacetimeCoords]

private theorem space_inner (a : Axis) (s : ℝ) (ξ : Space) :
    inner ℝ (spacetimeCoords.symm (0,basis a)) (spacetimeCoords.symm (s,ξ)) = ξ (index a) := by
  simp [WithLp.prod_inner_apply, spacetimeCoords, basis, EuclideanSpace.inner_single_left]

def coneTest (f : SpacetimeSchwartz) (ξ : Space) : ℂ := onCone (spacetimeFourier f) ξ

def conePhase (ξ : Space) : ℂ := (kNorm ξ : ℂ) * I

theorem coneTest_time (f : SpacetimeSchwartz) (ξ : Space) :
    coneTest (testTime f) ξ = -conePhase ξ * coneTest f ξ := by
  change spacetimeFourier (spacetimeDirectional (1,0) f) (-‖ξ‖,ξ) = _
  rw [spacetimeFourier_directional, time_inner]
  change _ = -conePhase ξ * spacetimeFourier f (-‖ξ‖,ξ)
  unfold conePhase kNorm
  push_cast
  ring

theorem coneTest_space (a : Axis) (f : SpacetimeSchwartz) {ξ : Space} (hξ : ξ ≠ 0) :
    coneTest (testSpace a f) ξ = conePhase ξ * unitDirection ξ a * coneTest f ξ := by
  change spacetimeFourier (spacetimeDirectional (0,basis a) f) (-‖ξ‖,ξ) = _
  rw [spacetimeFourier_directional, space_inner]
  change _ = conePhase ξ * unitDirection ξ a * spacetimeFourier f (-‖ξ‖,ξ)
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  unfold conePhase kNorm unitDirection
  push_cast
  field_simp

#print axioms spacetimeFourier_directional
#print axioms coneTest_time
#print axioms coneTest_space


/-- The component Fourier evaluation is linear in the test function. -/
def coneTestLinear (ξ : Space) : SpacetimeSchwartz →ₗ[ℂ] ℂ where
  toFun f := coneTest f ξ
  map_add' f g := by
    simp [coneTest, onCone, spacetimeFourier, map_add, SchwartzMap.add_apply]
  map_smul' c f := by
    simp [coneTest, onCone, spacetimeFourier, map_smul, SchwartzMap.smul_apply]

def coneTestTensor (P : SpacetimeTensor) (ξ : Space) : Tensor ℂ :=
  fun i j => coneTestLinear ξ (P i j)

/-- One-sided spatial curl of a spacetime component test. -/
def rawTestCurl (P : SpacetimeTensor) : SpacetimeTensor := fun i j =>
  match i with
  | x => testSpace y (P z j) - testSpace z (P y j)
  | y => testSpace z (P x j) - testSpace x (P z j)
  | z => testSpace x (P y j) - testSpace y (P x j)

/-- The test-space transpose must preserve symmetry even on tests that
are not transverse. -/
def symTestCurl (P : SpacetimeTensor) : SpacetimeTensor := fun i j =>
  (1/2 : ℂ) • (rawTestCurl P i j + rawTestCurl P j i)

def freeTransposeE (P Q : SpacetimeTensor) : SpacetimeTensor :=
  fun i j => -testTime (P i j) + symTestCurl Q i j

def freeTransposeB (P Q : SpacetimeTensor) : SpacetimeTensor :=
  fun i j => -testTime (Q i j) - symTestCurl P i j

theorem freeTransposeE_symmetric (P Q : SpacetimeTensor) (hP : SymmetricTests P) :
    SymmetricTests (freeTransposeE P Q) := by
  intro i j
  simp only [freeTransposeE, symTestCurl, hP i j, add_comm (rawTestCurl Q i j)]

theorem freeTransposeB_symmetric (P Q : SpacetimeTensor) (hQ : SymmetricTests Q) :
    SymmetricTests (freeTransposeB P Q) := by
  intro i j
  simp only [freeTransposeB, symTestCurl, hQ i j, add_comm (rawTestCurl P i j)]

private theorem raw_curl_symbol (P : SpacetimeTensor) {ξ : Space} (hξ : ξ ≠ 0) :
    coneTestTensor (rawTestCurl P) ξ =
      conePhase ξ • angularRotation (unitDirection ξ) (coneTestTensor P ξ) := by
  funext i j
  cases i <;> simp only [coneTestTensor, rawTestCurl, map_sub, Pi.smul_apply, smul_eq_mul,
    angularRotation_apply, sum3, eps]
  all_goals
    simp only [coneTestLinear, LinearMap.coe_mk, AddHom.coe_mk, coneTest_space _ _ hξ]
    ring

theorem sym_curl_symbol (P : SpacetimeTensor) {ξ : Space} (hξ : ξ ≠ 0) :
    coneTestTensor (symTestCurl P) ξ =
      conePhase ξ • symTensor (angularRotation (unitDirection ξ) (coneTestTensor P ξ)) := by
  have h (i j : Axis) := congrFun (congrFun (raw_curl_symbol P hξ) i) j
  funext i j
  change coneTestLinear ξ ((1/2 : ℂ) • (rawTestCurl P i j + rawTestCurl P j i)) = _
  rw [map_smul, map_add, ← show coneTestTensor (rawTestCurl P) ξ i j =
      coneTestLinear ξ (rawTestCurl P i j) from rfl,
    ← show coneTestTensor (rawTestCurl P) ξ j i = coneTestLinear ξ (rawTestCurl P j i) from rfl,
    h i j, h j i]
  simp only [Pi.smul_apply, smul_eq_mul, symTensor]
  ring

theorem transposeE_symbol (P Q : SpacetimeTensor) {ξ : Space} (hξ : ξ ≠ 0) :
    coneTestTensor (freeTransposeE P Q) ξ =
      conePhase ξ • (coneTestTensor P ξ +
        symTensor (angularRotation (unitDirection ξ) (coneTestTensor Q ξ))) := by
  funext i j
  have hc := congrFun (congrFun (sym_curl_symbol Q hξ) i) j
  change coneTestLinear ξ (-testTime (P i j) + symTestCurl Q i j) = _
  rw [map_add, map_neg, ← show coneTestTensor (symTestCurl Q) ξ i j =
      coneTestLinear ξ (symTestCurl Q i j) from rfl, hc]
  simp only [coneTestTensor, coneTestLinear, LinearMap.coe_mk, AddHom.coe_mk,
    coneTest_time, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem transposeB_symbol (P Q : SpacetimeTensor) {ξ : Space} (hξ : ξ ≠ 0) :
    coneTestTensor (freeTransposeB P Q) ξ =
      conePhase ξ • (coneTestTensor Q ξ -
        symTensor (angularRotation (unitDirection ξ) (coneTestTensor P ξ))) := by
  funext i j
  have hc := congrFun (congrFun (sym_curl_symbol P hξ) i) j
  change coneTestLinear ξ (-testTime (Q i j) - symTestCurl P i j) = _
  rw [map_sub, map_neg, ← show coneTestTensor (symTestCurl P) ξ i j =
      coneTestLinear ξ (symTestCurl P i j) from rfl, hc]
  simp only [coneTestTensor, coneTestLinear, LinearMap.coe_mk, AddHom.coe_mk,
    coneTest_time, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem nullMode (n : Vec ℂ) (hn : dot n n = 1) (p q : Tensor ℂ)
    (hp : ∀ i j, p i j = p j i) (hq : ∀ i j, q i j = q j i) (k : ℝ) :
    angularE n ((((k : ℂ) * I)) • (p + symTensor (angularRotation n q))) +
      angularB n ((((k : ℂ) * I)) • (q - symTensor (angularRotation n p))) = 0 := by
  have ht : FiberTT n (angularE n p) :=
    ⟨project_symmetric n p hp, project_transverse n p hn, project_trace n p hn⟩
  have hJ (S : Tensor ℂ) (hS : ∀ i j, S i j = S j i) :
      angularE n (symTensor (angularRotation n S)) =
        angularRotation n (angularE n S) := project_sym_rotation n hn S hS
  rw [angularB_eq_neg_rotation, ← sub_eq_add_neg,
    map_smul (angularE n), map_smul (angularE n), map_add, map_sub, hJ p hp, hJ q hq]
  exact projected_null_cone_symbol n hn (angularE n p) (angularE n q) ht k

/-- The time-integrated curvature smear of the transposed free equation
vanishes at every Fourier momentum. Valid for symmetric spacetime
Schwartz tests, including smooth compactly supported tests. -/
theorem timeSmearing_freeTranspose_zero (P Q : SpacetimeTensor)
    (hP : SymmetricTests P) (hQ : SymmetricTests Q) (ξ : Space) :
    timeSmearedCurvature (freeTransposeE P Q) (freeTransposeB P Q) ξ = 0 := by
  rw [timeSmearing_eq_curvatureConeProfile]
  change powerSymbol (3/2) ξ •
    (angularE (unitDirection ξ) (coneTestTensor (freeTransposeE P Q) ξ) +
      angularB (unitDirection ξ) (coneTestTensor (freeTransposeB P Q) ξ)) = 0
  by_cases hz : ξ = 0
  · subst ξ
    simp [powerSymbol, kNorm, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
  · rw [transposeE_symbol P Q hz, transposeB_symbol P Q hz]
    have hp (i j : Axis) : coneTestTensor P ξ i j = coneTestTensor P ξ j i :=
      congrArg (coneTestLinear ξ) (hP i j)
    have hq (i j : Axis) : coneTestTensor Q ξ i j = coneTestTensor Q ξ j i :=
      congrArg (coneTestLinear ξ) (hQ i j)
    unfold conePhase
    rw [nullMode (unitDirection ξ) (unitDirection_unit ξ hz)
      (coneTestTensor P ξ) (coneTestTensor Q ξ) hp hq (kNorm ξ), smul_zero]

#print axioms sym_curl_symbol
#print axioms timeSmearing_freeTranspose_zero


private theorem directional_support (v : SpacetimeFrequency) (f : SpacetimeSchwartz) :
    tsupport (spacetimeDirectional v f : SpacetimeFrequency → ℂ) ⊆
      tsupport (f : SpacetimeFrequency → ℂ) := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  by_contra h
  apply hw
  change fderiv ℝ (f : SpacetimeFrequency → ℂ) w v = 0
  rw [fderiv_of_notMem_tsupport ℝ h, ContinuousLinearMap.zero_apply]

/-- If every component test is supported in a common closed set, the
equation transpose is supported there too. In particular it preserves
compact support strictly inside an open diamond. -/
theorem freeTranspose_support {K : Set SpacetimeFrequency} (hK : IsClosed K)
    (P Q : SpacetimeTensor)
    (hP : ∀ i j, tsupport (P i j : SpacetimeFrequency → ℂ) ⊆ K)
    (hQ : ∀ i j, tsupport (Q i j : SpacetimeFrequency → ℂ) ⊆ K)
    (i j : Axis) :
    tsupport (freeTransposeE P Q i j : SpacetimeFrequency → ℂ) ⊆ K ∧
      tsupport (freeTransposeB P Q i j : SpacetimeFrequency → ℂ) ⊆ K := by
  have hz (w : SpacetimeFrequency) (hw : w ∉ K) (v : SpacetimeFrequency)
      (f : SpacetimeSchwartz) (hf : tsupport (f : SpacetimeFrequency → ℂ) ⊆ K) :
      spacetimeDirectional v f w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hw (hf (directional_support v f h)))
  have hraw (T : SpacetimeTensor) (hT : ∀ i j, tsupport (T i j : SpacetimeFrequency → ℂ) ⊆ K)
      (w : SpacetimeFrequency) (hw : w ∉ K) (a b : Axis) :
      rawTestCurl T a b w = 0 := by
    cases a <;> simp [rawTestCurl, testSpace, SchwartzMap.sub_apply, hz w hw _ _ (hT _ _)]
  constructor <;> apply closure_minimal _ hK
  · intro w hw
    by_contra hn
    apply hw
    simp [freeTransposeE, symTestCurl, testTime, hz w hn _ _ (hP _ _), hraw Q hQ w hn]
  · intro w hw
    by_contra hn
    apply hw
    simp [freeTransposeB, symTestCurl, testTime, hz w hn _ _ (hQ _ _), hraw P hP w hn]

#print axioms freeTranspose_support


/-- The smeared vector in the concrete nine-component Fourier Hilbert
sum. The TT membership is given by `timeSmearing_fiberTT`. -/
def timeSmearingL2 (P Q : SpacetimeTensor) (hP : SymmetricTests P)
    (hQ : SymmetricTests Q) : FourierTensorL2 :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
    (timeSmearing_memLp P Q hP hQ i j).toLp (fun ξ => timeSmearedCurvature P Q ξ i j)))

theorem timeSmearingL2_freeTranspose_zero (P Q : SpacetimeTensor)
    (hP : SymmetricTests P) (hQ : SymmetricTests Q) :
    timeSmearingL2 (freeTransposeE P Q) (freeTransposeB P Q)
      (freeTransposeE_symmetric P Q hP) (freeTransposeB_symmetric P Q hQ) = 0 := by
  unfold timeSmearingL2
  simp only [timeSmearing_freeTranspose_zero P Q hP hQ, Pi.zero_apply]
  rfl

#print axioms timeSmearingL2_freeTranspose_zero


/-- Actual scalar compact-test integration by parts in the spacetime
chart used by the cone construction. The field need not have compact
support or be globally integrable. -/
theorem compactTest_directional_transpose (v : SpacetimeFrequency)
    (f : SpacetimeSchwartz) (hf : HasCompactSupport (f : SpacetimeFrequency → ℂ))
    (g : SpacetimeFrequency → ℂ) (hg : ContDiff ℝ 1 g) :
    (∫ z, f z * fderiv ℝ g z v) = -∫ z, spacetimeDirectional v f z * g z := by
  have hfg : Integrable (fun z => f z * g z) :=
    (f.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf.mul_right
  have hfd : Continuous (fun z => fderiv ℝ (f : SpacetimeFrequency → ℂ) z v) :=
    ((SchwartzMap.fderivCLM ℂ f).continuous.clm_apply continuous_const)
  have hgd : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  have h1 : Integrable (fun z => fderiv ℝ (f : SpacetimeFrequency → ℂ) z v * g z) :=
    (hfd.mul hg.continuous).integrable_of_hasCompactSupport (hf.fderiv_apply ℝ v).mul_right
  have h2 : Integrable (fun z => f z * fderiv ℝ g z v) :=
    (f.continuous.mul hgd).integrable_of_hasCompactSupport hf.mul_right
  letI : (volume : Measure SpacetimeFrequency).IsAddHaarMeasure := by
    rw [← spacetimeCoords_preserving.map_eq]
    exact spacetimeCoords.isAddHaarMeasure_map _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 hfg f.differentiable
    (hg.differentiable (by decide))

#print axioms compactTest_directional_transpose

end Graviton.SchwartzFourier
