import CurvatureSmearing
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Time integration of the positive-frequency electric/magnetic smearing.
The Fourier transform uses Mathlib's negative exponential and Lebesgue
measure with no normalization factor. -/

noncomputable section

open scoped SchwartzMap FourierTransform RealInnerProductSpace Topology ContDiff
open MeasureTheory Filter Complex Graviton Module

namespace Graviton.SchwartzFourier

abbrev EuclideanSpacetime := WithLp 2 SpacetimeFrequency

/-- The same spacetime coordinates with the Hilbert rather than max norm. -/
def spacetimeCoords : EuclideanSpacetime ≃L[ℝ] SpacetimeFrequency :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space

theorem spacetimeCoords_preserving :
    MeasurePreserving spacetimeCoords (volume : Measure EuclideanSpacetime)
      (volume : Measure SpacetimeFrequency) := by
  let A := stdOrthonormalBasis ℝ ℝ
  let B := stdOrthonormalBasis ℝ Space
  let P := A.prod B
  refine ⟨spacetimeCoords.continuous.measurable, ?_⟩
  rw [← P.addHaar_eq_volume, Basis.map_addHaar]
  have hb : P.toBasis.map spacetimeCoords.toLinearEquiv = A.toBasis.prod B.toBasis := by
    apply Basis.eq_of_apply_eq
    intro i
    simp only [Basis.map_apply, OrthonormalBasis.coe_toBasis, P, OrthonormalBasis.prod_apply,
      Basis.prod_apply]
    cases i <;> rfl
  rw [hb, Basis.prod_addHaar, A.addHaar_eq_volume, B.addHaar_eq_volume]
  rfl

/-- Genuine four-dimensional Fourier transform, returned in the coordinates
used by `onCone`. Pullback in both directions preserves Schwartz class. -/
def spacetimeFourier (f : SpacetimeSchwartz) : SpacetimeSchwartz :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeCoords.symm
    (SchwartzMap.fourierTransformCLM ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeCoords f))

private def spatialPhase (ξ x : Space) : ℂ :=
  exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * I)

private def temporalPhase (s t : ℝ) : ℂ :=
  exp (((-2 * Real.pi * t * s : ℝ) : ℂ) * I)

/-- Spatial Fourier integral of a fixed time slice. -/
def spatialSliceFourier (f : SpacetimeSchwartz) (t : ℝ) (ξ : Space) : ℂ :=
  Real.fourierIntegral (fun x => f (t, x)) ξ

theorem spacetimeFourier_product (f : SpacetimeSchwartz) (s : ℝ) (ξ : Space) :
    spacetimeFourier f (s, ξ) =
      ∫ z : SpacetimeFrequency, (temporalPhase s z.1 * spatialPhase ξ z.2) * f z := by
  unfold spacetimeFourier
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, Real.fourierIntegral_eq']
  let q : SpacetimeFrequency → ℂ :=
    fun z => (temporalPhase s z.1 * spatialPhase ξ z.2) * f z
  rw [← spacetimeCoords_preserving.integral_comp
    spacetimeCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding q]
  apply integral_congr_ae
  filter_upwards with z
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    q, temporalPhase, spatialPhase, smul_eq_mul, ← Complex.exp_add,
    WithLp.prod_inner_apply]
  change exp (((-2 * Real.pi * (inner ℝ (spacetimeCoords z).1 s +
    inner ℝ (spacetimeCoords z).2 ξ) : ℝ) : ℂ) * I) * f (spacetimeCoords z) = _
  congr 2
  rw [RCLike.inner_apply', RCLike.conj_to_real]
  push_cast
  ring

private theorem norm_spatialPhase (ξ x : Space) : ‖spatialPhase ξ x‖ = 1 := by
  simp [spatialPhase, norm_exp]

private theorem norm_temporalPhase (s t : ℝ) : ‖temporalPhase s t‖ = 1 := by
  simp [temporalPhase, norm_exp]

private theorem spacetime_kernel_integrable (f : SpacetimeSchwartz) (s : ℝ) (ξ : Space) :
    Integrable (fun z : SpacetimeFrequency => (temporalPhase s z.1 * spatialPhase ξ z.2) * f z)
      ((volume : Measure ℝ).prod (volume : Measure Space)) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure Space)
  have hf : Integrable (fun z : SpacetimeFrequency => f z) μ := f.integrable
  refine hf.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hp : Continuous (fun z : SpacetimeFrequency =>
        (temporalPhase s z.1 * spatialPhase ξ z.2) * f z) := by
      unfold temporalPhase spatialPhase
      fun_prop
    exact hp.aestronglyMeasurable
  · simp only [norm_mul, norm_temporalPhase, norm_spatialPhase, one_mul, le_rfl]

/-- Fubini factors the four-dimensional Fourier transform into a spatial
transform followed by a temporal transform. -/
theorem spacetimeFourier_iterated (f : SpacetimeSchwartz) (s : ℝ) (ξ : Space) :
    spacetimeFourier f (s, ξ) = ∫ t : ℝ, temporalPhase s t * spatialSliceFourier f t ξ := by
  rw [spacetimeFourier_product, Measure.volume_eq_prod, integral_prod _ (spacetime_kernel_integrable f s ξ)]
  apply integral_congr_ae
  filter_upwards with t
  unfold spatialSliceFourier spatialPhase
  rw [Real.fourierIntegral_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, mul_assoc]

private theorem temporalPhase_massless (ξ : Space) (t : ℝ) :
    temporalPhase (-‖ξ‖) t = exp (((t * kNorm ξ : ℝ) : ℂ) * I) := by
  unfold temporalPhase
  rw [show (-2 * Real.pi * t * (-‖ξ‖) : ℝ) = t * kNorm ξ by unfold kNorm; ring]

/-- The positive-time phase gives the *negative* temporal Fourier argument. -/
theorem onCone_spacetimeFourier (f : SpacetimeSchwartz) (ξ : Space) :
    onCone (spacetimeFourier f) ξ =
      ∫ t : ℝ, exp (((t * kNorm ξ : ℝ) : ℂ) * I) * spatialSliceFourier f t ξ := by
  change spacetimeFourier f (-‖ξ‖, ξ) = _
  rw [spacetimeFourier_iterated]
  apply integral_congr_ae
  filter_upwards with t
  rw [temporalPhase_massless]

/-- Spatial Fourier components of a spacetime tensor at time t. -/
def spatialSliceTensor (F : SpacetimeTensor) (t : ℝ) (ξ : Space) : Tensor ℂ :=
  fun a b => spatialSliceFourier (F a b) t ξ

/-- Equal-time one-particle curvature formula in the spatial Fourier chart.
The normalized magnetic curl includes the Fourier factor i; the extra i
in the magnetic smearing is already in angularB. -/
def equalTimeCurvatureMode (E B : SpacetimeTensor) (t : ℝ) (ξ : Space) : Tensor ℂ :=
  let n := unitDirection ξ
  powerSymbol (3 / 2) ξ •
    (angularE n (spatialSliceTensor E t ξ) + angularB n (spatialSliceTensor B t ξ))

/-- Smear the spatial-frequency modes with the paper's positive-energy phase. -/
def timeSmearedCurvature (E B : SpacetimeTensor) (ξ : Space) : Tensor ℂ :=
  ∫ t : ℝ, exp (((t * kNorm ξ : ℝ) : ℂ) * I) • equalTimeCurvatureMode E B t ξ

private def phasedTensor (F : SpacetimeTensor) (ξ : Space) (t : ℝ) : Tensor ℂ :=
  exp (((t * kNorm ξ : ℝ) : ℂ) * I) • spatialSliceTensor F t ξ

private theorem phasedTensor_integrable (F : SpacetimeTensor) (ξ : Space) :
    Integrable (phasedTensor F ξ) := by
  apply Integrable.of_eval
  intro a
  apply Integrable.of_eval
  intro b
  have h := (spacetime_kernel_integrable (F a b) (-‖ξ‖) ξ).integral_prod_left
  refine h.congr (Eventually.of_forall fun t => ?_)
  change (∫ x : Space, (temporalPhase (-‖ξ‖) t * spatialPhase ξ x) * F a b (t, x)) =
    exp (((t * kNorm ξ : ℝ) : ℂ) * I) * spatialSliceFourier (F a b) t ξ
  unfold spatialSliceFourier spatialPhase
  rw [Real.fourierIntegral_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [temporalPhase_massless]
  simp only [smul_eq_mul, mul_assoc]

private theorem integral_phasedTensor (F : SpacetimeTensor) (ξ : Space) :
    (∫ t : ℝ, phasedTensor F ξ t) = fun a b => onCone (spacetimeFourier (F a b)) ξ := by
  have h := phasedTensor_integrable F ξ
  funext a b
  rw [eval_integral (fun a => h.eval a) a, eval_integral (fun b => (h.eval a).eval b) b,
    onCone_spacetimeFourier]
  rfl

/-- Time smearing of the actual electric and magnetic Fourier modes equals
the explicit cone profile of the four-dimensional Fourier transforms.
The equality is pointwise, including at zero frequency. -/
theorem timeSmearing_eq_curvatureConeProfile (E B : SpacetimeTensor) (ξ : Space) :
    timeSmearedCurvature E B ξ =
      curvatureConeProfile (fun a b => spacetimeFourier (E a b))
        (fun a b => spacetimeFourier (B a b)) ξ := by
  let n := unitDirection ξ
  let LE : Tensor ℂ →L[ℂ] Tensor ℂ := (angularE n).toContinuousLinearMap
  let LB : Tensor ℂ →L[ℂ] Tensor ℂ := (angularB n).toContinuousLinearMap
  have he := phasedTensor_integrable E ξ
  have hb := phasedTensor_integrable B ξ
  have hrewrite (t : ℝ) :
      exp (((t * kNorm ξ : ℝ) : ℂ) * I) • equalTimeCurvatureMode E B t ξ =
        powerSymbol (3 / 2) ξ • (LE (phasedTensor E ξ t) + LB (phasedTensor B ξ t)) := by
    let c := exp (((t * kNorm ξ : ℝ) : ℂ) * I)
    change c • (powerSymbol (3 / 2) ξ •
      (LE (spatialSliceTensor E t ξ) + LB (spatialSliceTensor B t ξ))) =
      powerSymbol (3 / 2) ξ • (LE (c • spatialSliceTensor E t ξ) + LB (c • spatialSliceTensor B t ξ))
    rw [smul_comm c (powerSymbol (3 / 2) ξ), map_smul, map_smul, smul_add]
  unfold timeSmearedCurvature
  simp_rw [hrewrite]
  rw [integral_smul, integral_add (LE.integrable_comp he) (LB.integrable_comp hb),
    LE.integral_comp_comm he, LB.integral_comp_comm hb, integral_phasedTensor, integral_phasedTensor]
  rfl

/-- Compactly supported smooth spacetime component tests are admitted
without supplying any extra Schwartz estimates. -/
def compactSpacetimeTest (f : SpacetimeFrequency → ℂ) (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : SpacetimeSchwartz :=
  hc.toSchwartzMap hs

/-- The directly time-integrated smearing has the graph approximation
proved for the cone profile whenever its input lies in TT L². -/
theorem timeSmearing_graph_approx (R : ℝ) (hR : R ≠ 0) (E B : SpacetimeTensor)
    (hInput : ∀ i j, MemLp (fun ξ => timeSmearedCurvature E B ξ i j) 2 volume)
    (hSym : ∀ ξ i j, timeSmearedCurvature E B ξ i j = timeSmearedCurvature E B ξ j i)
    (hTT : ∀ ξ i j,
      project (unitDirection ξ) (timeSmearedCurvature E B ξ) i j = timeSmearedCurvature E B ξ i j) :
    ∃ (T : ℕ → CoreTensor)
        (hY : ∀ i j, MemLp (fun ξ => kFourierExpr R (timeSmearedCurvature E B) ξ i j) 2 volume),
      (∀ n, TT (pack (T n)).val) ∧
      Tendsto (fun n => (coreFourierL2 (T n), coreFourierL2 (kCore R hR (T n)))) atTop
        (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
          (hInput i j).toLp (fun ξ => timeSmearedCurvature E B ξ i j))),
          WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hY i j).toLp (fun ξ =>
            kFourierExpr R (timeSmearedCurvature E B) ξ i j))))) := by
  let F := curvatureConeProfile (fun a b => spacetimeFourier (E a b))
    (fun a b => spacetimeFourier (B a b))
  have hf : timeSmearedCurvature E B = F := funext (timeSmearing_eq_curvatureConeProfile E B)
  revert hTT hSym hInput
  rw [hf]
  intro hInput hSym hTT
  exact curvatureCone_graph_approx R hR
    (fun a b => spacetimeFourier (E a b)) (fun a b => spacetimeFourier (B a b)) hInput hSym hTT

#print axioms spacetimeCoords_preserving
#print axioms onCone_spacetimeFourier
#print axioms timeSmearing_eq_curvatureConeProfile
#print axioms timeSmearing_graph_approx

end Graviton.SchwartzFourier
