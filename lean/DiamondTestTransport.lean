import PhysicalLocalPairing

/-! Scalar transport and conformal-weight contribution to the diamond
test transpose. This does not construct the Lorentz mixing matrix. -/

noncomputable section
open scoped SchwartzMap ContDiff
open Set MeasureTheory Complex Graviton.Axis
open Graviton.CurvaturePairing Graviton.ConformalVariation Graviton.LocalEnergy Graviton.ConformalCoreSlice

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

private def timeCoord : SpacetimeFrequency →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Space
private def spaceCoord (a : Axis) : SpacetimeFrequency →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (index a)).comp (ContinuousLinearMap.snd ℝ ℝ Space)

/-- None is the temporal component, some a the Cartesian spatial component. -/
def diamondDirection : Option Axis → SpacetimeFrequency
  | none => (1,0)
  | some a => (0,basis a)

def diamondCoefficient (R : ℝ) : Option Axis → SpacetimeFrequency → ℝ
  | none => fun w => (R^2 - (timeCoord w)^2 -
      sum3 (fun a => (spaceCoord a w)^2)) / (2*R)
  | some a => fun w => -(timeCoord w * spaceCoord a w) / R

def diamondSigma (R : ℝ) (w : SpacetimeFrequency) : ℝ := -timeCoord w / R

theorem diamondCoefficient_smooth (R : ℝ) (a : Option Axis) :
    ContDiff ℝ ∞ (diamondCoefficient R a) := by
  cases a with
  | none =>
    exact ((contDiff_const.sub (timeCoord.contDiff.pow 2)).sub
      ((((spaceCoord x).contDiff.pow 2).add ((spaceCoord y).contDiff.pow 2)).add
        ((spaceCoord z).contDiff.pow 2))).div_const _
  | some a => exact ((timeCoord.contDiff.mul (spaceCoord a).contDiff).neg).div_const _

theorem diamondSigma_smooth (R : ℝ) : ContDiff ℝ ∞ (diamondSigma R) :=
  timeCoord.contDiff.neg.div_const _

private theorem coord_on_time (a : Axis) : spaceCoord a (1,0) = 0 := by
  simp [spaceCoord]

private theorem coord_on_self (a : Axis) : spaceCoord a (0,basis a) = 1 := by
  cases a <;> simp [spaceCoord, basis, index, EuclideanSpace.single_apply]

/-- The quadratic transport uses exactly the earlier geometric
slice lapse, not a rescaled flow. -/
theorem diamondCoefficients_on_slice (R : ℝ) (p : Space) :
    diamondCoefficient R none (0,p) = sliceLapse R (axisPosition p) ∧
      (∀ a, diamondCoefficient R (some a) (0,p) = 0) ∧
      diamondSigma R (0,p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [diamondCoefficient, timeCoord, sliceLapse, sqLength, sum3,
      spaceCoord, axisPosition]
  · intro a
    simp [diamondCoefficient, timeCoord]
  · simp [diamondSigma, timeCoord]

private theorem alongCLM (L : SpacetimeFrequency →L[ℝ] ℝ) (w d : SpacetimeFrequency) :
    HasDerivAt (fun s : ℝ => L (w + s • d)) (L d) 0 := by
  simp only [map_add, map_smul, smul_eq_mul]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (L d)).const_add (L w))

theorem diamond_coefficient_diagonal (R : ℝ) (hR : R ≠ 0)
    (a : Option Axis) (w : SpacetimeFrequency) :
    fderiv ℝ (diamondCoefficient R a) w (diamondDirection a) = diamondSigma R w := by
  let d := diamondDirection a
  have hline : HasDerivAt (fun s : ℝ => w + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have hf := ((diamondCoefficient_smooth R a).differentiable (by simp) w).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ => diamondCoefficient R a (w + s • d))
      (fderiv ℝ (diamondCoefficient R a) w d) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hh : HasDerivAt (fun s : ℝ => diamondCoefficient R a (w + s • d))
      (diamondSigma R w) 0 := by
    cases a with
    | none =>
      have ht := (alongCLM timeCoord w (diamondDirection none)).pow 2
      have hx := (alongCLM (spaceCoord x) w (diamondDirection none)).pow 2
      have hy := (alongCLM (spaceCoord y) w (diamondDirection none)).pow 2
      have hz := (alongCLM (spaceCoord z) w (diamondDirection none)).pow 2
      have h := (((hasDerivAt_const (0 : ℝ) (R^2)).sub ht).sub ((hx.add hy).add hz)).div_const (2*R)
      convert h using 1
      simp [diamondSigma, coord_on_time, timeCoord, diamondDirection]
      field_simp
    | some a =>
      have h := (((alongCLM timeCoord w (diamondDirection (some a))).mul
        (alongCLM (spaceCoord a) w (diamondDirection (some a)))).neg).div_const R
      convert h using 1
      simp [diamondSigma, coord_on_self, timeCoord, diamondDirection]
  exact hd.unique hh

theorem diamond_divergence (R : ℝ) (hR : R ≠ 0) (w : SpacetimeFrequency) :
    fderiv ℝ (diamondCoefficient R none) w (diamondDirection none) +
      sum3 (fun a => fderiv ℝ (diamondCoefficient R (some a)) w (diamondDirection (some a))) =
      4 * diamondSigma R w := by
  simp only [diamond_coefficient_diagonal R hR, sum3]
  ring

private def weightedTest (c : SpacetimeFrequency → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : SpacetimeSchwartz) (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) :
    SpacetimeSchwartz :=
  compactSpacetimeTest (fun w => (c w : ℂ) * φ w)
    ((Complex.ofRealCLM.contDiff.comp hc).mul φ.smooth') hφ.mul_left

private theorem weightedTest_compact (c : SpacetimeFrequency → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : SpacetimeSchwartz) (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) :
    HasCompactSupport (weightedTest c hc φ hφ : SpacetimeFrequency → ℂ) := hφ.mul_left

theorem weighted_directional_transpose (c : SpacetimeFrequency → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : SpacetimeSchwartz) (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ))
    (a : Option Axis) (g : SpacetimeFrequency → ℂ) (hg : ContDiff ℝ 1 g) :
    (∫ w, ((c w : ℂ) * φ w) * fderiv ℝ g w (diamondDirection a)) =
      -∫ w, spacetimeDirectional (diamondDirection a) (weightedTest c hc φ hφ) w * g w :=
  compactTest_directional_transpose _ _ (weightedTest_compact c hc φ hφ) g hg

#print axioms diamond_divergence
#print axioms weighted_directional_transpose


private theorem weightedTest_diff (c : SpacetimeFrequency → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : SpacetimeSchwartz) (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ))
    (d w : SpacetimeFrequency) :
    spacetimeDirectional d (weightedTest c hc φ hφ) w =
      (↑(fderiv ℝ c w d) : ℂ) * φ w + (c w : ℂ) * spacetimeDirectional d φ w := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp w ((hc.differentiable (by simp) w).hasFDerivAt)
  have h' := h.mul (φ.differentiable w).hasFDerivAt
  change fderiv ℝ (((Complex.ofRealCLM : ℝ → ℂ) ∘ c) * (φ : SpacetimeFrequency → ℂ)) w d = _
  rw [h'.fderiv]
  change (c w : ℂ) * spacetimeDirectional d φ w + φ w * (↑(fderiv ℝ c w d) : ℂ) = _
  ring

def diamondTransportScalar (R : ℝ) (g : SpacetimeFrequency → ℂ) (w : SpacetimeFrequency) : ℂ :=
  (diamondCoefficient R none w : ℂ) * fderiv ℝ g w (diamondDirection none) +
    sum3 (fun a => (diamondCoefficient R (some a) w : ℂ) * fderiv ℝ g w (diamondDirection (some a)))

/-- The compact scalar test action in divergence form. The scalar
field weight is +3σ (the spin/mixing part is separate). -/
def diamondScalarTranspose (R : ℝ) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) : SpacetimeSchwartz :=
  let D := fun a => spacetimeDirectional (diamondDirection a)
    (weightedTest (diamondCoefficient R a) (diamondCoefficient_smooth R a) φ hφ)
  (-D none) - (D (some x) + D (some y) + D (some z)) +
    (3 : ℂ) • weightedTest (diamondSigma R) (diamondSigma_smooth R) φ hφ

/-- The field's +3σ and the negative divergence −4σ combine to −σ
in the test action. In particular the weight is not detectable at t=0. -/
theorem diamondScalarTranspose_apply (R : ℝ) (hR : R ≠ 0) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) (w : SpacetimeFrequency) :
    diamondScalarTranspose R φ hφ w =
      -diamondTransportScalar R φ w - (diamondSigma R w : ℂ) * φ w := by
  have h (a : Option Axis) := weightedTest_diff (diamondCoefficient R a)
    (diamondCoefficient_smooth R a) φ hφ (diamondDirection a) w
  simp only [diamondScalarTranspose, SchwartzMap.add_apply, SchwartzMap.sub_apply,
    SchwartzMap.neg_apply, SchwartzMap.smul_apply]
  rw [h none, h (some x), h (some y), h (some z)]
  simp only [diamond_coefficient_diagonal R hR, diamondTransportScalar, sum3,
    spacetimeDirectional, SchwartzMap.pderivCLM_apply]
  change _ + (3 : ℂ) * ((diamondSigma R w : ℂ) * φ w) = _
  ring

private theorem integral_transport_term (R : ℝ) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) (g : SpacetimeFrequency → ℂ)
    (hg : ContDiff ℝ 1 g) (a : Option Axis) :
    Integrable (fun w => ((diamondCoefficient R a w : ℂ) * φ w) *
      fderiv ℝ g w (diamondDirection a)) := by
  let f := weightedTest (diamondCoefficient R a) (diamondCoefficient_smooth R a) φ hφ
  have hh := weightedTest_compact (diamondCoefficient R a) (diamondCoefficient_smooth R a) φ hφ
  have hG : Continuous (fun w => fderiv ℝ g w (diamondDirection a)) :=
    (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  exact (f.continuous.mul hG).integrable_of_hasCompactSupport hh.mul_right

/-- Scalar compact-test transposition for the actual quadratic diamond
vector field, including the scalar helicity-two weight. -/
theorem diamondScalarTranspose_integral (R : ℝ) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) (g : SpacetimeFrequency → ℂ)
    (hg : ContDiff ℝ 1 g) :
    (∫ w, φ w * (diamondTransportScalar R g w + 3 * (diamondSigma R w : ℂ) * g w)) =
      ∫ w, diamondScalarTranspose R φ hφ w * g w := by
  let A (a : Option Axis) (w : SpacetimeFrequency) :=
    ((diamondCoefficient R a w : ℂ) * φ w) * fderiv ℝ g w (diamondDirection a)
  let D (a : Option Axis) := spacetimeDirectional (diamondDirection a)
      (weightedTest (diamondCoefficient R a) (diamondCoefficient_smooth R a) φ hφ)
  let B (a : Option Axis) (w : SpacetimeFrequency) := D a w * g w
  let C (w : SpacetimeFrequency) := 3 * (((diamondSigma R w : ℂ) * φ w) * g w)
  have hA (a : Option Axis) : Integrable (A a) := integral_transport_term R φ hφ g hg a
  have hB (a : Option Axis) : Integrable (B a) := by
    have hD : HasCompactSupport (D a : SpacetimeFrequency → ℂ) :=
      (weightedTest_compact _ (diamondCoefficient_smooth R a) φ hφ).fderiv_apply ℝ _
    exact ((D a).continuous.mul hg.continuous).integrable_of_hasCompactSupport (μ := volume) hD.mul_right
  have hC : Integrable C := by
    let f := weightedTest (diamondSigma R) (diamondSigma_smooth R) φ hφ
    exact ((f.continuous.mul hg.continuous).integrable_of_hasCompactSupport (μ := volume)
      (weightedTest_compact _ (diamondSigma_smooth R) φ hφ).mul_right).const_mul 3
  have h (a : Option Axis) : (∫ w, A a w) = -(∫ w, B a w) :=
    weighted_directional_transpose _ (diamondCoefficient_smooth R a) φ hφ a g hg
  have hL (w : SpacetimeFrequency) :
      φ w * (diamondTransportScalar R g w + 3 * (diamondSigma R w : ℂ) * g w) =
        A none w + A (some x) w + A (some y) w + A (some z) w + C w := by
    simp only [diamondTransportScalar, sum3, A, C]
    ring
  have hR (w : SpacetimeFrequency) :
      diamondScalarTranspose R φ hφ w * g w =
        -B none w - B (some x) w - B (some y) w - B (some z) w + C w := by
    simp only [diamondScalarTranspose, SchwartzMap.add_apply, SchwartzMap.sub_apply,
      SchwartzMap.neg_apply, SchwartzMap.smul_apply, B, C, D]
    change (-D none w - (D (some x) w + D (some y) w + D (some z) w) +
      3 * ((diamondSigma R w : ℂ) * φ w)) * g w = _
    ring
  simp_rw [hL, hR]
  change (∫ w, (A none + A (some x) + A (some y) + A (some z) + C) w) =
    ∫ w, (-B none - B (some x) - B (some y) - B (some z) + C) w
  rw [integral_add' ((((hA none).add (hA (some x))).add (hA (some y))).add (hA (some z))) hC,
    integral_add' (((hA none).add (hA (some x))).add (hA (some y))) (hA (some z)),
    integral_add' ((hA none).add (hA (some x))) (hA (some y)), integral_add' (hA none) (hA (some x)),
    integral_add' ((((hB none).neg.sub (hB (some x))).sub (hB (some y))).sub (hB (some z))) hC,
    integral_sub' (((hB none).neg.sub (hB (some x))).sub (hB (some y))) (hB (some z)),
    integral_sub' ((hB none).neg.sub (hB (some x))) (hB (some y)),
    integral_sub' (hB none).neg (hB (some x)), integral_neg']
  simp only [h, sub_eq_add_neg]

#print axioms diamondScalarTranspose_apply
#print axioms diamondScalarTranspose_integral


/-- The scalar infinitesimal transpose stays in the same compact
support, so localization inside the open diamond is not lost. -/
theorem diamondScalarTranspose_support (R : ℝ) (hR : R ≠ 0) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) :
    tsupport (diamondScalarTranspose R φ hφ : SpacetimeFrequency → ℂ) ⊆
      tsupport (φ : SpacetimeFrequency → ℂ) := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  by_contra h
  apply hw
  rw [diamondScalarTranspose_apply R hR]
  simp [diamondTransportScalar, sum3, fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h]

theorem diamondScalarTranspose_compact (R : ℝ) (hR : R ≠ 0) (φ : SpacetimeSchwartz)
    (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ)) :
    HasCompactSupport (diamondScalarTranspose R φ hφ : SpacetimeFrequency → ℂ) :=
  hφ.of_isClosed_subset isClosed_closure (diamondScalarTranspose_support R hR φ hφ)

def tensorBoost (a : Vec ℂ) (S : Tensor ℂ) : Tensor ℂ :=
  fun i j => angularRotation a S i j + angularRotation a S j i

/-- Bilinear transpose of the symmetric boost on a single spin-two
tensor: skew for symmetric field and test tensors. -/
theorem tensorBoost_skew (a : Vec ℂ) (P F : Tensor ℂ)
    (hP : ∀ i j, P i j = P j i) (hF : ∀ i j, F i j = F j i) :
    cContract P (tensorBoost a F) = -cContract (tensorBoost a P) F := by
  simp only [cContract, tensorBoost, angularRotation_apply, sum3, eps,
    hP y x, hP z x, hP z y, hF y x, hF z x, hF z y]
  ring

/-- The E/B boost block exchanges the fields with opposite signs.
The two skew signs make the joint block its own bilinear transpose. -/
theorem curvatureBoost_transpose (a : Vec ℂ) (P Q E B : Tensor ℂ)
    (hP : ∀ i j, P i j = P j i) (hQ : ∀ i j, Q i j = Q j i)
    (hE : ∀ i j, E i j = E j i) (hB : ∀ i j, B i j = B j i) :
    cContract P (tensorBoost a B) - cContract Q (tensorBoost a E) =
      cContract (tensorBoost a Q) E - cContract (tensorBoost a P) B := by
  rw [tensorBoost_skew _ _ _ hP hB, tensorBoost_skew _ _ _ hQ hE]
  ring

#print axioms diamondScalarTranspose_support
#print axioms curvatureBoost_transpose

end Graviton.SchwartzFourier
