import CurvatureTestTranspose
noncomputable section
open scoped SchwartzMap ContDiff
open MeasureTheory Set Complex Graviton.Axis
namespace Graviton.SchwartzFourier
private def symmetricProbe (f : SpacetimeSchwartz) (i j : Axis) : SpacetimeTensor :=
  fun a b => (if a = i ∧ b = j then (1/2 : ℂ) else 0) • f +
    (if a = j ∧ b = i then (1/2 : ℂ) else 0) • f

private theorem probe_sym (f : SpacetimeSchwartz) (i j : Axis) :
    SymmetricTests (symmetricProbe f i j) := by
  intro a b
  cases i <;> cases j <;> cases a <;> cases b <;> simp [symmetricProbe]

private theorem probe_support (f : SpacetimeSchwartz) (i j a b : Axis) :
    tsupport (symmetricProbe f i j a b : SpacetimeFrequency → ℂ) ⊆
      tsupport (f : SpacetimeFrequency → ℂ) := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  by_contra hn
  apply hw
  have hz := image_eq_zero_of_notMem_tsupport (f := (f : SpacetimeFrequency → ℂ)) hn
  unfold symmetricProbe
  split <;> split <;> simp [SchwartzMap.add_apply, SchwartzMap.smul_apply, hz]

private theorem probe_contract (f : SpacetimeSchwartz) (i j : Axis) (w : SpacetimeFrequency)
    (S : Tensor ℂ) (hS : ∀ a b, S a b = S b a) :
    cContract (evalTests (symmetricProbe f i j) w) S = f w * S i j := by
  cases i <;> cases j <;>
    simp [cContract, evalTests, symmetricProbe, sum3, SchwartzMap.smul_apply,
      SchwartzMap.add_apply, smul_eq_mul, hS y x, hS z x, hS z y] <;>
    first | exact Or.inl trivial | ring_nf
  all_goals exact Or.inl True.intro

/-- Componentwise reality of the localized test pair. -/
def LocalTestPair.IsReal {U : Set SpacetimeFrequency} (φ : LocalTestPair U) : Prop :=
  (∀ i j w, (φ.e i j w).im = 0) ∧ ∀ i j w, (φ.b i j w).im = 0

private theorem directional_im_zero (d : SpacetimeFrequency) (f : SpacetimeSchwartz)
    (hf : ∀ w, (f w).im = 0) (w : SpacetimeFrequency) :
    (spacetimeDirectional d f w).im = 0 := by
  have hh := Complex.imCLM.hasFDerivAt.comp w (f.differentiable w).hasFDerivAt
  have hz : (Complex.imCLM : ℂ → ℝ) ∘ (f : SpacetimeFrequency → ℂ) = 0 := funext hf
  rw [hz] at hh
  have hd := congrArg (fun A : SpacetimeFrequency →L[ℝ] ℝ => A d) hh.fderiv.symm
  simpa [spacetimeDirectional, SchwartzMap.pderivCLM_apply] using hd

theorem LocalTestPair.IsReal.transpose {U : Set SpacetimeFrequency} {φ : LocalTestPair U}
    (h : φ.IsReal) : φ.transpose.IsReal := by
  have ht (P : SpacetimeTensor) (hP : ∀ i j w, (P i j w).im = 0)
      (i j : Axis) (w : SpacetimeFrequency) : (testTime (P i j) w).im = 0 :=
    directional_im_zero _ _ (hP i j) w
  have hs (P : SpacetimeTensor) (hP : ∀ i j w, (P i j w).im = 0)
      (a i j : Axis) (w : SpacetimeFrequency) : (testSpace a (P i j) w).im = 0 :=
    directional_im_zero _ _ (hP i j) w
  have hr (P : SpacetimeTensor) (hP : ∀ i j w, (P i j w).im = 0)
      (i j : Axis) (w : SpacetimeFrequency) : (rawTestCurl P i j w).im = 0 := by
    cases i <;> simp [rawTestCurl, SchwartzMap.sub_apply, Complex.sub_im, hs P hP]
  have hc (P : SpacetimeTensor) (hP : ∀ i j w, (P i j w).im = 0)
      (i j : Axis) (w : SpacetimeFrequency) : (symTestCurl P i j w).im = 0 := by
    simp [symTestCurl, SchwartzMap.smul_apply, SchwartzMap.add_apply, smul_eq_mul,
      Complex.mul_im, Complex.add_im, hr P hP]
  constructor
  · intro i j w
    change (freeTransposeE φ.e φ.b i j w).im = 0
    simp [freeTransposeE, SchwartzMap.add_apply, SchwartzMap.neg_apply, Complex.add_im,
      Complex.neg_im, ht _ h.1, hc _ h.2]
  · intro i j w
    change (freeTransposeB φ.e φ.b i j w).im = 0
    simp [freeTransposeB, SchwartzMap.sub_apply, SchwartzMap.neg_apply, Complex.sub_im,
      Complex.neg_im, ht _ h.2, hc _ h.1]

private theorem probe_real (f : SpacetimeSchwartz)
    (hf : ∀ w, (f w).im = 0) (i j a b : Axis) (w : SpacetimeFrequency) :
    (symmetricProbe f i j a b w).im = 0 := by
  unfold symmetricProbe
  split <;> split <;>
    simp [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, hf]

/-- Vanishing against localized symmetric component tests forces each
real residual component to vanish pointwise. -/
theorem chartResidual_re_zero_of_weak {U : Set SpacetimeFrequency} (hU : IsOpen U)
    (R_E R_B : ChartField)
    (hE : ∀ i j, Continuous (fun w => R_E w i j)) (hB : ∀ i j, Continuous (fun w => R_B w i j))
    (hEs : ∀ w i j, R_E w i j = R_E w j i) (hBs : ∀ w i j, R_B w i j = R_B w j i)
    (hweak : ∀ φ : LocalTestPair U, φ.IsReal → (chartSmear φ.e φ.b R_E R_B).re = 0)
    {w : SpacetimeFrequency} (hw : w ∈ U) :
    (∀ i j, (R_E w i j).re = 0) ∧ ∀ i j, (R_B w i j).re = 0 := by
  have hs (G : ChartField) (hG : ∀ i j, Continuous (fun z => G z i j))
      (hGs : ∀ z i j, G z i j = G z j i)
      (h : ∀ f : SpacetimeSchwartz, HasCompactSupport (f : SpacetimeFrequency → ℂ) →
        tsupport (f : SpacetimeFrequency → ℂ) ⊆ U → (∀ w, (f w).im = 0) → ∀ i j,
        (∫ z, cContract (evalTests (symmetricProbe f i j) z) (G z)).re = 0)
      (i j : Axis) : (G w i j).re = 0 := by
    have hc : Continuous (fun z => (G z i j).re) := Complex.continuous_re.comp (hG i j)
    have hu := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (hc.continuousOn.locallyIntegrableOn hU.measurableSet) (fun g hgd hgk hgu => by
        let f := compactSpacetimeTest (fun z => (g z : ℂ))
          (Complex.ofRealCLM.contDiff.comp hgd)
          (hgk.comp_left (g := Complex.ofReal) rfl)
        have hf : HasCompactSupport (f : SpacetimeFrequency → ℂ) :=
          hgk.comp_left (g := Complex.ofReal) rfl
        have hsub : tsupport (f : SpacetimeFrequency → ℂ) ⊆ U := by
          apply (closure_minimal (s := Function.support (f : SpacetimeFrequency → ℂ))
            (t := tsupport g) ?_ isClosed_closure).trans hgu
          intro z hz
          by_contra hn
          exact hz (by change (g z : ℂ) = 0; rw [image_eq_zero_of_notMem_tsupport hn]; simp)
        have htest := h f hf hsub (fun w => Complex.ofReal_im (g w)) i j
        have hh (z : SpacetimeFrequency) := probe_contract f i j z (G z) (hGs z)
        simp_rw [hh] at htest
        have hi : Integrable (fun z => f z * G z i j) :=
          (f.continuous.mul (hG i j)).integrable_of_hasCompactSupport hf.mul_right
        change Complex.reCLM (∫ z, f z * G z i j) = 0 at htest
        rw [← Complex.reCLM.integral_comp_comm hi] at htest
        simpa [f, compactSpacetimeTest, Complex.mul_re, smul_eq_mul] using htest)
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hu)
      hU hc.continuousOn continuousOn_const hw
  constructor
  · apply hs R_E hE hEs
    intro f hf hfu hreal i j
    let φ : LocalTestPair U := ⟨symmetricProbe f i j, 0, probe_sym f i j, fun _ _ => rfl,
      fun a b => hf.of_isClosed_subset isClosed_closure (probe_support f i j a b),
      fun _ _ => by simp [HasCompactSupport, tsupport, Function.support_zero], fun a b => (probe_support f i j a b).trans hfu,
      fun _ _ => by simp [tsupport, Function.support_zero]⟩
    simpa [chartSmear, φ, cContract, evalTests, sum3] using hweak φ ⟨probe_real f hreal i j, fun _ _ _ => rfl⟩
  · apply hs R_B hB hBs
    intro f hf hfu hreal i j
    let φ : LocalTestPair U := ⟨0, symmetricProbe f i j, fun _ _ => rfl, probe_sym f i j,
      fun _ _ => by simp [HasCompactSupport, tsupport, Function.support_zero],
      fun a b => hf.of_isClosed_subset isClosed_closure (probe_support f i j a b),
      fun _ _ => by simp [tsupport, Function.support_zero], fun a b => (probe_support f i j a b).trans hfu⟩
    simpa [chartSmear, φ, cContract, evalTests, sum3] using hweak φ ⟨fun _ _ _ => rfl, probe_real f hreal i j⟩

#print axioms chartResidual_re_zero_of_weak

end Graviton.SchwartzFourier
