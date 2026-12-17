import SmearingStrongDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Fixed compact support and bounded parameter derivatives turn
ordinary Taylor control into the L¹ remainder for the physical smear. -/

noncomputable section
open scoped Topology NNReal SchwartzMap ContDiff
open Set Filter MeasureTheory Graviton.Axis

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 650000

def chartTime4 (f : SpacetimeSchwartz) : SpacetimeSchwartz :=
  testTime (testTime (testTime (testTime f)))

def chartTime4CLM : SpacetimeSchwartz →L[ℂ] SpacetimeSchwartz :=
  testTime.comp (testTime.comp (testTime.comp testTime))

theorem chartTime4_apply (f : SpacetimeSchwartz) : chartTime4CLM f = chartTime4 f := rfl

structure CompactTaylorData (a : ℝ) (F : ℝ → SpacetimeSchwartz) (d : SpacetimeSchwartz) where
  K : Set SpacetimeFrequency
  compactK : IsCompact K
  supportF : ∀ s ∈ Icc (-a) a, Function.support (F s : SpacetimeFrequency → ℂ) ⊆ K
  supportD : Function.support (d : SpacetimeFrequency → ℂ) ⊆ K
  first : ℝ → SpacetimeFrequency → ℂ
  second : ℝ → SpacetimeFrequency → ℂ
  derivative : ∀ s ∈ Icc (-a) a, ∀ w ∈ K, HasDerivAt (fun u => F u w) (first s w) s
  secondDerivative : ∀ s ∈ Icc (-a) a, ∀ w ∈ K,
    HasDerivAt (fun u => first u w) (second s w) s
  continuousSecond : ContinuousOn (Function.uncurry second) (Icc (-a) a ×ˢ K)
  derivative_zero : ∀ w ∈ K, first 0 w = d w

/-- Mean-value Taylor bound, using the scalar parameter and a uniform
second derivative bound. It applies on both sides of zero. -/
private theorem taylor_norm_le_sq (F D D₂ : ℝ → ℂ) (a : ℝ) (ha : 0 < a)
    (hD : ∀ t ∈ Icc (-a) a, HasDerivAt F (D t) t)
    (h₂ : ∀ t ∈ Icc (-a) a, HasDerivAt D (D₂ t) t)
    (M : ℝ) (hM : ∀ t ∈ Icc (-a) a, ‖D₂ t‖ ≤ M)
    {s : ℝ} (hs : |s| ≤ a) :
    ‖F s - F 0 - (s : ℂ) * D 0‖ ≤ M * |s|^2 := by
  let J := Icc (-|s|) |s|
  have h0 : (0 : ℝ) ∈ J := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have h0a : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith,ha.le⟩
  have hs' : s ∈ J := ⟨neg_abs_le _, le_abs_self _⟩
  have hsub : J ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) hs
  have hb (t : ℝ) (ht : t ∈ J) : ‖D t - D 0‖ ≤ M * |s| := by
    have q := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h₂ t ht).hasDerivWithinAt) hM h0a (hsub ht)
    have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0a)
    simpa [Real.norm_eq_abs] using q.trans (mul_le_mul_of_nonneg_left
      (show ‖t - 0‖ ≤ |s| by simpa [Real.norm_eq_abs, abs_le] using ht) hm)
  let G (t : ℝ) := F t - (t : ℂ) * D 0
  have hG (t : ℝ) (ht : t ∈ J) : HasDerivAt G (D t - D 0) t := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa [G] using (hD t (hsub ht)).sub (hc.mul_const (D 0))
  have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hG t ht).hasDerivWithinAt) hb h0 hs'
  convert h using 1
  · simp only [G, Complex.ofReal_zero, zero_mul, sub_zero]
    congr 1
    ring
  · rw [sub_zero, Real.norm_eq_abs, pow_two, mul_assoc]

private theorem integral_norm_le_const_of_support (K : Set SpacetimeFrequency)
    (hK : IsCompact K) (f : SpacetimeSchwartz) (h : Function.support
      (f : SpacetimeFrequency → ℂ) ⊆ K) {B : ℝ} (hb : ∀ w ∈ K, ‖f w‖ ≤ B) :
    (∫ w, ‖f w‖) ≤ B * (volume K).toReal := by
  have he : (∫ w, ‖f w‖) = ∫ w in K, ‖f w‖ := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ K
    · simp [hw]
    · have hz : f w = 0 := by by_contra hz; exact hw (h hz)
      simp [hw,hz]
  rw [he]
  have hKf : volume K < ⊤ := hK.measure_lt_top
  calc
    _ ≤ ∫ w in K, B := setIntegral_mono_on (f.continuous.norm.continuousOn.integrableOn_compact hK)
      (integrableOn_const hKf.ne) hK.measurableSet hb
    _ = _ := by simp [mul_comm, Measure.real]

/-- Compactness handles the uniform bound; the coefficient includes the
finite volume of the common compact support. -/
theorem CompactTaylorData.exists_L1_remainder {a : ℝ} (ha : 0 < a)
    {F : ℝ → SpacetimeSchwartz} {d : SpacetimeSchwartz}
    (D : CompactTaylorData a F d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ a →
      (∫ w, ‖(F s - F 0 - (s : ℂ) • d) w‖) ≤ C * |s|^2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod D.compactK).exists_bound_of_continuousOn D.continuousSecond
  let N := max M 0
  refine ⟨N * (volume D.K).toReal, mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg,
    fun s hs => ?_⟩
  let E := F s - F 0 - (s : ℂ) • d
  have hs' : s ∈ Icc (-a) a := abs_le.mp hs
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith,ha.le⟩
  have he : Function.support (E : SpacetimeFrequency → ℂ) ⊆ D.K := by
    intro w hw
    by_contra hn
    have h1 : F s w = 0 := by by_contra h; exact hn (D.supportF s hs' h)
    have h2 : F 0 w = 0 := by by_contra h; exact hn (D.supportF 0 h0 h)
    have h3 : d w = 0 := by by_contra h; exact hn (D.supportD h)
    exact hw (by simp [E, SchwartzMap.sub_apply, SchwartzMap.smul_apply, h1,h2,h3])
  have hb (w : SpacetimeFrequency) (hw : w ∈ D.K) : ‖E w‖ ≤ N * |s|^2 := by
    simp only [E, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul, ← D.derivative_zero w hw]
    exact taylor_norm_le_sq _ _ _ a ha (fun t ht => D.derivative t ht w hw)
      (fun t ht => D.secondDerivative t ht w hw) N
      (fun t ht => (hM (t,w) ⟨ht,hw⟩).trans (le_max_left _ _)) hs
  exact (integral_norm_le_const_of_support D.K D.compactK E he hb).trans_eq (by ring)

#print axioms CompactTaylorData.exists_L1_remainder


private theorem chartTime4_remainder (F : ℝ → SpacetimeSchwartz) (d : SpacetimeSchwartz) (s : ℝ) :
    chartTime4 (F s - F 0 - (s : ℂ) • d) =
      chartTime4 (F s) - chartTime4 (F 0) - (s : ℂ) • chartTime4 d := by
  simp only [← chartTime4_apply, map_sub, map_smul]

theorem coneL1Control_remainder {a : ℝ} (ha : 0 < a)
    {F : ℝ → SpacetimeSchwartz} {d : SpacetimeSchwartz}
    (hF : CompactTaylorData a F d)
    (h4 : CompactTaylorData a (fun s => chartTime4 (F s)) (chartTime4 d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ a →
      coneL1Control (F s - F 0 - (s : ℂ) • d) ≤ C * |s|^2 := by
  obtain ⟨C,hC,h⟩ := hF.exists_L1_remainder ha
  obtain ⟨C₄,hC₄,h'⟩ := h4.exists_L1_remainder ha
  refine ⟨C+C₄, add_nonneg hC hC₄, fun s hs => ?_⟩
  change (∫ w, ‖(F s - F 0 - (s : ℂ) • d) w‖) +
    (∫ w, ‖chartTime4 (F s - F 0 - (s : ℂ) • d) w‖) ≤ _
  rw [chartTime4_remainder, add_mul]
  exact add_le_add (h s hs) (h' s hs)

private noncomputable local instance : Fintype Axis := Fintype.ofEquiv (Fin 3) Graviton.CurvatureIntegral.axisFin.symm

/-- Strong smearing differentiation for an actual localized Schwartz
test path from fixed-compact parameter Taylor data for the components
and their fourth chart-time derivatives. -/
theorem physicalSmearing_hasDerivAt_zero_of_compact_Taylor {U : Set SpacetimeFrequency}
    (T : ℝ → LocalTestPair U) (dT : LocalTestPair U) {a : ℝ} (ha : 0 < a)
    (hE : ∀ i j, CompactTaylorData a (fun s => (T s).e i j) (dT.e i j))
    (hB : ∀ i j, CompactTaylorData a (fun s => (T s).b i j) (dT.b i j))
    (hE4 : ∀ i j, CompactTaylorData a (fun s => chartTime4 ((T s).e i j)) (chartTime4 (dT.e i j)))
    (hB4 : ∀ i j, CompactTaylorData a (fun s => chartTime4 ((T s).b i j)) (chartTime4 (dT.b i j))) :
    HasDerivAt (fun s => physicalSmearing (T s).e (T s).b (T s).symE (T s).symB)
      (physicalSmearing dT.e dT.b dT.symE dT.symB) 0 := by
  choose C hC hE' using fun i j => coneL1Control_remainder ha (hE i j) (hE4 i j)
  choose D hD hB' using fun i j => coneL1Control_remainder ha (hB i j) (hB4 i j)
  let S : Axis × Axis → ℝ := fun p => C p.1 p.2 + D p.1 p.2
  let M : ℝ := ∑ p : Axis × Axis, S p
  have hS (p : Axis × Axis) : 0 ≤ S p := add_nonneg (hC _ _) (hD _ _)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => hS i)
  have hm (p : Axis × Axis) : S p ≤ M :=
    Finset.single_le_sum (fun i _ => hS i) (Finset.mem_univ p)
  let ε : ℝ → ℝ≥0 := fun s => ⟨M * |s|, mul_nonneg hM (abs_nonneg _)⟩
  have hε : Tendsto (fun s => (ε s : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have h := ((continuous_const : Continuous (fun _ : ℝ => M)).mul continuous_abs).continuousAt.tendsto (x := (0 : ℝ))
    exact (by simpa [ε] using h.mono_left nhdsWithin_le_nhds)
  apply physicalSmearing_hasDerivAt_zero_of_test_L1 T dT ε hε
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ a := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hb : ∀ᶠ s : ℝ in 𝓝 0, s ∈ Metric.ball 0 a := Metric.ball_mem_nhds 0 ha
    exact hb.mono fun s hs => by
      simpa [Metric.mem_ball, Real.dist_eq] using (show dist s 0 < a from hs).le
  filter_upwards [hn] with s hs i j
  have hh : M * |s|^2 = |s| * (ε s : ℝ) := by dsimp [ε]; ring
  rw [← hh]
  exact ⟨(hE' i j s hs).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (hD i j)).trans (hm (i,j))) (sq_nonneg _)),
    (hB' i j s hs).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (hC i j)).trans (hm (i,j))) (sq_nonneg _))⟩

#print axioms physicalSmearing_hasDerivAt_zero_of_compact_Taylor


abbrev JointTest := ℝ × SpacetimeFrequency → ℂ

def jointPartial (d : ℝ × SpacetimeFrequency) (F : JointTest) : JointTest :=
  fun z => fderiv ℝ F z d

def parameterDir : ℝ × SpacetimeFrequency := (1,0)
def chartTimeDir : ℝ × SpacetimeFrequency := (0,(1,0))

theorem jointPartial_smooth {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (d : ℝ × SpacetimeFrequency) : ContDiff ℝ ∞ (jointPartial d F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem jointPartial_comm {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (d e : ℝ × SpacetimeFrequency) :
    jointPartial d (jointPartial e F) = jointPartial e (jointPartial d F) := by
  funext z
  have h : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiable le_rfl) z
  have hd (v : ℝ × SpacetimeFrequency) := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z h.hasFDerivAt
  have he (u v : ℝ × SpacetimeFrequency) :
      jointPartial u (jointPartial v F) z = fderiv ℝ (fderiv ℝ F) z u v := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ F) z u = _
    rw [(hd v).fderiv]
    rfl
  rw [he, he]
  exact hF.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) d e

theorem jointPartial_parameter_hasDerivAt {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (s : ℝ) (w : SpacetimeFrequency) :
    HasDerivAt (fun u => F (u,w)) (jointPartial parameterDir F (s,w)) s := by
  have h := ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  exact ((hF.differentiable (by simp) (s,w)).hasFDerivAt.comp_hasDerivAt s h)

private theorem jointPartial_chartTime {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (s : ℝ) (w : SpacetimeFrequency) :
    jointPartial chartTimeDir F (s,w) = fderiv ℝ (fun u => F (s,u)) w (1,0) := by
  let L : SpacetimeFrequency →L[ℝ] (ℝ × SpacetimeFrequency) :=
    ContinuousLinearMap.inr ℝ ℝ SpacetimeFrequency
  have h : HasFDerivAt (fun u => (s,u)) L w :=
    (hasFDerivAt_const s w).prodMk (hasFDerivAt_id w)
  have hs := ((hF.differentiable (by simp) (s,w)).hasFDerivAt.comp w h)
  change _ = fderiv ℝ (F ∘ Prod.mk s) w (1,0)
  rw [hs.fderiv]
  rfl

def jointChartIter : ℕ → JointTest → JointTest
  | 0 => id
  | n+1 => fun F => jointPartial chartTimeDir (jointChartIter n F)

def chartTestIter : ℕ → SpacetimeSchwartz → SpacetimeSchwartz
  | 0 => id
  | n+1 => fun φ => testTime (chartTestIter n φ)

theorem jointChartIter_smooth (n : ℕ) {F : JointTest} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointChartIter n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact jointPartial_smooth ih _

theorem jointChartIter_restrict (n : ℕ) {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (s : ℝ) (φ : SpacetimeSchwartz) (hφ : ∀ w, φ w = F (s,w)) (w : SpacetimeFrequency) :
    chartTestIter n φ w = jointChartIter n F (s,w) := by
  induction n generalizing w with
  | zero => exact hφ w
  | succ n ih =>
    change fderiv ℝ (chartTestIter n φ : SpacetimeFrequency → ℂ) w (1,0) =
      jointPartial chartTimeDir (jointChartIter n F) (s,w)
    rw [jointPartial_chartTime (jointChartIter_smooth n hF), show
      (chartTestIter n φ : SpacetimeFrequency → ℂ) = (fun u => jointChartIter n F (s,u)) from funext ih]

theorem jointChartIter_parameter_comm (n : ℕ) {F : JointTest} (hF : ContDiff ℝ ∞ F) :
    jointPartial parameterDir (jointChartIter n F) =
      jointChartIter n (jointPartial parameterDir F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change jointPartial _ (jointPartial _ (jointChartIter n F)) =
      jointPartial _ (jointChartIter n (jointPartial _ F))
    rw [jointPartial_comm (jointChartIter_smooth n hF), ih]

/-- With joint smoothness, the parameter derivative of the fourth
chart-time derivative is exactly the fourth chart-time derivative of
the parameter derivative. -/
theorem chartTime4_parameter_at_zero {F : JointTest} (hF : ContDiff ℝ ∞ F)
    (d : SpacetimeSchwartz) (hd : ∀ w, d w = jointPartial parameterDir F (0,w))
    (w : SpacetimeFrequency) :
    chartTime4 d w = jointPartial parameterDir (jointChartIter 4 F) (0,w) := by
  rw [jointChartIter_parameter_comm 4 hF]
  exact jointChartIter_restrict 4 (jointPartial_smooth hF parameterDir) 0 d hd w

#print axioms chartTime4_parameter_at_zero


private theorem timeIter_support (n : ℕ) (φ : SpacetimeSchwartz) :
    tsupport (chartTestIter n φ : SpacetimeFrequency → ℂ) ⊆
      tsupport (φ : SpacetimeFrequency → ℂ) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    refine (closure_minimal ?_ isClosed_closure).trans ih
    intro w hw
    by_contra hn
    apply hw
    change fderiv ℝ (chartTestIter n φ : SpacetimeFrequency → ℂ) w (1,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, ContinuousLinearMap.zero_apply]

/-- A jointly smooth path in the spacetime chart gives the two compact
Taylor hypotheses as soon as its test support is uniform near zero. -/
theorem compactTaylorData_of_joint {a : ℝ} {F : ℝ → SpacetimeSchwartz}
    {d : SpacetimeSchwartz} {K : Set SpacetimeFrequency}
    (hK : IsCompact K)
    (hs : ∀ s ∈ Icc (-a) a, tsupport (F s : SpacetimeFrequency → ℂ) ⊆ K)
    (hd : tsupport (d : SpacetimeFrequency → ℂ) ⊆ K)
    (hF : ContDiff ℝ ∞ (fun z : ℝ × SpacetimeFrequency => F z.1 z.2))
    (hd0 : ∀ w, d w = jointPartial parameterDir (fun z => F z.1 z.2) (0,w)) :
    Nonempty (CompactTaylorData a F d) ∧
      Nonempty (CompactTaylorData a (fun s => chartTime4 (F s)) (chartTime4 d)) := by
  have mk {G : ℝ → SpacetimeSchwartz} {e : SpacetimeSchwartz} {J : JointTest}
      (hJ : ContDiff ℝ ∞ J) (heq : ∀ s w, G s w = J (s,w))
      (hGs : ∀ s ∈ Icc (-a) a, tsupport (G s : SpacetimeFrequency → ℂ) ⊆ K)
      (hes : tsupport (e : SpacetimeFrequency → ℂ) ⊆ K)
      (hder : ∀ w, e w = jointPartial parameterDir J (0,w)) : CompactTaylorData a G e :=
    { K := K, compactK := hK
      supportF := fun s hs' => subset_closure.trans (hGs s hs')
      supportD := subset_closure.trans hes
      first := fun s w => jointPartial parameterDir J (s,w)
      second := fun s w => jointPartial parameterDir (jointPartial parameterDir J) (s,w)
      derivative := fun s _ w _ => by
        simp_rw [heq]
        exact jointPartial_parameter_hasDerivAt hJ s w
      secondDerivative := fun s _ w _ =>
        jointPartial_parameter_hasDerivAt (jointPartial_smooth hJ _) s w
      continuousSecond := (jointPartial_smooth (jointPartial_smooth hJ _) _).continuous.continuousOn
      derivative_zero := fun w _ => (hder w).symm }
  refine ⟨⟨mk hF (fun _ _ => rfl) hs hd hd0⟩, ⟨?_⟩⟩
  exact mk (jointChartIter_smooth 4 hF) (fun s w =>
    jointChartIter_restrict 4 hF s (F s) (fun _ => rfl) w)
      (fun s hs' => (timeIter_support 4 (F s)).trans (hs s hs'))
      ((timeIter_support 4 d).trans hd) (chartTime4_parameter_at_zero hF d hd0)

#print axioms compactTaylorData_of_joint

end Graviton.SchwartzFourier
