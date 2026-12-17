import DiamondFiniteMixing

/-! Explicit finite inverse-flow test formula and compact support
control in the same chart as the one-particle smear. -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open Set Complex Graviton.Axis Graviton.CurvatureEnergy Graviton.LocalEnergy
open Graviton.ConformalVariation Graviton.CurvaturePairing

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 420000

private def testEventChart : Event →L[ℝ] SpacetimeFrequency :=
  LinearMap.toContinuousLinearMap {
    toFun := eventToChart
    map_add' := fun _ _ => Prod.ext rfl (by ext a; rfl)
    map_smul' := fun _ _ => Prod.ext rfl (by ext a; rfl) }

def chartFinite (R s : ℝ) (w : SpacetimeFrequency) : SpacetimeFrequency :=
  eventToChart (diamondFinite R s (eventCoords w))

theorem chartFinite_inside {R : ℝ} {w : SpacetimeFrequency} (hR : 0 < R)
    (hw : w ∈ chartDiamond R) (s : ℝ) : chartFinite R s w ∈ chartDiamond R := by
  change eventCoords (eventToChart _) ∈ diamond R
  rw [eventCoords_eventToChart]
  exact diamondFinite_inside hR hw s

theorem chartFinite_add {R : ℝ} {w : SpacetimeFrequency} (hR : 0 < R)
    (hw : w ∈ chartDiamond R) (s t : ℝ) : chartFinite R s (chartFinite R t w) = chartFinite R (s+t) w := by
  simp only [chartFinite, eventCoords_eventToChart, diamondFinite_add hR hw]

@[simp] theorem chartFinite_zero (R : ℝ) (w : SpacetimeFrequency) : chartFinite R 0 w = w := by
  simp [chartFinite]

theorem chartFinite_inverse {R : ℝ} {w : SpacetimeFrequency} (hR : 0 < R)
    (hw : w ∈ chartDiamond R) (s : ℝ) : chartFinite R (-s) (chartFinite R s w) = w := by
  rw [chartFinite_add hR hw, neg_add_cancel, chartFinite_zero]

private theorem flowParameter_smooth : ContDiff ℝ ∞ flowParameter :=
  (Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const)
    (fun s => by positivity)

def finiteEventTube (R : ℝ) : Set (ℝ × Event) := univ ×ˢ diamond R

private theorem sqLength_smooth : ContDiff ℝ ∞ (sqLength : Position → ℝ) := by
  exact (((contDiff_apply ℝ ℝ x).pow 2).add ((contDiff_apply ℝ ℝ y).pow 2)).add ((contDiff_apply ℝ ℝ z).pow 2)

private theorem diamondDen_joint_smooth (R : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Event => diamondDen R (flowParameter z.1) z.2) := by
  have hb := flowParameter_smooth.comp (contDiff_fst : ContDiff ℝ ∞ (fun z : ℝ × Event => z.1))
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Event => z.2.1) := contDiff_fst.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun z : ℝ × Event => sqLength z.2.2) :=
    sqLength_smooth.comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_const.add ((hb.mul ht).div_const R)).pow 2).sub
    (((hb.pow 2).mul hr).div_const (R^2))

theorem diamondScale_joint_smoothOn {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Event => diamondScale R (flowParameter z.1) z.2)
      (finiteEventTube R) := by
  have hb := flowParameter_smooth.comp (contDiff_fst : ContDiff ℝ ∞ (fun z : ℝ × Event => z.1))
  refine (contDiff_const.sub (hb.pow 2)).contDiffOn.div
    (diamondDen_joint_smooth R).contDiffOn ?_
  exact fun z hz => (diamondDen_positive hR (flowParameter_abs_lt_one z.1) hz.2).ne'

theorem diamondFinite_joint_smoothOn {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Event => diamondFinite R z.1 z.2) (finiteEventTube R) := by
  have hb := flowParameter_smooth.comp (contDiff_fst : ContDiff ℝ ∞ (fun z : ℝ × Event => z.1))
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Event => z.2.1) := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun z : ℝ × Event => z.2.2) := contDiff_snd.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun z : ℝ × Event => sqLength z.2.2) := sqLength_smooth.comp hx
  have hnum : ContDiff ℝ ∞ (fun z : ℝ × Event =>
      (z.2.1+R*flowParameter z.1)*(1+flowParameter z.1*z.2.1/R) -
        flowParameter z.1*sqLength z.2.2/R) :=
    ((ht.add (contDiff_const.mul hb)).mul
      (contDiff_const.add ((hb.mul ht).div_const R))).sub ((hb.mul hr).div_const R)
  exact (hnum.contDiffOn.div (diamondDen_joint_smooth R).contDiffOn
    (fun z hz => (diamondDen_positive hR (flowParameter_abs_lt_one z.1) hz.2).ne')).prodMk
      ((diamondScale_joint_smoothOn hR).smul hx.contDiffOn)

theorem chartFinite_joint_smoothOn {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun z : ℝ × SpacetimeFrequency => chartFinite R z.1 z.2)
      (univ ×ˢ chartDiamond R) := by
  let X := ℝ × SpacetimeFrequency
  let u : Set X := univ ×ˢ chartDiamond R
  let g (z : X) : ℝ × Event := (z.1, eventCoords z.2)
  have hg : ContDiffOn ℝ ∞ g u :=
    (contDiff_fst.prodMk (eventCoords.contDiff.comp contDiff_snd)).contDiffOn
  have hm : MapsTo g u (finiteEventTube R) := fun _ hz => hz
  have hh : ContDiffOn ℝ ∞ ((fun z : ℝ × Event => diamondFinite R z.1 z.2) ∘ g) u :=
    (diamondFinite_joint_smoothOn hR).comp hg hm
  exact testEventChart.contDiff.comp_contDiffOn hh

/-- The finite test formula for the bilinear dual Φ=P−iQ,
extended by zero off the diamond. -/
def finiteComplexTest (R s : ℝ) {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    (w : SpacetimeFrequency) (i j : Axis) : ℂ := by
  classical
  exact if w ∈ chartDiamond R then
    let q := eventCoords w
    let w' := chartFinite R (-s) w
    (diamondScale R (flowParameter (-s)) q : ℂ) *
      spinTensor (finiteSpin R (-s) q) (fun a b => φ.e a b w' - I * φ.b a b w') i j
  else 0

theorem finiteComplexTest_symmetric (R s : ℝ) {U : Set SpacetimeFrequency}
    (φ : LocalTestPair U) (w : SpacetimeFrequency) (i j : Axis) :
    finiteComplexTest R s φ w i j = finiteComplexTest R s φ w j i := by
  unfold finiteComplexTest
  split
  · dsimp only
    congr 1
    apply spinTensor_symmetric
    intro a b
    rw [φ.symE a b, φ.symB a b]
  · rfl

variable {R : ℝ}

/-- A common compact original support yields a common compact support
for the pulled-back paths over any bounded closed parameter interval. -/
theorem finiteComplexTest_uniform_support (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) {K : Set SpacetimeFrequency}
    (hK : IsCompact K) (hKU : K ⊆ chartDiamond R)
    (hE : ∀ i j, Function.support (φ.e i j : SpacetimeFrequency → ℂ) ⊆ K)
    (hB : ∀ i j, Function.support (φ.b i j : SpacetimeFrequency → ℂ) ⊆ K) (a : ℝ) :
    ∃ J : Set SpacetimeFrequency, IsCompact J ∧ J ⊆ chartDiamond R ∧
      ∀ s ∈ Icc (-a) a, ∀ i j, Function.support (fun w => finiteComplexTest R s φ w i j) ⊆ J := by
  let F := fun z : ℝ × SpacetimeFrequency => chartFinite R z.1 z.2
  let J := F '' (Icc (-a) a ×ˢ K)
  have hc : ContinuousOn F (Icc (-a) a ×ˢ K) :=
    (chartFinite_joint_smoothOn hR).continuousOn.mono (fun _ h => ⟨mem_univ _,hKU h.2⟩)
  refine ⟨J,(isCompact_Icc.prod hK).image_of_continuousOn hc, ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact chartFinite_inside hR (hKU hz.2) z.1
  · intro s hs i j w hw
    have hwu : w ∈ chartDiamond R := by
      by_contra hn
      exact hw (by simp [finiteComplexTest, hn])
    have hwK : chartFinite R (-s) w ∈ K := by
      by_contra hn
      have he (a b : Axis) : φ.e a b (chartFinite R (-s) w) = 0 := by
        by_contra hh
        exact hn (hE a b hh)
      have hb (a b : Axis) : φ.b a b (chartFinite R (-s) w) = 0 := by
        by_contra hh
        exact hn (hB a b hh)
      exact hw (by simp [finiteComplexTest, hwu, he, hb, spinTensor, sum3])
    exact ⟨(s, chartFinite R (-s) w),⟨hs,hwK⟩,by simpa [F] using chartFinite_inverse hR hwu (-s)⟩

#print axioms finiteComplexTest_uniform_support


theorem finiteSpin_joint_smoothOn {R : ℝ} (hR : 0 < R) (i j : Axis) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Event => finiteSpin R z.1 z.2 i j) (finiteEventTube R) := by
  let A (z : ℝ × Event) : ℂ := ((1 + flowParameter z.1*z.2.1/R : ℝ) : ℂ)
  let V (k : Axis) (z : ℝ × Event) : ℂ := ((flowParameter z.1*z.2.2 k/R : ℝ) : ℂ)
  have hb : ContDiff ℝ ∞ (fun z : ℝ × Event => flowParameter z.1) :=
    flowParameter_smooth.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Event => z.2.1) := contDiff_fst.comp contDiff_snd
  have hx (k : Axis) : ContDiff ℝ ∞ (fun z : ℝ × Event => z.2.2 k) :=
    (contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_snd)
  have ha : ContDiff ℝ ∞ A :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((hb.mul ht).div_const R))
  have hv (k : Axis) : ContDiff ℝ ∞ (V k) :=
    Complex.ofRealCLM.contDiff.comp ((hb.mul (hx k)).div_const R)
  have hs : ContDiff ℝ ∞ (fun z => sum3 (fun k => V k z ^ 2)) :=
    ((((hv x).pow 2).add ((hv y).pow 2)).add ((hv z).pow 2))
  have hc : ContDiff ℝ ∞ (fun z => boostCross (fun k => V k z) i j) :=
    (((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × Event => (eps i x j : ℂ))).mul (hv x)).add
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × Event => (eps i y j : ℂ))).mul (hv y))).add
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × Event => (eps i Axis.z j : ℂ))).mul (hv Axis.z))
  have he : ContDiff ℝ ∞ (fun z => spinEven (A z) (fun k => V k z) i j) :=
    (((ha.pow 2).add hs).mul contDiff_const).sub ((contDiff_const.mul (hv i)).mul (hv j))
  have ho : ContDiff ℝ ∞ (fun z => spinOdd (A z) (fun k => V k z) i j) :=
    (contDiff_const.mul ha).mul hc
  have hn : ContDiff ℝ ∞ (fun z => spinNumerator (A z) (fun k => V k z) i j) :=
    he.add (contDiff_const.mul ho)
  have hd : ContDiff ℝ ∞ (fun z => spinDen (A z) (fun k => V k z)) := (ha.pow 2).sub hs
  have hne : ∀ z ∈ finiteEventTube R, spinDen (A z) (fun k => V k z) ≠ 0 := by
    intro z hz
    dsimp [A, V]
    rw [spinDen_finite]
    exact Complex.ofReal_ne_zero.mpr
      (diamondDen_positive hR (flowParameter_abs_lt_one z.1) hz.2).ne'
  change ContDiffOn ℝ ∞ (fun z => spinNumerator (A z) (fun k => V k z) i j /
    spinDen (A z) (fun k => V k z)) (finiteEventTube R)
  simp only [div_eq_mul_inv]
  exact hn.contDiffOn.mul (hd.contDiffOn.inv hne)

private def reverseChartEvent (z : ℝ × SpacetimeFrequency) : ℝ × Event :=
  (-z.1, eventCoords z.2)

private theorem reverseChartEvent_smooth : ContDiff ℝ ∞ reverseChartEvent :=
  contDiff_fst.neg.prodMk (eventCoords.contDiff.comp contDiff_snd)

private theorem reverseChartEvent_maps (R : ℝ) :
    MapsTo reverseChartEvent (univ ×ˢ chartDiamond R) (finiteEventTube R) :=
  fun _ hz => ⟨mem_univ _,hz.2⟩

private theorem chartFinite_reverse_smoothOn {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun z : ℝ × SpacetimeFrequency => chartFinite R (-z.1) z.2)
      (univ ×ˢ chartDiamond R) := by
  have hh : ContDiffOn ℝ ∞ ((fun z : ℝ × Event => diamondFinite R z.1 z.2) ∘ reverseChartEvent)
      (univ ×ˢ chartDiamond R) :=
    (diamondFinite_joint_smoothOn hR).comp reverseChartEvent_smooth.contDiffOn (reverseChartEvent_maps R)
  exact testEventChart.contDiff.comp_contDiffOn hh

theorem finiteComplexTest_smoothOn (hR : 0 < R) (φ : LocalTestPair (chartDiamond R)) (i j : Axis) :
    ContDiffOn ℝ ∞ (fun z : ℝ × SpacetimeFrequency => finiteComplexTest R z.1 φ z.2 i j)
      (univ ×ˢ chartDiamond R) := by
  let X := ℝ × SpacetimeFrequency
  let U : Set X := univ ×ˢ chartDiamond R
  let L (a b : Axis) (z : X) := finiteSpin R (-z.1) (eventCoords z.2) a b
  let P (a b : Axis) (z : X) :=
    φ.e a b (chartFinite R (-z.1) z.2) - I * φ.b a b (chartFinite R (-z.1) z.2)
  have hL (a b : Axis) : ContDiffOn ℝ ∞ (L a b) U := by
    change ContDiffOn ℝ ∞
      ((fun y : ℝ × Event => finiteSpin R y.1 y.2 a b) ∘ reverseChartEvent)
      (univ ×ˢ chartDiamond R)
    exact (finiteSpin_joint_smoothOn hR a b).comp
      reverseChartEvent_smooth.contDiffOn (reverseChartEvent_maps R)
  have hP (a b : Axis) : ContDiffOn ℝ ∞ (P a b) U := by
    let g (z : X) := chartFinite R (-z.1) z.2
    have hg : ContDiffOn ℝ ∞ g U := chartFinite_reverse_smoothOn hR
    have he : ContDiff ℝ ∞ (φ.e a b : SpacetimeFrequency → ℂ) := (φ.e a b).smooth'
    have hb : ContDiff ℝ ∞ (φ.b a b : SpacetimeFrequency → ℂ) := (φ.b a b).smooth'
    have he' : ContDiffOn ℝ ∞ ((φ.e a b : SpacetimeFrequency → ℂ) ∘ g) U :=
      he.comp_contDiffOn hg
    have hb' : ContDiffOn ℝ ∞ ((φ.b a b : SpacetimeFrequency → ℂ) ∘ g) U :=
      hb.comp_contDiffOn hg
    have hi : ContDiffOn ℝ ∞ (fun _ : X => I) U := contDiffOn_const
    exact he'.sub (hi.mul hb')
  have hterm (a b : Axis) : ContDiffOn ℝ ∞ (fun z => L i a z * P a b z * L j b z) U :=
    ((hL i a).mul (hP a b)).mul (hL j b)
  have hsum (a : Axis) : ContDiffOn ℝ ∞ (fun z => sum3 (fun b => L i a z * P a b z * L j b z)) U :=
    ((hterm a x).add (hterm a y)).add (hterm a Axis.z)
  have hspin : ContDiffOn ℝ ∞ (fun z => spinTensor (fun a b => L a b z) (fun a b => P a b z) i j) U :=
    ((hsum x).add (hsum y)).add (hsum Axis.z)
  have hscale0 : ContDiffOn ℝ ∞
      ((fun z : ℝ × Event => diamondScale R (flowParameter z.1) z.2) ∘ reverseChartEvent) U :=
    (diamondScale_joint_smoothOn hR).comp reverseChartEvent_smooth.contDiffOn (reverseChartEvent_maps R)
  have hscale : ContDiffOn ℝ ∞
      (fun z : X => (diamondScale R (flowParameter (-z.1)) (eventCoords z.2) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hscale0
  refine (hscale.mul hspin).congr (fun z hz => ?_)
  classical
  rw [show finiteComplexTest R z.1 φ z.2 i j =
    (diamondScale R (flowParameter (-z.1)) (eventCoords z.2) : ℂ) *
      spinTensor (fun a b => L a b z) (fun a b => P a b z) i j by
        simp only [finiteComplexTest, if_pos hz.2, L, P]]

private noncomputable local instance : Fintype Axis :=
  Fintype.ofEquiv (Fin 3) Graviton.CurvatureIntegral.axisFin.symm

private def originalTestSupport (φ : LocalTestPair (chartDiamond R)) : Set SpacetimeFrequency :=
  ⋃ i : Axis, ⋃ j : Axis,
    tsupport (φ.e i j : SpacetimeFrequency → ℂ) ∪ tsupport (φ.b i j : SpacetimeFrequency → ℂ)

private theorem originalTestSupport_compact (φ : LocalTestPair (chartDiamond R)) :
    IsCompact (originalTestSupport φ) :=
  isCompact_iUnion (fun i => isCompact_iUnion (fun j => (φ.compactE i j).union (φ.compactB i j)))

private theorem originalTestSupport_inside (φ : LocalTestPair (chartDiamond R)) :
    originalTestSupport φ ⊆ chartDiamond R := by
  intro w hw
  simp only [originalTestSupport, mem_iUnion, mem_union] at hw
  obtain ⟨i,j,h⟩ := hw
  exact h.elim (fun h => φ.insideE i j h) (fun h => φ.insideB i j h)

theorem finiteComplexTest_local_uniform_support (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (a : ℝ) :
    ∃ J : Set SpacetimeFrequency, IsCompact J ∧ J ⊆ chartDiamond R ∧
      ∀ s ∈ Icc (-a) a, ∀ i j, Function.support (fun w => finiteComplexTest R s φ w i j) ⊆ J := by
  refine finiteComplexTest_uniform_support hR φ (originalTestSupport_compact φ)
    (originalTestSupport_inside φ) ?_ ?_ a
  · intro i j w hw
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,Or.inl (subset_closure hw)⟩⟩
  · intro i j w hw
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,Or.inr (subset_closure hw)⟩⟩

/-- The moving compact support stays strictly inside the diamond on
each bounded parameter interval. Its zero extension is jointly smooth. -/
theorem finiteComplexTest_smooth (hR : 0 < R) (φ : LocalTestPair (chartDiamond R)) (i j : Axis) :
    ContDiff ℝ ∞ (fun z : ℝ × SpacetimeFrequency => finiteComplexTest R z.1 φ z.2 i j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ chartDiamond R
  · exact (finiteComplexTest_smoothOn hR φ i j).contDiffAt
      ((isOpen_univ.prod (chartDiamond_isOpen R)).mem_nhds ⟨mem_univ _,hz⟩)
  · let a := |z.1| + 1
    obtain ⟨J,hJ,hJU,hJ'⟩ := finiteComplexTest_local_uniform_support hR φ a
    have hmem : z ∈ Ioo (-a) a ×ˢ Jᶜ := ⟨abs_lt.mp (by dsimp [a]; linarith), fun h => hz (hJU h)⟩
    have hev : ∀ᶠ y in 𝓝 z, y ∈ Ioo (-a) a ×ˢ Jᶜ :=
      (isOpen_Ioo.prod hJ.isClosed.isOpen_compl).mem_nhds hmem
    exact contDiffAt_const.congr_of_eventuallyEq (hev.mono fun y hy => by
      by_contra hn
      exact hy.2 (hJ' _ ⟨hy.1.1.le,hy.1.2.le⟩ i j hn))

#print axioms finiteComplexTest_smooth


theorem finiteComplexTest_compact_inside (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (s : ℝ) (i j : Axis) :
    HasCompactSupport (fun w => finiteComplexTest R s φ w i j) ∧
      tsupport (fun w => finiteComplexTest R s φ w i j) ⊆ chartDiamond R := by
  obtain ⟨J,hJ,hJU,hJs⟩ := finiteComplexTest_local_uniform_support hR φ |s|
  have hsub := closure_minimal (hJs s ⟨neg_abs_le _,le_abs_self _⟩ i j) hJ.isClosed
  exact ⟨hJ.of_isClosed_subset isClosed_closure hsub, hsub.trans hJU⟩

private def realTestComponent (magnetic : Bool) (z : ℂ) : ℂ :=
  if magnetic then ((-z.im : ℝ) : ℂ) else (z.re : ℂ)

private theorem realTestComponent_smooth (m : Bool) : ContDiff ℝ ∞ (realTestComponent m) := by
  cases m
  · exact Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  · exact Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff.neg

private def finiteComponent (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (m : Bool) (s : ℝ) (i j : Axis) : SpacetimeSchwartz := by
  let F : SpacetimeFrequency → ℂ := fun w => finiteComplexTest R s φ w i j
  have hF : ContDiff ℝ ∞ F :=
    (finiteComplexTest_smooth hR φ i j).comp (contDiff_const.prodMk contDiff_id)
  have hc : HasCompactSupport F := (finiteComplexTest_compact_inside hR φ s i j).1
  have hzero : realTestComponent m 0 = 0 := by cases m <;> simp [realTestComponent]
  exact compactSpacetimeTest (realTestComponent m ∘ F)
    ((realTestComponent_smooth m).comp hF) (hc.comp_left hzero)

private theorem finiteComponent_tsupport (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (m : Bool) (s : ℝ) (i j : Axis) :
    tsupport (finiteComponent hR φ m s i j : SpacetimeFrequency → ℂ) ⊆
      tsupport (fun w => finiteComplexTest R s φ w i j) := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  by_contra hn
  have h := image_eq_zero_of_notMem_tsupport hn
  apply hw
  change realTestComponent m (finiteComplexTest R s φ w i j) = 0
  rw [h]
  cases m <;> simp [realTestComponent]

/-- The inverse-flow formula defines an actual compact, real,
symmetric Schwartz test pair. This does not assert covariance yet. -/
def finiteLocalizedTest (hR : 0 < R) (φ : LocalTestPair (chartDiamond R)) (s : ℝ) :
    LocalTestPair (chartDiamond R) where
  e := finiteComponent hR φ false s
  b := finiteComponent hR φ true s
  symE i j := by
    ext w
    exact congrArg (realTestComponent false) (finiteComplexTest_symmetric R s φ w i j)
  symB i j := by
    ext w
    exact congrArg (realTestComponent true) (finiteComplexTest_symmetric R s φ w i j)
  compactE i j := (finiteComplexTest_compact_inside hR φ s i j).1.of_isClosed_subset
    isClosed_closure (finiteComponent_tsupport hR φ false s i j)
  compactB i j := (finiteComplexTest_compact_inside hR φ s i j).1.of_isClosed_subset
    isClosed_closure (finiteComponent_tsupport hR φ true s i j)
  insideE i j := (finiteComponent_tsupport hR φ false s i j).trans
    (finiteComplexTest_compact_inside hR φ s i j).2
  insideB i j := (finiteComponent_tsupport hR φ true s i j).trans
    (finiteComplexTest_compact_inside hR φ s i j).2

theorem finiteLocalizedTest_real (hR : 0 < R) (φ : LocalTestPair (chartDiamond R)) (s : ℝ) :
    (finiteLocalizedTest hR φ s).IsReal :=
  ⟨fun _ _ _ => Complex.ofReal_im _,fun _ _ _ => Complex.ofReal_im _⟩

theorem finiteLocalizedTest_joint_smooth (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (i j : Axis) :
    ContDiff ℝ ∞ (fun z : ℝ × SpacetimeFrequency => (finiteLocalizedTest hR φ z.1).e i j z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × SpacetimeFrequency => (finiteLocalizedTest hR φ z.1).b i j z.2) :=
  ⟨(realTestComponent_smooth false).comp (finiteComplexTest_smooth hR φ i j),
    (realTestComponent_smooth true).comp (finiteComplexTest_smooth hR φ i j)⟩

theorem finiteLocalizedTest_uniform_support (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (a : ℝ) :
    ∃ J : Set SpacetimeFrequency, IsCompact J ∧ J ⊆ chartDiamond R ∧
      ∀ s ∈ Icc (-a) a, ∀ i j,
        tsupport ((finiteLocalizedTest hR φ s).e i j : SpacetimeFrequency → ℂ) ⊆ J ∧
        tsupport ((finiteLocalizedTest hR φ s).b i j : SpacetimeFrequency → ℂ) ⊆ J := by
  obtain ⟨J,hJ,hJU,hJ'⟩ := finiteComplexTest_local_uniform_support hR φ a
  exact ⟨J,hJ,hJU,fun s hs i j =>
    ⟨(finiteComponent_tsupport hR φ false s i j).trans
        (closure_minimal (hJ' s hs i j) hJ.isClosed),
      (finiteComponent_tsupport hR φ true s i j).trans
        (closure_minimal (hJ' s hs i j) hJ.isClosed)⟩⟩

#print axioms finiteLocalizedTest_uniform_support
#print axioms finiteLocalizedTest_joint_smooth

end Graviton.SchwartzFourier
