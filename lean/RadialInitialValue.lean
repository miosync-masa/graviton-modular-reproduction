import RadialInfinity
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! Existence on the whole open positive half-line for the radial IVP.
On each compact time interval, clip the state to apply Picard–Lindelöf.
A Grönwall bound independent of the clipping radius removes the clipping.
Uniqueness on overlaps then glues these solutions. No value at x = 0 is used. -/

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology NNReal

namespace Graviton.Radial

private abbrev State := ℝ × ℝ

private def field (V : ℝ → ℝ) (t : ℝ) (z : State) : State :=
  (z.2, V t * z.1)

private def clip (M s : ℝ) : ℝ := max (-M) (min M s)

private theorem clip_lipschitz (M : ℝ) : LipschitzWith 1 (clip M) :=
  (LipschitzWith.id.const_min M).const_max (-M)

private theorem clip_abs_le (M s : ℝ) (hM : 0 ≤ M) : |clip M s| ≤ M := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq_self {M s : ℝ} (h : |s| ≤ M) : clip M s = s := by
  unfold clip
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private theorem clip_abs_le_self (M s : ℝ) (hM : 0 ≤ M) : |clip M s| ≤ |s| := by
  by_cases h : |s| ≤ M
  · rw [clip_eq_self h]
  · exact (clip_abs_le M s hM).trans (le_of_lt (lt_of_not_ge h))

private def clipState (M : ℝ) (z : State) : State := (clip M z.1, clip M z.2)

private theorem clipState_lipschitz (M : ℝ) : LipschitzWith 1 (clipState M) := by
  simpa only [clipState, Function.comp_apply, mul_one, max_self] using
    (clip_lipschitz M |>.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))).prodMk
      (clip_lipschitz M |>.comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)))

private theorem clipState_norm (M : ℝ) (hM : 0 ≤ M) (z : State) : ‖clipState M z‖ ≤ M :=
  max_le (clip_abs_le M z.1 hM) (clip_abs_le M z.2 hM)

private theorem clipState_norm_le (M : ℝ) (hM : 0 ≤ M) (z : State) : ‖clipState M z‖ ≤ ‖z‖ := by
  change max |clip M z.1| |clip M z.2| ≤ max |z.1| |z.2|
  exact max_le_max (clip_abs_le_self _ _ hM) (clip_abs_le_self _ _ hM)

private theorem clipState_eq_self {M : ℝ} {z : State} (h : ‖z‖ ≤ M) : clipState M z = z := by
  change max |z.1| |z.2| ≤ M at h
  exact Prod.ext (clip_eq_self ((max_le_iff.mp h).1)) (clip_eq_self ((max_le_iff.mp h).2))

private theorem field_norm_le (V : ℝ → ℝ) {K : ℝ} (hK : 1 ≤ K) {t : ℝ} (ht : |V t| ≤ K)
    (z : State) : ‖field V t z‖ ≤ K * ‖z‖ := by
  change max |z.2| |V t * z.1| ≤ _
  rw [abs_mul]
  refine max_le ?_ ?_
  · calc
      _ ≤ ‖z‖ := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_left (norm_nonneg _) hK
  · exact mul_le_mul ht (le_max_left _ _) (abs_nonneg _) (zero_le_one.trans hK)

private theorem field_lipschitz (V : ℝ → ℝ) {K : ℝ≥0} (hK : 1 ≤ (K : ℝ)) {t : ℝ}
    (ht : |V t| ≤ K) : LipschitzWith K (field V t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, dist_eq_norm]
  have he : field V t z - field V t w = field V t (z - w) := by
    ext <;> simp [field, mul_sub]
  rw [he]
  exact field_norm_le V hK ht (z-w)

private theorem gronwall_right {z dz : ℝ → State} {l s r K : ℝ}
    (hls : l ≤ s) (hd : ∀ t ∈ Icc l r, HasDerivWithinAt z (dz t) (Icc l r) t)
    (hn : ∀ t ∈ Icc l r, ‖dz t‖ ≤ K * ‖z t‖) {t : ℝ} (ht : t ∈ Icc s r) :
    ‖z t‖ ≤ ‖z s‖ * Real.exp (K * (t-s)) := by
  have hinc : Icc s r ⊆ Icc l r := Icc_subset_Icc_left hls
  have hcont : ContinuousOn z (Icc s r) := fun x hx =>
    ((hd x (hinc hx)).mono hinc).continuousWithinAt
  have hr : ∀ x ∈ Ico s r, HasDerivWithinAt z (dz x) (Ici x) x := by
    intro x hx
    apply (hd x (hinc ⟨hx.1, hx.2.le⟩)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hy hyr
    exact ⟨hls.trans (hx.1.trans hy), hyr.le⟩
  rw [← gronwallBound_ε0]
  exact norm_le_gronwallBound_of_norm_deriv_right_le hcont hr (le_refl ‖z s‖)
    (fun x hx => by simpa only [add_zero] using hn x (hinc ⟨hx.1, hx.2.le⟩)) t ht

private theorem gronwall_left {z dz : ℝ → State} {l s r K : ℝ}
    (hsr : s ≤ r) (hd : ∀ t ∈ Icc l r, HasDerivWithinAt z (dz t) (Icc l r) t)
    (hn : ∀ t ∈ Icc l r, ‖dz t‖ ≤ K * ‖z t‖) {t : ℝ} (ht : t ∈ Icc l s) :
    ‖z t‖ ≤ ‖z s‖ * Real.exp (K * (s-t)) := by
  have hm : MapsTo Neg.neg (Icc (-r) (-l)) (Icc l r) :=
    fun _ h => ⟨le_neg.mp h.2, neg_le.mp h.1⟩
  have hder : ∀ x ∈ Icc (-r) (-l),
      HasDerivWithinAt (fun u => z (-u)) (-dz (-x)) (Icc (-r) (-l)) x := by
    intro x hx
    simpa only [Function.comp_def, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, neg_one_smul] using
      HasFDerivWithinAt.comp_hasDerivWithinAt x (hd (-x) (hm hx))
        (hasDerivAt_neg x).hasDerivWithinAt hm
  have hnorm : ∀ x ∈ Icc (-r) (-l), ‖-dz (-x)‖ ≤ K * ‖z (-x)‖ := by
    intro x hx
    rw [norm_neg]
    exact hn (-x) (hm hx)
  have hh := gronwall_right (neg_le_neg hsr) hder hnorm
      (show -t ∈ Icc (-s) (-l) from ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
  simpa only [neg_neg, neg_sub_neg] using hh

/-- Existence on every compact interval, with prescribed state at any interior point. -/
theorem compact_linear_system_exists (V : ℝ → ℝ) {l s r : ℝ} (hs : s ∈ Ioo l r)
    (hV : ContinuousOn V (Icc l r)) (z₀ : State) :
    ∃ z : ℝ → State, z s = z₀ ∧ ∀ t ∈ Ioo l r, HasDerivAt z (field V t (z t)) t := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hV.abs
  let K : ℝ≥0 := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩
  have hK : 1 ≤ (K : ℝ) := le_max_left _ _
  have hKB (t : ℝ) (ht : t ∈ Icc l r) : |V t| ≤ (K : ℝ) :=
    (hB (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  let M : ℝ≥0 := ⟨‖z₀‖ * Real.exp ((K : ℝ) * (r-l)) + 1, by positivity⟩
  let F : ℝ → State → State := fun t z => field V t (clipState M z)
  let a : ℝ≥0 := (K*M) * ⟨max (r-s) (s-l), (sub_nonneg.mpr hs.2.le).trans (le_max_left _ _)⟩
  let s₀ : Icc l r := ⟨s, ⟨hs.1.le, hs.2.le⟩⟩
  have hf : IsPicardLindelof F s₀ z₀ a 0 (K*M) K := by
    constructor
    · intro t ht
      have h := (field_lipschitz V hK (hKB t ht)).comp (clipState_lipschitz M)
      simpa only [mul_one] using h.lipschitzOnWith
    · intro z _
      exact continuousOn_const.prodMk (hV.mul continuousOn_const)
    · intro t ht z _
      change ‖field V t (clipState M z)‖ ≤ (K:ℝ)*(M:ℝ)
      exact (field_norm_le V hK (hKB t ht) _).trans
        (mul_le_mul_of_nonneg_left (clipState_norm M M.coe_nonneg z) K.coe_nonneg)
    · change ((K:ℝ)*(M:ℝ)) * max (r-s) (s-l) ≤ (a:ℝ) - 0
      rw [sub_zero]
      exact le_rfl
  obtain ⟨z, hzs, hz⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd (t : ℝ) (ht : t ∈ Icc l r) : ‖F t (z t)‖ ≤ (K:ℝ) * ‖z t‖ :=
    (field_norm_le V hK (hKB t ht) _).trans
      (mul_le_mul_of_nonneg_left (clipState_norm_le M M.coe_nonneg (z t)) K.coe_nonneg)
  have hzs' : z s = z₀ := hzs
  have hbound (t : ℝ) (ht : t ∈ Icc l r) : ‖z t‖ ≤ (M : ℝ) := by
    have he (d : ℝ) (hh : d ≤ r-l) :
        ‖z s‖ * Real.exp ((K:ℝ)*d) ≤ (M:ℝ) := by
      rw [hzs']
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hh K.coe_nonneg)) (norm_nonneg _)).trans (by dsimp [M]; linarith)
    rcases le_total t s with h | h
    · exact (gronwall_left hs.2.le hz hd ⟨ht.1, h⟩).trans (he _ (by linarith [ht.1, hs.2]))
    · exact (gronwall_right hs.1.le hz hd ⟨h, ht.2⟩).trans (he _ (by linarith [ht.2, hs.1]))
  refine ⟨z, hzs', fun t ht => ?_⟩
  have ht' : t ∈ Icc l r := ⟨ht.1.le, ht.2.le⟩
  have hh := (hz t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  change HasDerivAt z (field V t (clipState M (z t))) t at hh
  rwa [clipState_eq_self (hbound t ht')] at hh

private structure Chart (V : ℝ → ℝ) (s : ℝ) (z₀ : State) where
  l : ℝ
  r : ℝ
  l_pos : 0 < l
  initial_interior : s ∈ Ioo l r
  z : ℝ → State
  initial : z s = z₀
  derivative : ∀ t ∈ Ioo l r, HasDerivAt z (field V t (z t)) t

private theorem charts_agree {V : ℝ → ℝ} (hV : ContinuousOn V (Ioi 0))
    {s : ℝ} {z₀ : State} (A B : Chart V s z₀) {p : ℝ}
    (hpA : p ∈ Ioo A.l A.r) (hpB : p ∈ Ioo B.l B.r) : A.z p = B.z p := by
  let l := max A.l B.l
  let r := min A.r B.r
  have hls : l < s := max_lt A.initial_interior.1 B.initial_interior.1
  have hsr : s < r := lt_min A.initial_interior.2 B.initial_interior.2
  have hs : s ∈ Ioo l r := ⟨hls, hsr⟩
  have hio : Icc l r ⊆ Ioi 0 := fun x hx =>
    A.l_pos.trans_le ((le_max_left A.l B.l).trans hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hV.mono hio).abs
  let K : ℝ≥0 := ⟨max 1 M, zero_le_one.trans (le_max_left _ _)⟩
  have hK : 1 ≤ (K : ℝ) := le_max_left _ _
  have hKB (t : ℝ) (ht : t ∈ Ioo l r) : |V t| ≤ (K : ℝ) :=
    (hM (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).trans (le_max_right _ _)
  have hA : Ioo l r ⊆ Ioo A.l A.r := fun _ ht =>
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hB : Ioo l r ⊆ Ioo B.l B.r := fun _ ht =>
    ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hEq : EqOn A.z B.z (Ioo l r) := by
    apply ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t ht => (field_lipschitz V hK (hKB t ht)).lipschitzOnWith) hs
    · exact fun t ht => ⟨A.derivative _ (hA ht), mem_univ _⟩
    · exact fun t ht => ⟨B.derivative _ (hB ht), mem_univ _⟩
    · rw [A.initial, B.initial]
  exact hEq ⟨max_lt hpA.1 hpB.1, lt_min hpA.2 hpB.2⟩

/-- One solution for all positive x, not a family of unrelated local solutions. -/
theorem positive_linear_system_exists (V : ℝ → ℝ) (hV : ContinuousOn V (Ioi 0))
    {s : ℝ} (hs : 0 < s) (z₀ : State) :
    ∃ z : ℝ → State, z s = z₀ ∧ ∀ x > 0, HasDerivAt z (field V x (z x)) x := by
  classical
  have charts (p : ℝ) (hp : 0 < p) : ∃ A : Chart V s z₀, p ∈ Ioo A.l A.r := by
    let l := min p s / 2
    let r := max p s + 1
    have hl : 0 < l := half_pos (lt_min hp hs)
    have hs' : s ∈ Ioo l r :=
      ⟨(half_lt_self (lt_min hp hs)).trans_le (min_le_right _ _),
        (le_max_right _ _).trans_lt (lt_add_one _)⟩
    have hp' : p ∈ Ioo l r :=
      ⟨(half_lt_self (lt_min hp hs)).trans_le (min_le_left _ _),
        (le_max_left _ _).trans_lt (lt_add_one _)⟩
    have hio : Icc l r ⊆ Ioi 0 := fun _ hx => hl.trans_le hx.1
    obtain ⟨z, hzs, hz⟩ := compact_linear_system_exists V hs' (hV.mono hio) z₀
    exact ⟨⟨l, r, hl, hs', z, hzs, hz⟩, hp'⟩
  choose A hA using charts
  let z : ℝ → State := fun p => if hp : 0 < p then (A p hp).z p else 0
  refine ⟨z, ?_, ?_⟩
  · rw [show z s = (A s hs).z s by simp [z, hs], (A s hs).initial]
  · intro x hx
    let B := A x hx
    have hxB : x ∈ Ioo B.l B.r := hA x hx
    have he : B.z =ᶠ[𝓝 x] z := by
      filter_upwards [Ioo_mem_nhds hxB.1 hxB.2] with p hp
      have hp₀ : 0 < p := B.l_pos.trans hp.1
      change B.z p = dite (0 < p) _ _
      rw [dif_pos hp₀]
      exact charts_agree hV B (A p hp₀) hp (hA p hp₀)
    have hd := (B.derivative x hxB).congr_of_eventuallyEq he.symm
    rw [he.eq_of_nhds] at hd
    exact hd

/-- Scalar second-order IVP on (0,∞) for an arbitrary continuous potential. -/
theorem positive_second_order_exists (V : ℝ → ℝ) (hV : ContinuousOn V (Ioi 0))
    {s : ℝ} (hs : 0 < s) (y₀ dy₀ : ℝ) :
    ∃ y : ℝ → ℝ, y s = y₀ ∧ deriv y s = dy₀ ∧
      (∀ x > 0, DifferentiableAt ℝ y x) ∧
      ∀ x > 0, HasDerivAt (deriv y) (V x * y x) x := by
  obtain ⟨z, hz₀, hz⟩ := positive_linear_system_exists V hV hs (y₀,dy₀)
  let y := fun x => (z x).1
  have hfd (x : ℝ) (hx : 0 < x) : HasDerivAt y (z x).2 x :=
    by simpa [y, field] using (hz x hx).hasFDerivAt.fst.hasDerivAt
  have hsd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => (z t).2) (V x * y x) x :=
    by simpa [y, field] using (hz x hx).hasFDerivAt.snd.hasDerivAt
  refine ⟨y, congrArg Prod.fst hz₀, ?_, fun x hx => (hfd x hx).differentiableAt, ?_⟩
  · rw [(hfd s hs).deriv, hz₀]
  · intro x hx
    apply (hsd x hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hfd t ht).deriv

private theorem sector_continuous (R ℓ : ℝ) :
    ContinuousOn (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) (Ioi 0) :=
  (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (mem_Ioi.mp hx).ne')).sub
      (continuousOn_const.mul (continuous_id.pow 2).continuousOn)

/-- The left endpoint now has an actual real zero-energy solution that is not L². -/
theorem sector_exists_non_L2_near_zero (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) :
    ∃ y : ℝ → ℝ,
      LeftSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) y (comparisonRadius R) ∧
      ∀ c > 0, ¬ IntegrableOn (fun x => y x^2) (Ioo 0 c) := by
  let b := comparisonRadius R
  have hb : 0 < b := comparisonRadius_pos R
  obtain ⟨y, hy₀, hdy₀, hy, hdy⟩ := positive_second_order_exists
    _ (sector_continuous R ℓ) hb (criticalProfile b) (deriv criticalProfile b)
  have hyL : LeftSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) y b :=
    ⟨fun x hx => hy x hx.1, fun x hx => (hdy x hx.1).differentiableAt,
      fun x hx => (hdy x hx.1).deriv⟩
  refine ⟨y, hyL, ?_⟩
  intro c hc h
  let d := min c b / 2
  have hd : 0 < d := half_pos (lt_min hc hb)
  have hd' : d ≤ c := (half_lt_self (lt_min hc hb)).le.trans (min_le_left _ _)
  have h₁ := h.mono_set (Ioo_subset_Ioo_right hd')
  have h₂ : IntegrableOn (fun x => y x^2) (Icc d b) := by
    have hcont : ContinuousOn y (Icc d b) := fun x hx =>
      (hy x (hd.trans_le hx.1)).continuousAt.continuousWithinAt
    exact (hcont.pow 2).integrableOn_Icc
  apply sector_matched_solution_not_square_integrable R ℓ hℓ y hyL hy₀ hdy₀
  apply (h₁.union h₂).mono_set
  intro x hx
  rcases lt_or_ge x d with hxd | hxd
  · exact Or.inl (show x ∈ Ioo 0 d from ⟨hx.1, hxd⟩)
  · exact Or.inr (show x ∈ Icc d b from ⟨hxd, hx.2.le⟩)

/-- The right endpoint also has an actual non-L² solution, by the nondegenerate
pair with initial states (1,0) and (0,1). The abstract Weyl theorem is separate. -/
theorem sector_exists_non_L2_at_infinity (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {a : ℝ} (ha : 0 < a) :
    ∃ y : ℝ → ℝ,
      RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) y a ∧
      ¬ IntegrableOn (fun x => y x^2) (Ioi a) := by
  let s := a+1
  have has : a < s := lt_add_one _
  have hs := ha.trans has
  obtain ⟨u, hu₀, hdu₀, hu, hdu⟩ := positive_second_order_exists _ (sector_continuous R ℓ) hs 1 0
  obtain ⟨v, hv₀, hdv₀, hv, hdv⟩ := positive_second_order_exists _ (sector_continuous R ℓ) hs 0 1
  have huR : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) u a :=
    ⟨fun x hx => hu x (ha.trans hx), fun x hx => (hdu x (ha.trans hx)).differentiableAt,
      fun x hx => (hdu x (ha.trans hx)).deriv⟩
  have hvR : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) v a :=
    ⟨fun x hx => hv x (ha.trans hx), fun x hx => (hdv x (ha.trans hx)).differentiableAt,
      fun x hx => (hdv x (ha.trans hx)).deriv⟩
  have hw : solutionWronskian u v s ≠ 0 := by
    simp [solutionWronskian, hu₀, hdu₀, hv₀, hdv₀]
  have h := sector_right_pair_not_both_L2 R ℓ hℓ ha huR hvR has hw
  by_cases H : IntegrableOn (fun x => u x^2) (Ioi a)
  · exact ⟨v, hvR, fun hv₂ => h ⟨H, hv₂⟩⟩
  · exact ⟨u, huR, H⟩

#print axioms compact_linear_system_exists
#print axioms positive_second_order_exists
#print axioms sector_exists_non_L2_near_zero
#print axioms sector_exists_non_L2_at_infinity

end Graviton.Radial
