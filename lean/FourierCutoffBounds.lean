import FourierCutoff

/-! Uniform Cartesian derivative estimates for the actual two-scale cutoff.
The constants do not depend on the cut index. -/

noncomputable section

open scoped SchwartzMap ENNReal ContDiff RealInnerProductSpace Topology
open Filter Set Metric MeasureTheory
open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

private def bumpC (ξ : Space) : ℂ := (cutoffBump ξ : ℝ)

private theorem bumpC_smooth : ContDiff ℝ ∞ bumpC :=
  Complex.ofRealCLM.contDiff.comp cutoffBump.contDiff

private theorem cutD_smooth {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (cutD i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem cutD_const (i : Axis) (c : ℂ) :
    cutD i (fun _ => c) = fun _ => 0 := funext fun ξ => by simp [cutD]

private theorem cutD_eventual {f g : Space → ℂ} {ξ : Space} (i : Axis)
    (h : f =ᶠ[𝓝 ξ] g) : cutD i f =ᶠ[𝓝 ξ] cutD i g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with u hu
  exact congrArg (fun a : Space →L[ℝ] ℂ => a (basis i)) (Filter.EventuallyEq.fderiv_eq hu)

private theorem cutD_eq_zero_of_eventual_const {f : Space → ℂ} {ξ : Space}
    (i : Axis) (c : ℂ) (h : f =ᶠ[𝓝 ξ] (fun _ => c)) :
    cutD i f ξ = 0 ∧ cutD i (cutD i f) ξ = 0 := by
  have h₁ := cutD_eventual i h
  have h₂ := cutD_eventual i h₁
  rw [cutD_const] at h₁
  rw [cutD_const, cutD_const] at h₂
  exact ⟨h₁.eq_of_nhds, h₂.eq_of_nhds⟩

private theorem bumpC_flat {ξ : Space} (h : 2 < ‖ξ‖) :
    bumpC =ᶠ[𝓝 ξ] (fun _ => 0) := by
  have ho : IsOpen {u : Space | 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds h] with u hu
  have hz : cutoffBump u = 0 :=
    cutoffBump.zero_of_le_dist (by simpa [dist_zero_right, cutoffBump] using hu.le)
  simp [bumpC, hz]

private def jetSize (i : Axis) (ξ : Space) : ℝ :=
  ‖cutD i bumpC ξ‖ + ‖cutD i (cutD i bumpC) ξ‖

private theorem jetSize_cont (i : Axis) : Continuous (jetSize i) :=
  (cutD_smooth bumpC_smooth i).continuous.norm.add
    (cutD_smooth (cutD_smooth bumpC_smooth i) i).continuous.norm

private theorem bumpC_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ξ, ‖cutD i bumpC ξ‖ ≤ C ∧ ‖cutD i (cutD i bumpC) ξ‖ ≤ C := by
  let W : Space → ℝ := fun ξ => jetSize x ξ + jetSize y ξ + jetSize z ξ
  have hw : Continuous W := ((jetSize_cont x).add (jetSize_cont y)).add (jetSize_cont z)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) 2).bddAbove_image hw.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro i ξ
  by_cases hξ : ‖ξ‖ ≤ 2
  · have hbound : W ξ ≤ M := hM ⟨ξ, by simpa [mem_closedBall, dist_zero_right] using hξ, rfl⟩
    have hjet : jetSize i ξ ≤ W ξ := by
      have hn (j : Axis) : 0 ≤ jetSize j ξ := by unfold jetSize; positivity
      cases i <;> dsimp only [W] <;> linarith [hn x, hn y, hn z]
    have h₁ : ‖cutD i bumpC ξ‖ ≤ jetSize i ξ := by unfold jetSize; exact le_add_of_nonneg_right (norm_nonneg _)
    have h₂ : ‖cutD i (cutD i bumpC) ξ‖ ≤ jetSize i ξ := by unfold jetSize; exact le_add_of_nonneg_left (norm_nonneg _)
    exact ⟨h₁.trans (hjet.trans (hbound.trans (le_max_left _ _))),
      h₂.trans (hjet.trans (hbound.trans (le_max_left _ _)))⟩
  · obtain ⟨h₁, h₂⟩ := cutD_eq_zero_of_eventual_const i 0 (bumpC_flat (lt_of_not_ge hξ))
    simp [h₁, h₂]

private theorem cutD_scale (i : Axis) (a : ℝ) (f : Space → ℂ) (ξ : Space) :
    cutD i (fun u => f (a • u)) ξ = (a : ℂ) * cutD i f (a • ξ) := by
  unfold cutD
  rw [fderiv_comp_smul]
  rfl

private theorem cutD_const_mul (i : Axis) (c : ℂ) {f : Space → ℂ} {ξ : Space}
    (h : DifferentiableAt ℝ f ξ) :
    cutD i (fun u => c * f u) ξ = c * cutD i f ξ := by
  rw [cutD_mul i (differentiableAt_const c) h, show cutD i (fun _ => c) ξ = 0 by rw [cutD_const]]
  simp

private theorem cutD₂_scale (i : Axis) (a : ℝ) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (ξ : Space) :
    cutD i (cutD i (fun u => f (a • u))) ξ = (a : ℂ)^2 * cutD i (cutD i f) (a • ξ) := by
  rw [show cutD i (fun u => f (a • u)) = fun u => (a : ℂ) * cutD i f (a • u)
      from funext (cutD_scale i a f)]
  have hd : DifferentiableAt ℝ (fun u : Space => cutD i f (a • u)) ξ :=
    (((cutD_smooth hf i).comp (contDiff_const.smul contDiff_id)).differentiable (by simp)) ξ
  rw [cutD_const_mul i (a : ℂ) hd, cutD_scale]
  ring

private theorem bumpC_scale_weighted {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ξ, ‖cutD i bumpC ξ‖ ≤ C ∧ ‖cutD i (cutD i bumpC) ξ‖ ≤ C)
    {a : ℝ} (ha : 0 < a) (i : Axis) (ξ : Space) :
    ‖ξ‖ * ‖cutD i (fun u => bumpC (a • u)) ξ‖ ≤ 2 * C ∧
      ‖ξ‖^2 * ‖cutD i (cutD i (fun u => bumpC (a • u))) ξ‖ ≤ 4 * C := by
  rw [cutD_scale, cutD₂_scale i a bumpC_smooth]
  have hh : ‖a • ξ‖ = a * ‖ξ‖ := by simp [norm_smul, abs_of_pos ha]
  by_cases hb : ‖a • ξ‖ ≤ 2
  · have hw : a * ‖ξ‖ ≤ 2 := hh ▸ hb
    have hsq : (a * ‖ξ‖)^2 ≤ 4 := by nlinarith [mul_nonneg ha.le (norm_nonneg ξ)]
    have h₁ := mul_le_mul hw (h i (a • ξ)).1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have h₂ := mul_le_mul hsq (h i (a • ξ)).2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      convert h₁ using 1
      ring
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      convert h₂ using 1
      ring
  · obtain ⟨h₁, h₂⟩ := cutD_eq_zero_of_eventual_const i 0 (bumpC_flat (lt_of_not_ge hb))
    simp [h₁, h₂, hC]

private theorem cutD_sub_const_left (i : Axis) (c : ℂ) {f : Space → ℂ} {ξ : Space}
    (h : DifferentiableAt ℝ f ξ) :
    cutD i (fun u => c - f u) ξ = -cutD i f ξ := by
  unfold cutD
  rw [fderiv_fun_sub (differentiableAt_const c) h, fderiv_const_apply]
  simp

private theorem cutD_neg (i : Axis) (f : Space → ℂ) (ξ : Space) :
    cutD i (fun u => -f u) ξ = -cutD i f ξ := by
  rw [cutD, fderiv_fun_neg]
  rfl

private theorem scaledBump_smooth (a : ℝ) : ContDiff ℝ ∞ (fun u => bumpC (a • u)) :=
  bumpC_smooth.comp (contDiff_const.smul contDiff_id)

private theorem bumpC_norms (ξ : Space) : ‖bumpC ξ‖ ≤ 1 ∧ ‖1 - bumpC ξ‖ ≤ 1 := by
  have h₀ : 0 ≤ cutoffBump ξ := cutoffBump.nonneg
  have h₁ : cutoffBump ξ ≤ 1 := cutoffBump.le_one
  unfold bumpC
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact ⟨h₁, by linarith⟩

private theorem norm_add3 {A B C : ℂ} :
    ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
  (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)

/-- Uniform zeroth-, first- and diagonal second-order bounds for the real
cutoffs already used in the annular approximants. -/
theorem annularCutoff_weighted_jets :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n i ξ,
      ‖annularCutoff n ξ‖ ≤ 1 ∧
      ‖ξ‖ * ‖cutD i (annularCutoff n) ξ‖ ≤ D ∧
      ‖ξ‖^2 * ‖cutD i (cutD i (annularCutoff n)) ξ‖ ≤ D := by
  obtain ⟨C, hC, hU⟩ := bumpC_uniform
  refine ⟨1 + 12 * C + 8 * C^2, by nlinarith, ?_⟩
  intro n i ξ
  let s := (n : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  let f := fun u : Space => bumpC (s⁻¹ • u)
  let g := fun u : Space => 1 - bumpC (s • u)
  have hf : ContDiff ℝ ∞ f := scaledBump_smooth s⁻¹
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub (scaledBump_smooth s)
  have hfg : annularCutoff n = fun u => f u * g u := by
    funext u
    simp [annularCutoff, f, g, bumpC, s, Complex.ofReal_sub, Complex.ofReal_mul]
  have ha : ‖f ξ‖ ≤ 1 := (bumpC_norms _).1
  have hb : ‖g ξ‖ ≤ 1 := (bumpC_norms _).2
  obtain ⟨ha₁, ha₂⟩ := bumpC_scale_weighted hC hU (inv_pos.mpr hs) i ξ
  have hg₁ : cutD i g = fun u => -cutD i (fun v => bumpC (s • v)) u := by
    funext u
    exact cutD_sub_const_left i 1 ((scaledBump_smooth s).differentiable (by simp) u)
  obtain ⟨hb₁, hb₂⟩ := bumpC_scale_weighted hC hU hs i ξ
  have hb₁' : ‖ξ‖ * ‖cutD i g ξ‖ ≤ 2 * C := by simpa [hg₁] using hb₁
  have hb₂' : ‖ξ‖^2 * ‖cutD i (cutD i g) ξ‖ ≤ 4 * C := by
    rw [hg₁, cutD_neg, norm_neg]
    exact hb₂
  rw [hfg]
  refine ⟨by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb, ?_, ?_⟩
  · rw [cutD_mul i (hf.differentiable (by simp) ξ) (hg.differentiable (by simp) ξ)]
    calc
      _ ≤ ‖ξ‖ * (‖cutD i f ξ * g ξ‖ + ‖f ξ * cutD i g ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = (‖ξ‖ * ‖cutD i f ξ‖) * ‖g ξ‖ + ‖f ξ‖ * (‖ξ‖ * ‖cutD i g ξ‖) := by
        simp only [norm_mul]
        ring
      _ ≤ (2 * C) * 1 + 1 * (2 * C) :=
        add_le_add (mul_le_mul ha₁ hb (norm_nonneg _) (by positivity))
          (mul_le_mul ha hb₁' (by positivity) (by norm_num))
      _ ≤ _ := by nlinarith [sq_nonneg C]
  · rw [cutD₂_mul i hf hg]
    calc
      _ ≤ ‖ξ‖^2 *
        (‖cutD i (cutD i f) ξ * g ξ‖ + ‖2 * cutD i f ξ * cutD i g ξ‖ +
          ‖f ξ * cutD i (cutD i g) ξ‖) :=
        mul_le_mul_of_nonneg_left norm_add3 (sq_nonneg _)
      _ = (‖ξ‖^2 * ‖cutD i (cutD i f) ξ‖) * ‖g ξ‖ +
        2 * ((‖ξ‖ * ‖cutD i f ξ‖) * (‖ξ‖ * ‖cutD i g ξ‖)) +
        ‖f ξ‖ * (‖ξ‖^2 * ‖cutD i (cutD i g) ξ‖) := by
          simp only [norm_mul, Complex.norm_two]
          ring
      _ ≤ (4 * C) * 1 + 2 * ((2 * C) * (2 * C)) + 1 * (4 * C) := by
        gcongr
      _ ≤ _ := by nlinarith

/-- Common pointwise bound on the weighted Cartesian jet before the final
half-power. The zeroth-order term controls both W and r² W. -/
def WeightedJet (W : Space → ℂ) (ξ : Space) (B : ℝ) : Prop :=
  ‖W ξ‖ ≤ B ∧ ‖ξ‖^2 * ‖W ξ‖ ≤ B ∧
    ∀ i, ‖ξ‖ * ‖cutD i W ξ‖ ≤ B ∧ ‖ξ‖^2 * ‖cutD i (cutD i W) ξ‖ ≤ B

private theorem cutD₂_mul_punctured (i : Axis) {m W : Space → ℂ}
    (hm : ContDiff ℝ ∞ m) (hW : ∀ u ≠ 0, ContDiffAt ℝ ∞ W u)
    {ξ : Space} (hξ : ξ ≠ 0) :
    cutD i (cutD i (fun u => m u * W u)) ξ =
      cutD i (cutD i m) ξ * W ξ + 2 * cutD i m ξ * cutD i W ξ +
        m ξ * cutD i (cutD i W) ξ := by
  obtain ⟨n, hn⟩ := (annularCutoff_eventually_one hξ).exists
  let Z : SMap := ft (truncateFourier W hW n).val
  have h : (fun u => Z u) =ᶠ[𝓝 ξ] W := by
    filter_upwards [hn] with u hu
    change ft (truncateFourier W hW n).val u = W u
    rw [ft_truncateFourier, hu, one_mul]
  have he : (fun u => m u * Z u) =ᶠ[𝓝 ξ] (fun u => m u * W u) := by
    filter_upwards [h] with u hu
    rw [hu]
  have a := (cutD_eventual i h).eq_of_nhds
  have b := (cutD_eventual i (cutD_eventual i h)).eq_of_nhds
  rw [← (cutD_eventual i (cutD_eventual i he)).eq_of_nhds]
  rw [cutD₂_mul i hm (Z.smooth ⊤), h.eq_of_nhds, a, b]

private theorem weightedJet_cut (D : ℝ) (hD : 1 ≤ D)
    (hc : ∀ n i ξ, ‖annularCutoff n ξ‖ ≤ 1 ∧
      ‖ξ‖ * ‖cutD i (annularCutoff n) ξ‖ ≤ D ∧
      ‖ξ‖^2 * ‖cutD i (cutD i (annularCutoff n)) ξ‖ ≤ D)
    {W : Space → ℂ} (hW : ∀ u ≠ 0, ContDiffAt ℝ ∞ W u)
    {ξ : Space} (hξ : ξ ≠ 0) {B : ℝ} (hB : WeightedJet W ξ B) (n : ℕ) :
    WeightedJet (fun u => annularCutoff n u * W u) ξ ((3 * D + 1) * B) := by
  let m := annularCutoff n
  let r := ‖ξ‖
  have hb : 0 ≤ B := (norm_nonneg _).trans hB.1
  have hb' : B ≤ (3 * D + 1) * B := by nlinarith
  have h₀ : ‖m ξ‖ ≤ 1 := (hc n x ξ).1
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · change ‖m ξ * W ξ‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₀).trans (hB.1.trans hb')
  · change r^2 * ‖m ξ * W ξ‖ ≤ _
    rw [norm_mul, mul_left_comm]
    exact (mul_le_of_le_one_left (by positivity) h₀).trans (hB.2.1.trans hb')
  · change r * ‖cutD i (fun u => m u * W u) ξ‖ ≤ _
    rw [cutD_mul i ((annularCutoff_smooth n).differentiable (by simp) ξ)
      ((hW ξ hξ).differentiableAt (by simp))]
    calc
      _ ≤ r * (‖cutD i m ξ * W ξ‖ + ‖m ξ * cutD i W ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = (r * ‖cutD i m ξ‖) * ‖W ξ‖ + ‖m ξ‖ * (r * ‖cutD i W ξ‖) := by
        simp only [norm_mul]
        ring
      _ ≤ D * B + 1 * B := by
        exact add_le_add (mul_le_mul (hc n i ξ).2.1 hB.1 (norm_nonneg _) (by linarith))
          (mul_le_mul h₀ (hB.2.2 i).1 (by positivity) (by norm_num))
      _ ≤ _ := by nlinarith
  · change r^2 * ‖cutD i (cutD i (fun u => m u * W u)) ξ‖ ≤ _
    rw [cutD₂_mul_punctured i (annularCutoff_smooth n) hW hξ]
    calc
      _ ≤ r^2 * (‖cutD i (cutD i m) ξ * W ξ‖ +
        ‖2 * cutD i m ξ * cutD i W ξ‖ + ‖m ξ * cutD i (cutD i W) ξ‖) :=
        mul_le_mul_of_nonneg_left norm_add3 (sq_nonneg _)
      _ = (r^2 * ‖cutD i (cutD i m) ξ‖) * ‖W ξ‖ +
        2 * ((r * ‖cutD i m ξ‖) * (r * ‖cutD i W ξ‖)) +
        ‖m ξ‖ * (r^2 * ‖cutD i (cutD i W) ξ‖) := by
        simp only [norm_mul, Complex.norm_two]
        ring
      _ ≤ D * B + 2 * (D * B) + 1 * B := by
        exact add_le_add
          (add_le_add (mul_le_mul (hc n i ξ).2.2 hB.1 (norm_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (hc n i ξ).2.1 (hB.2.2 i).1 (by positivity) (by linarith)) (by norm_num)))
          (mul_le_mul h₀ (hB.2.2 i).2 (by positivity) (by norm_num))
      _ = _ := by ring

private theorem norm_coord_le (i : Axis) (ξ : Space) : ‖coordCLM i ξ‖ ≤ ‖ξ‖ := by
  rw [coordCLM_apply, Complex.norm_real]
  exact PiLp.norm_apply_le ξ (index i)

private theorem metricExpr_weightedJet (R : ℝ) {W : Space → ℂ} {ξ : Space} {B : ℝ}
    (hB : WeightedJet W ξ B) :
    ‖metricExpr R W ξ‖ ≤
      ‖1 / (2 * (R : ℂ))‖ * (‖(R : ℂ)‖^2 * ‖scaleK‖^2 + 9) * B := by
  let r := ‖ξ‖
  have hsum (a b c : ℝ) (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a + b + c ≤ 3 * B := by
    linarith
  have hLap : r^2 *
      ‖cutD x (cutD x W) ξ + cutD y (cutD y W) ξ + cutD z (cutD z W) ξ‖ ≤ 3 * B := by
    refine (mul_le_mul_of_nonneg_left norm_add3 (sq_nonneg _)).trans ?_
    rw [mul_add, mul_add]
    exact hsum _ _ _ (hB.2.2 x).2 (hB.2.2 y).2 (hB.2.2 z).2
  have he (i : Axis) : ‖cutD i W ξ * coordCLM i ξ‖ ≤ B := by
    rw [norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right (norm_coord_le i ξ) (norm_nonneg _)).trans (hB.2.2 i).1
  have hEuler :
      ‖cutD x W ξ * coordCLM x ξ + cutD y W ξ * coordCLM y ξ +
        cutD z W ξ * coordCLM z ξ‖ ≤ 3 * B :=
    norm_add3.trans (hsum _ _ _ (he x) (he y) (he z))
  unfold metricExpr
  rw [norm_mul]
  calc
    _ ≤ ‖1 / (2 * (R : ℂ))‖ * (_ + _ + _) :=
      mul_le_mul_of_nonneg_left norm_add3 (norm_nonneg _)
    _ ≤ ‖1 / (2 * (R : ℂ))‖ *
        (‖(R : ℂ)‖^2 * ‖scaleK‖^2 * B + 3 * B + 2 * (3 * B)) := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ), Complex.norm_two]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply add_le_add (add_le_add _ hLap) (mul_le_mul_of_nonneg_left hEuler (by norm_num))
      calc
        _ = ‖(R : ℂ)‖^2 * ‖scaleK‖^2 * (r^2 * ‖W ξ‖) := by
          simp only [Complex.norm_real]
          ring
        _ ≤ _ := by
          simpa only [Complex.norm_real] using
            (mul_le_mul_of_nonneg_left hB.2.1 (show 0 ≤ ‖(R : ℂ)‖^2 * ‖scaleK‖^2 by positivity))
    _ = _ := by ring

private theorem direction_norm_le (ξ : Space) (i : Axis) :
    ‖unitDirection ξ i‖ ≤ 1 := by
  by_cases hz : ξ = 0
  · subst ξ
    simp [unitDirection]
  · rw [unitDirection, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ)]
    exact (div_le_one (norm_pos_iff.mpr hz)).2 (PiLp.norm_apply_le ξ (index i))

private theorem project_norm_le (n : Vec ℂ) (S : Tensor ℂ) {B : ℝ}
    (hn : ∀ i, ‖n i‖ ≤ 1) (hS : ∀ i j, ‖S i j‖ ≤ B) (i j : Axis) :
    ‖project n S i j‖ ≤ 28 * B := by
  have sumBound (f : Axis → ℂ) {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
      ‖sum3 f‖ ≤ 3 * C := by
    refine norm_add3.trans ?_
    linarith [h x, h y, h z]
  have hr (a : Axis) : ‖row S n a‖ ≤ 3 * B := by
    apply sumBound
    intro b
    rw [norm_mul, mul_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn b)).trans (hS a b)
  have hc (b : Axis) : ‖col S n b‖ ≤ 3 * B := by
    apply sumBound
    intro a
    rw [norm_mul, mul_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn a)).trans (hS a b)
  have ht : ‖tr S‖ ≤ 3 * B := sumBound _ (fun a => hS a a)
  have hs : ‖scalar S n‖ ≤ 9 * B := by
    calc
      _ ≤ 3 * (3 * B) := by
        apply sumBound
        intro a
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn a)).trans (hr a)
      _ = _ := by ring
  have hnn : ‖n i * n j‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hn i) (norm_nonneg _) (hn j)
  have hδ : ‖(delta i j : ℂ)‖ ≤ 1 := by by_cases he : i = j <;> simp [delta, he]
  have hdiff : ‖(delta i j : ℂ) - n i * n j‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  have hproj₁ : ‖n i * col S n j‖ ≤ 3 * B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans (hc j)
  have hproj₂ : ‖row S n i * n j‖ ≤ 3 * B := by
    rw [norm_mul, mul_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn j)).trans (hr i)
  have hproj₃ : ‖n i * n j * scalar S n‖ ≤ 9 * B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnn).trans hs
  have hproj₄ : ‖((delta i j : ℂ) - n i * n j) * (tr S - scalar S n) / 2‖ ≤ 12 * B := by
    rw [norm_div, norm_mul, Complex.norm_two]
    have hts : ‖tr S - scalar S n‖ ≤ 12 * B := (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul hdiff hts (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  unfold project
  have hA := norm_sub_le (S i j) (n i * col S n j)
  have hB := norm_sub_le (S i j - n i * col S n j) (row S n i * n j)
  have hC := norm_add_le (S i j - n i * col S n j - row S n i * n j)
    (n i * n j * scalar S n)
  have hD := norm_sub_le (S i j - n i * col S n j - row S n i * n j +
    n i * n j * scalar S n) (((delta i j : ℂ) - n i * n j) * (tr S - scalar S n) / 2)
  linarith [hS i j]

/-- Inner half-power and TT projection occurring in the actual operator. -/
def weightedProfile (F : Space → Tensor ℂ) (ξ : Space) : Tensor ℂ :=
  project (unitDirection ξ) (fun a b => powerSymbol (-1 / 2) ξ * F ξ a b)

private theorem weightedProfile_cut (F : Space → Tensor ℂ) (m : Space → ℂ) :
    weightedProfile (fun u a b => m u * F u a b) = fun u a b => m u * weightedProfile F u a b := by
  funext ξ i j
  unfold weightedProfile
  simp only [mul_left_comm (powerSymbol (-1 / 2) ξ) (m ξ)]
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

private theorem weightedProfile_smooth {F : Space → Tensor ℂ}
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    (a b : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => weightedProfile F u a b) ξ := by
  let T := fun u i j => powerSymbol (-1 / 2) u * F u i j
  have hT (i j : Axis) : ContDiffAt ℝ ∞ (fun u => T u i j) ξ :=
    (powerSymbol_smooth _ ξ hξ).mul (hF i j ξ hξ)
  have hn (i : Axis) := unitDirection_smoothAt ξ hξ i
  have hr (i : Axis) : ContDiffAt ℝ ∞ (fun u => row (T u) (unitDirection u) i) ξ := by
    simp only [row, dot, sum3]
    exact (((hT i x).mul (hn x)).add ((hT i y).mul (hn y))).add ((hT i z).mul (hn z))
  have hc (j : Axis) : ContDiffAt ℝ ∞ (fun u => col (T u) (unitDirection u) j) ξ := by
    simp only [col, dot, sum3]
    exact (((hT x j).mul (hn x)).add ((hT y j).mul (hn y))).add ((hT z j).mul (hn z))
  have hs : ContDiffAt ℝ ∞ (fun u => scalar (T u) (unitDirection u)) ξ := by
    simp only [scalar, dot, sum3]
    fun_prop
  have ht : ContDiffAt ℝ ∞ (fun u => tr (T u)) ξ := by
    simp only [tr, sum3]
    exact ((hT x x).add (hT y y)).add (hT z z)
  change ContDiffAt ℝ ∞ (fun u => project (unitDirection u) (T u) a b) ξ
  unfold project
  fun_prop

private theorem kFourierExpr_weightedJet (R : ℝ) (F : Space → Tensor ℂ) (ξ : Space) (i j : Axis)
    {B : ℝ} (h : ∀ a b, WeightedJet (fun u => weightedProfile F u a b) ξ B) :
    ‖kFourierExpr R F ξ i j‖ ≤
      ‖powerSymbol (-1 / 2) ξ‖ *
        (28 * (‖1 / (2 * (R : ℂ))‖ * (‖(R : ℂ)‖^2 * ‖scaleK‖^2 + 9) * B)) := by
  unfold kFourierExpr
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (project_norm_le _ _ (direction_norm_le ξ)
      (fun a b => metricExpr_weightedJet R (h a b)) i j) (norm_nonneg _)

theorem curvature_origin_null : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
  simpa only [mem_singleton_iff] using (countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)

/-- The real cutoff images converge as soon as the Cartesian weighted
jet of the projected inner half-power has an L² envelope after the
outer half-power. This derives the uncut image's L² membership and
the uniform majorant of the cutoff error, rather than assuming either. -/
theorem kCore_truncate_tendsto_of_weightedJet (R : ℝ) (hR : R ≠ 0)
    (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    (B : Space → ℝ)
    (hB : ∀ ξ ≠ 0, ∀ a b, WeightedJet (fun u => weightedProfile F u a b) ξ (B ξ))
    (hL : MemLp (fun ξ => ‖powerSymbol (-1 / 2) ξ‖ * B ξ) 2 volume)
    (i j : Axis) :
    ∃ h : MemLp (fun ξ => kFourierExpr R F ξ i j) 2 volume,
      Tendsto (fun n => intoL2 (ft (kCore R hR
        (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val)) atTop
        (𝓝 (h.toLp (fun ξ => kFourierExpr R F ξ i j))) := by
  obtain ⟨D, hD, hc⟩ := annularCutoff_weighted_jets
  let C := 28 * (‖1 / (2 * (R : ℂ))‖ * (‖(R : ℂ)‖^2 * ‖scaleK‖^2 + 9))
  let L := fun ξ => ‖powerSymbol (-1 / 2) ξ‖ * B ξ
  let G := fun n => ft (kCore R hR
    (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val
  let Y := fun ξ => kFourierExpr R F ξ i j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hY {ξ : Space} (hξ : ξ ≠ 0) : ‖Y ξ‖ ≤ C * L ξ := by
    convert kFourierExpr_weightedJet R F ξ i j (hB ξ hξ) using 1
    dsimp [L, C]
    ring
  have hG (n : ℕ) {ξ : Space} (hξ : ξ ≠ 0) :
      ‖G n ξ‖ ≤ (C * (3 * D + 1)) * L ξ := by
    dsimp only [G]
    rw [ft_kCore_expr]
    simp only [ft_truncateFourier]
    have hjet (a b : Axis) :
        WeightedJet (fun u => weightedProfile (fun v c d => annularCutoff n v * F v c d) u a b)
          ξ ((3 * D + 1) * B ξ) := by
      rw [weightedProfile_cut]
      exact weightedJet_cut D hD hc
        (fun u hu => weightedProfile_smooth hF a b hu) hξ (hB ξ hξ a b) n
    convert kFourierExpr_weightedJet R _ ξ i j hjet using 1
    dsimp [L, C]
    ring
  have hm : AEStronglyMeasurable Y volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ξ => G n ξ)
      (fun n => (G n).continuous.aestronglyMeasurable)
    filter_upwards [curvature_origin_null] with ξ hξ
    exact tendsto_nhds_of_eventually_eq (kCore_truncate_eventually_eq R hR F hF hξ i j)
  have hYlp : MemLp Y 2 volume := (hL.const_mul C).mono' hm (curvature_origin_null.mono fun _ => hY)
  refine ⟨hYlp, ?_⟩
  let E := fun ξ => ((C * (3 * D + 1) + C) * L ξ : ℝ)
  have hE : MemLp E 2 volume := hL.const_mul _
  let Ec : Space → ℂ := fun ξ => (E ξ : ℂ)
  have hEc : MemLp Ec 2 volume := Complex.ofRealCLM.comp_memLp' hE
  apply kCore_truncate_tendsto_L2 R hR F hF i j hYlp Ec hEc
  intro n
  filter_upwards [curvature_origin_null] with ξ hξ
  change ‖G n ξ - Y ξ‖ ≤ ‖(E ξ : ℂ)‖
  rw [Complex.norm_real]
  calc
    _ ≤ ‖G n ξ‖ + ‖Y ξ‖ := norm_sub_le _ _
    _ ≤ (C * (3 * D + 1)) * L ξ + C * L ξ := add_le_add (hG n hξ) (hY hξ)
    _ = E ξ := by dsimp [E]; ring
    _ ≤ _ := Real.le_norm_self _

def fourierDecay (ξ : Space) : ℝ := 1 / (1 + ‖ξ‖)^2

theorem fourierDecay_L2 : MemLp fourierDecay 2 (volume : Measure Space) := by
  have hdim : (Module.finrank ℝ Space : ℝ) < 4 := by
    norm_num [Space, finrank_euclideanSpace_fin]
  have h := integrable_one_add_norm (μ := (volume : Measure Space)) hdim
  have hm : Continuous fourierDecay := by
    unfold fourierDecay
    exact continuous_const.div ((continuous_const.add continuous_norm).pow 2) (fun u => by positivity)
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (p := 2) (by norm_num) (by norm_num)).mp
  convert h using 1
  ext u
  have h₀ : 0 ≤ 1 + ‖u‖ := by positivity
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_neg h₀, Real.rpow_ofNat]
  unfold fourierDecay
  rw [Real.norm_of_nonneg (by positivity), one_div, inv_pow, ← pow_mul]

theorem halfPower_norm_sqrt {ξ : Space} (hξ : ξ ≠ 0) :
    ‖powerSymbol (-1 / 2) ξ‖ * Real.sqrt ‖ξ‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hp := kNorm_pos hξ
  rw [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow,
    kNorm, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hξ),
    Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi)]

private theorem weightedJet_mono {W : Space → ℂ} {ξ : Space} {a b : ℝ}
    (h : WeightedJet W ξ a) (hab : a ≤ b) : WeightedJet W ξ b :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun i => ⟨(h.2.2 i).1.trans hab, (h.2.2 i).2.trans hab⟩⟩

/-- Sufficient endpoint rates: an O(r) weighted Cartesian jet at zero
and O(r⁻²) at infinity, before the outer half-power. These imply
componentwise L² graph-image convergence on the actual cutoff sequence,
with no given L² bound on the operator images. -/
theorem kCore_truncate_tendsto_of_rates (R : ℝ) (hR : R ≠ 0)
    (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    {A : ℝ} (hA : 0 ≤ A)
    (hNear : ∀ ξ ≠ 0, ‖ξ‖ ≤ 1 → ∀ a b,
      WeightedJet (fun u => weightedProfile F u a b) ξ (A * ‖ξ‖))
    (hFar : ∀ ξ : Space, 1 ≤ ‖ξ‖ → ∀ a b,
      WeightedJet (fun u => weightedProfile F u a b) ξ (A / ‖ξ‖^2))
    (i j : Axis) :
    ∃ h : MemLp (fun ξ => kFourierExpr R F ξ i j) 2 volume,
      Tendsto (fun n => intoL2 (ft (kCore R hR
        (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val)) atTop
        (𝓝 (h.toLp (fun ξ => kFourierExpr R F ξ i j))) := by
  let B := fun ξ : Space => 4 * A * Real.sqrt ‖ξ‖ * fourierDecay ξ
  apply kCore_truncate_tendsto_of_weightedJet R hR F hF B _ _ i j
  · intro ξ hξ a b
    let r := ‖ξ‖
    have hr : 0 < r := norm_pos_iff.mpr hξ
    have hd : 0 < (1 + r)^2 := by positivity
    have hsr := Real.sq_sqrt hr.le
    by_cases h : r ≤ 1
    · apply weightedJet_mono (hNear ξ hξ h a b)
      have hsq : (1 + r)^2 ≤ 4 := by nlinarith
      have hs₁ : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt h
      have hrs : r ≤ Real.sqrt r := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg r) (sub_nonneg.mpr hs₁)]
      change A * r ≤ 4 * A * Real.sqrt r * (1 / (1 + r)^2)
      rw [← div_eq_mul_one_div, le_div_iff₀ hd]
      calc
        _ ≤ (A * r) * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hrs hA
          linarith
    · have h' : 1 ≤ r := le_of_not_ge h
      have hs₁ : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt h'
      have hs₂ : (1 + r)^2 ≤ 4 * r^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 3*r+1 by positivity)]
      apply weightedJet_mono (hFar ξ h' a b)
      change A / r^2 ≤ 4 * A * Real.sqrt r * (1 / (1 + r)^2)
      rw [← div_eq_mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hr) hd]
      calc
        _ ≤ A * (4 * r^2) := mul_le_mul_of_nonneg_left hs₂ hA
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 4 * A * r^2 by positivity)
          nlinarith
  · have he : (fun ξ => ‖powerSymbol (-1 / 2) ξ‖ * B ξ) =ᵐ[volume]
        (fun ξ => (4 * A * (Real.sqrt (2 * Real.pi))⁻¹) * fourierDecay ξ) := by
      filter_upwards [curvature_origin_null] with ξ hξ
      change ‖powerSymbol (-1 / 2) ξ‖ * (4 * A * Real.sqrt ‖ξ‖ * fourierDecay ξ) = _
      rw [show ‖powerSymbol (-1 / 2) ξ‖ * (4 * A * Real.sqrt ‖ξ‖ * fourierDecay ξ) =
          (4 * A * (‖powerSymbol (-1 / 2) ξ‖ * Real.sqrt ‖ξ‖)) * fourierDecay ξ by ring,
        halfPower_norm_sqrt hξ]
    exact (fourierDecay_L2.const_mul _).ae_eq he.symm

instance instFintypeFourierAxis : Fintype Axis :=
  Fintype.ofList [.x, .y, .z] (by intro i; cases i <;> simp)

/-- The finite Hilbert direct sum of the nine Fourier components. -/
abbrev FourierTensorL2 :=
  PiLp 2 (fun _ : Axis => PiLp 2 (fun _ : Axis => Lp ℂ 2 (volume : Measure Space)))

/-- Fourier embedding of the actual annular Schwartz tensor. -/
def coreFourierL2 (T : CoreTensor) : FourierTensorL2 :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => intoL2 (ft (T i j).val)))

private theorem tensorL2_tendsto {v : ℕ → Axis → Axis → Lp ℂ 2 (volume : Measure Space)}
    {w : Axis → Axis → Lp ℂ 2 (volume : Measure Space)}
    (h : ∀ i j, Tendsto (fun k => v k i j) atTop (𝓝 (w i j))) :
    Tendsto (fun k => WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => v k i j)) : ℕ → FourierTensorL2)
      atTop (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => w i j)))) := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (h i))

/-- Both entries of the graph approximants converge in the finite
Fourier Hilbert sum. The limiting image is the Cartesian expression,
not an asserted identification with the conformal generator. -/
theorem kCore_graph_approx_of_rates (R : ℝ) (hR : R ≠ 0) (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    (hInput : ∀ i j, MemLp (fun ξ => F ξ i j) 2 volume)
    (hSym : ∀ ξ i j, F ξ i j = F ξ j i)
    (hTT : ∀ ξ i j, project (unitDirection ξ) (F ξ) i j = F ξ i j)
    {A : ℝ} (hA : 0 ≤ A)
    (hNear : ∀ ξ ≠ 0, ‖ξ‖ ≤ 1 → ∀ a b,
      WeightedJet (fun u => weightedProfile F u a b) ξ (A * ‖ξ‖))
    (hFar : ∀ ξ : Space, 1 ≤ ‖ξ‖ → ∀ a b,
      WeightedJet (fun u => weightedProfile F u a b) ξ (A / ‖ξ‖^2)) :
    ∃ (T : ℕ → CoreTensor) (hY : ∀ i j, MemLp (fun ξ => kFourierExpr R F ξ i j) 2 volume),
      (∀ n, TT (pack (T n)).val) ∧
      Tendsto (fun n => (coreFourierL2 (T n), coreFourierL2 (kCore R hR (T n)))) atTop
        (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hInput i j).toLp (fun ξ => F ξ i j))),
          WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hY i j).toLp (fun ξ => kFourierExpr R F ξ i j))))) := by
  let T : ℕ → CoreTensor := fun n i j => truncateFourier (fun ξ => F ξ i j) (hF i j) n
  choose hY hLim using fun i j => kCore_truncate_tendsto_of_rates R hR F hF hA hNear hFar i j
  refine ⟨T, hY, truncateFourier_TT F hF hSym hTT, ?_⟩
  exact (tensorL2_tendsto (fun i j =>
      truncateFourier_tendsto_L2 (fun ξ => F ξ i j) (hF i j) (hInput i j))).prodMk_nhds
    (tensorL2_tendsto hLim)

#print axioms annularCutoff_weighted_jets
#print axioms weightedJet_cut
#print axioms metricExpr_weightedJet
#print axioms kCore_truncate_tendsto_of_weightedJet
#print axioms kCore_truncate_tendsto_of_rates
#print axioms kCore_graph_approx_of_rates

end Graviton.SchwartzFourier
