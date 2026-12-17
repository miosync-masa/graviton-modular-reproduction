import RadialEndpoint

/-! The infinity-side energy estimate. On [b,c] use the explicit cutoff
χ(x) = (1-b/x)(1-x/c)/x. Its derivative is uniformly bounded, while
χ(x) ≥ 1/(4x) on [2b,c/2]. This gives a uniform family of finite-interval
bounds and then genuine weighted square-integrability on the tail. -/
noncomputable section

open Set MeasureTheory Filter
open scoped Topology Interval

namespace Graviton.Radial

private def chi (b c x : ℝ) : ℝ := (1 - b / x) * (1 - x / c) / x

private theorem chi_derivative (b c : ℝ) {x : ℝ} (hx : 0 < x) (hc : 0 < c) :
    HasDerivAt (chi b c) (-(1 + b / c) / x^2 + 2 * b / x^3) x := by
  have hd := (((hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_const x b).div (hasDerivAt_id x) hx.ne')).fun_mul
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const c))).div
        (hasDerivAt_id x) hx.ne'
  have hd' : HasDerivAt (chi b c) _ x := hd
  convert hd' using 1
  simp only [id_eq, Pi.sub_apply, Pi.div_apply]
  field_simp [hc.ne', hx.ne']
  ring

private theorem chi_nonneg_and_le {b c x : ℝ} (hb : 0 < b) (hx : x ∈ Icc b c) :
    0 ≤ chi b c x ∧ chi b c x ≤ 1 / x := by
  have hp : 0 < x := hb.trans_le hx.1
  have hc : 0 < c := hp.trans_le hx.2
  have ha₀ : 0 ≤ 1 - b / x := sub_nonneg.mpr ((div_le_one hp).mpr hx.1)
  have ha₁ : 1 - b / x ≤ 1 := sub_le_self _ (div_nonneg hb.le hp.le)
  have hb₀ : 0 ≤ 1 - x / c := sub_nonneg.mpr ((div_le_one hc).mpr hx.2)
  have hb₁ : 1 - x / c ≤ 1 := sub_le_self _ (div_nonneg hp.le hc.le)
  exact ⟨div_nonneg (mul_nonneg ha₀ hb₀) hp.le,
    div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul ha₁ hb₁ hb₀ zero_le_one) hp.le⟩

private theorem chi_deriv_abs_le {b c x : ℝ} (hb : 1 ≤ b) (hx : x ∈ Icc b c) :
    |deriv (chi b c) x| ≤ 4 := by
  have hx1 := hb.trans hx.1
  have hp : 0 < x := zero_lt_one.trans_le hx1
  have hc : 0 < c := hp.trans_le hx.2
  have hbp : 0 ≤ b := zero_le_one.trans hb
  have he : -(1 + b / c) / x^2 + 2 * b / x^3 =
      (-(1 + b / c) + 2 * (b / x)) / x^2 := by
    field_simp [hp.ne', hc.ne']
  have hbx : 0 ≤ b / x := div_nonneg hbp hp.le
  have hbc : 0 ≤ b / c := div_nonneg hbp hc.le
  have hbx' := (div_le_one hp).mpr hx.1
  have hbc' := (div_le_one hc).mpr (hx.1.trans hx.2)
  rw [(chi_derivative b c hp hc).deriv, he, abs_div, abs_of_nonneg (sq_nonneg x)]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x - 1)]

private theorem chi_lower_middle {b c x : ℝ} (hb : 0 < b) (hx : x ∈ Icc (2*b) (c/2)) :
    1 / (4*x) ≤ chi b c x := by
  have hp : 0 < x := (mul_pos (by norm_num : (0:ℝ) < 2) hb).trans_le hx.1
  have hc : 0 < c := by linarith [hx.2]
  have h₁ : (1/2 : ℝ) ≤ 1 - b / x := by
    have hh : b / x ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [hx.1])
    linarith
  have h₂ : (1/2 : ℝ) ≤ 1 - x / c := by
    have hh : x / c ≤ 1/2 := (div_le_iff₀ hc).mpr (by linarith [hx.2])
    linarith
  have hh := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith)
  calc
    _ = ((1/2 : ℝ) * (1/2)) / x := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hh hp.le

private theorem chi_potential_bound {V : ℝ → ℝ} {C b c x : ℝ} (hC : 0 ≤ C)
    (hb : 1 ≤ b) (hx : x ∈ Icc b c) (hV : -(C * (1 + x^2)) ≤ V x) :
    -(V x) * chi b c x ^ 2 ≤ 2 * C := by
  have hx1 := hb.trans hx.1
  have hp : 0 < x := zero_lt_one.trans_le hx1
  have hχ := chi_nonneg_and_le (zero_lt_one.trans_le hb) hx
  have hs : chi b c x ^ 2 ≤ (1 / x)^2 := (sq_le_sq₀ hχ.1 (by positivity)).2 hχ.2
  have ha : (1 / x)^2 * (1 + x^2) ≤ 2 := by
    field_simp [hp.ne']
    nlinarith [sq_nonneg (x - 1)]
  calc
    _ ≤ (C * (1 + x^2)) * chi b c x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (C * (1 + x^2)) * (1 / x)^2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C * ((1 / x)^2 * (1 + x^2)) := by ring
    _ ≤ _ := by simpa only [mul_comm C 2] using mul_le_mul_of_nonneg_left ha hC

/-- The finite-interval estimate, with a constant independent of the right endpoint. -/
theorem cutoff_energy_bound {V y : ℝ → ℝ} {C a b c : ℝ} (hy : RightSolution V y a)
    (hab : a < b) (hb : 1 ≤ b) (hbc : b ≤ c) (hC : 0 ≤ C)
    (hV : ContinuousOn V (Icc b c)) (hVb : ∀ x ∈ Icc b c, -(C * (1 + x^2)) ≤ V x) :
    (∫ x in b..c, (chi b c x * deriv y x)^2) ≤ (64 + 4*C) * ∫ x in b..c, y x^2 := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hcp : 0 < c := hbp.trans_le hbc
  let χ := chi b c
  have hχ (x : ℝ) (hx : x ∈ Icc b c) : DifferentiableAt ℝ χ x :=
    (chi_derivative b c (hbp.trans_le hx.1) hcp).differentiableAt
  have hχ' : ContinuousOn (deriv χ) (Icc b c) := by
    have hd : ContinuousOn (fun x : ℝ => -(1 + b / c) / x^2 + 2*b / x^3) (Icc b c) :=
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun x hx => pow_ne_zero _ (hbp.trans_le hx.1).ne')).add
      (continuousOn_const.div (continuous_id.pow 3).continuousOn
        (fun x hx => pow_ne_zero _ (hbp.trans_le hx.1).ne'))
    exact hd.congr (fun x hx => (chi_derivative b c (hbp.trans_le hx.1) hcp).deriv)
  have hχb : χ b = 0 := by simp [χ, chi, hbp.ne']
  have hχc : χ c = 0 := by simp [χ, chi, hcp.ne']
  let A := fun x => (deriv χ x * y x + χ x * deriv y x)^2 + V x * (χ x * y x)^2
  let B := fun x => (deriv χ x * y x)^2
  let Y := fun x => y x ^ 2
  let J := fun x => (χ x * deriv y x)^2
  have hyc : ContinuousOn y (Icc b c) := fun x hx =>
    (hy.diff x (hab.trans_le hx.1)).continuousAt.continuousWithinAt
  have hyd : ContinuousOn (deriv y) (Icc b c) := fun x hx =>
    (hy.diff_deriv x (hab.trans_le hx.1)).continuousAt.continuousWithinAt
  have hχc' : ContinuousOn χ (Icc b c) := fun x hx => (hχ x hx).continuousAt.continuousWithinAt
  have hAi : IntervalIntegrable A volume b c :=
    ((((hχ'.mul hyc).add (hχc'.mul hyd)).pow 2).add (hV.mul ((hχc'.mul hyc).pow 2))).intervalIntegrable_of_Icc hbc
  have hBi : IntervalIntegrable B volume b c := ((hχ'.mul hyc).pow 2).intervalIntegrable_of_Icc hbc
  have hYi : IntervalIntegrable Y volume b c := (hyc.pow 2).intervalIntegrable_of_Icc hbc
  have hJi : IntervalIntegrable J volume b c := ((hχc'.mul hyd).pow 2).intervalIntegrable_of_Icc hbc
  have hE : (∫ x in b..c, A x) = ∫ x in b..c, B x :=
    cutoff_energy_identity hy hab hbc hV hχ hχ' hχb hχc
  have hB_le : (∫ x in b..c, B x) ≤ 16 * ∫ x in b..c, Y x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hbc hBi (hYi.const_mul 16)
    intro x hx
    have hχabs := chi_deriv_abs_le hb hx
    have hχsq : deriv χ x ^ 2 ≤ 16 := by
      have hχabs' : |deriv χ x| ≤ |(4 : ℝ)| := by simpa [χ] using hχabs
      have h := (sq_le_sq).2 hχabs'
      norm_num at h
      exact h
    dsimp only [B, Y]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hχsq (sq_nonneg _)
  have hJ_le : (∫ x in b..c, J x) ≤ ∫ x in b..c, 2 * A x + 2 * B x + (4*C) * Y x := by
    apply intervalIntegral.integral_mono_on hbc hJi (((hAi.const_mul 2).add (hBi.const_mul 2)).add (hYi.const_mul (4*C)))
    intro x hx
    have hp := mul_le_mul_of_nonneg_right (chi_potential_bound hC hb hx (hVb x hx)) (sq_nonneg (y x))
    change -(V x) * χ x ^ 2 * y x^2 ≤ _ at hp
    dsimp only [J, A, B, Y]
    nlinarith [sq_nonneg (χ x * deriv y x + 2 * (deriv χ x * y x))]
  rw [intervalIntegral.integral_add ((hAi.const_mul 2).add (hBi.const_mul 2)) (hYi.const_mul (4*C)),
    intervalIntegral.integral_add (hAi.const_mul 2) (hBi.const_mul 2)] at hJ_le
  simp only [intervalIntegral.integral_const_mul] at hJ_le
  rw [hE] at hJ_le
  change (∫ x in b..c, J x) ≤ (64 + 4 * C) * ∫ x in b..c, Y x
  nlinarith

/-- Any L² zero-energy solution has weighted derivative energy on a tail.
The proof takes an exhausting family of finite intervals. -/
theorem weighted_derivative_integrable {V y : ℝ → ℝ} {C a b : ℝ} (hy : RightSolution V y a)
    (hab : a < b) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hV : ContinuousOn V (Ioi a)) (hVb : ∀ x > a, -(C * (1 + x^2)) ≤ V x)
    (hy₂ : IntegrableOn (fun x => y x ^ 2) (Ioi a)) :
    IntegrableOn (fun x => (deriv y x / x)^2) (Ioi (2*b)) := by
  let K : ℝ := (16 * (64 + 4*C)) * ∫ x in Ioi a, y x^2
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hab' : a < 2*b := by linarith
  have hc (d : ℝ) : ContinuousOn (fun x => (deriv y x / x)^2) (Icc (2*b) d) := by
    have hd : ContinuousOn (deriv y) (Icc (2*b) d) := fun x hx =>
      (hy.diff_deriv x (hab'.trans_le hx.1)).continuousAt.continuousWithinAt
    exact (hd.div continuous_id.continuousOn (fun x hx => (show 0 < x by linarith [hx.1]).ne')).pow 2
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun d : ℝ => d) K (2*b)
    (fun d => (hc d).integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id
  filter_upwards [eventually_ge_atTop (2*b)] with d hd
  let c := 2*d
  have hbc : b ≤ c := by dsimp [c]; linarith
  have hdc : d ≤ c := by dsimp [c]; linarith
  have hi : Icc b c ⊆ Ioi a := fun _ hx => hab.trans_le hx.1
  let J := fun x => (chi b c x * deriv y x)^2
  have hJi : IntervalIntegrable J volume b c := by
    have hyc : ContinuousOn (deriv y) (Icc b c) := fun x hx =>
      (hy.diff_deriv x (hab.trans_le hx.1)).continuousAt.continuousWithinAt
    have hχ : ContinuousOn (chi b c) (Icc b c) := fun x hx =>
      (chi_derivative b c (hbp.trans_le hx.1) (hbp.trans_le hbc)).continuousAt.continuousWithinAt
    exact ((hχ.mul hyc).pow 2).intervalIntegrable_of_Icc hbc
  have hJm : (∫ x in (2*b)..d, J x) ≤ ∫ x in b..c, J x :=
    intervalIntegral.integral_mono_interval (by linarith) hd hdc
      (ae_of_all _ (fun x => sq_nonneg _)) hJi
  have hW : (∫ x in (2*b)..d, (deriv y x / x)^2) ≤ ∫ x in (2*b)..d, 16 * J x := by
    apply intervalIntegral.integral_mono_on hd ((hc d).intervalIntegrable_of_Icc hd)
    · exact (hJi.mono_set (by rw [uIcc_of_le hd, uIcc_of_le hbc]; exact Icc_subset_Icc (by linarith) hdc)).const_mul 16
    · intro x hx
      have hx' : x ∈ Icc (2*b) (c/2) := ⟨hx.1, by dsimp [c]; linarith [hx.2]⟩
      have hl := chi_lower_middle hbp hx'
      have hxp : 0 < x := by linarith [hx.1]
      have hχ : 0 ≤ chi b c x := (chi_nonneg_and_le hbp ⟨by linarith [hx.1], hx.2.trans hdc⟩).1
      have hm : 1 / x ≤ 4 * chi b c x := by
        have he : 1 / (4*x) = (1 / x) / 4 := by ring
        rw [he] at hl
        linarith
      have hsq := (sq_le_sq₀ (div_nonneg zero_le_one hxp.le)
        (mul_nonneg (by norm_num) hχ)).2 hm
      have hprod := mul_le_mul_of_nonneg_right hsq (sq_nonneg (deriv y x))
      dsimp only [J]
      rw [div_eq_mul_inv]
      simp only [mul_pow, one_div] at hprod ⊢
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hW
  have he := cutoff_energy_bound hy hab hb hbc hC (hV.mono hi) (fun x hx => hVb x (hi hx))
  have hY := setIntegral_mono_set hy₂ (ae_of_all _ (fun x => sq_nonneg (y x)))
    ((show Ioc b c ⊆ Ioi a from fun _ hx => hab.trans hx.1).eventuallyLE)
  rw [← intervalIntegral.integral_of_le hbc] at hY
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  dsimp only [K]
  have hu := mul_le_mul_of_nonneg_left hY (show 0 ≤ 64 + 4*C by positivity)
  have hf := hJm.trans (he.trans hu)
  rw [mul_assoc]
  exact hW.trans (mul_le_mul_of_nonneg_left hf (by norm_num))

/-- Two L² solutions cannot have a nonzero Wronskian at the infinity endpoint.
The extra weighted-derivative hypotheses of the earlier bridge are now proved. -/
theorem right_wronskian_eq_zero {V u v : ℝ → ℝ} {C a : ℝ}
    (hC : 0 ≤ C) (hV : ContinuousOn V (Ioi a)) (hVb : ∀ x > a, -(C * (1 + x^2)) ≤ V x)
    (hu : RightSolution V u a) (hv : RightSolution V v a)
    (hu₂ : IntegrableOn (fun x => u x^2) (Ioi a)) (hv₂ : IntegrableOn (fun x => v x^2) (Ioi a))
    {x : ℝ} (hx : a < x) : solutionWronskian u v x = 0 := by
  let b := max 1 (a+1)
  have hb : 1 ≤ b := le_max_left _ _
  have hab : a < b := (lt_add_one a).trans_le (le_max_right _ _)
  have hab' : a < 2*b := by linarith
  have hb' : 0 < 2*b := by linarith
  have hd_u := weighted_derivative_integrable hu hab hb hC hV hVb hu₂
  have hd_v := weighted_derivative_integrable hv hab hb hC hV hVb hv₂
  have hsub : Ioi (2*b) ⊆ Ioi a := fun _ h => hab'.trans h
  have hu' : RightSolution V u (2*b) :=
    ⟨fun z hz => hu.diff z (hab'.trans hz), fun z hz => hu.diff_deriv z (hab'.trans hz),
     fun z hz => hu.equation z (hab'.trans hz)⟩
  have hv' : RightSolution V v (2*b) :=
    ⟨fun z hz => hv.diff z (hab'.trans hz), fun z hz => hv.diff_deriv z (hab'.trans hz),
     fun z hz => hv.equation z (hab'.trans hz)⟩
  have hy : 2*b < 2*b + 1 := lt_add_one _
  rw [solutionWronskian_constant hu hv hx (hab'.trans hy)]
  exact wronskian_eq_zero_of_weighted_energy hb' hu' hv' (hu₂.mono_set hsub) (hv₂.mono_set hsub)
    hd_u hd_v hy

/-- Infinity-side specialization to the exact sector potential of Proposition 6.2. -/
theorem sector_right_wronskian (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {a : ℝ} (ha : 0 < a)
    {u v : ℝ → ℝ}
    (hu : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) u a)
    (hv : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) v a)
    (hu₂ : IntegrableOn (fun x => u x^2) (Ioi a))
    (hv₂ : IntegrableOn (fun x => v x^2) (Ioi a))
    {x : ℝ} (hx : a < x) : solutionWronskian u v x = 0 := by
  have hV : ContinuousOn (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) (Ioi a) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun z hz => pow_ne_zero _ (ha.trans hz).ne')).sub
    (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
  refine right_wronskian_eq_zero (show 0 ≤ 4*R^2 by positivity) hV ?_ hu hv hu₂ hv₂ hx
  intro z _
  simpa only [neg_mul] using potential_quadratic_lower R ℓ z hℓ

/-- Every nondegenerate real fundamental pair contains a non-L² solution.
Existence of such a pair and the abstract operator criterion are separate. -/
theorem sector_right_pair_not_both_L2 (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {a : ℝ} (ha : 0 < a)
    {u v : ℝ → ℝ}
    (hu : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) u a)
    (hv : RightSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) v a)
    {x : ℝ} (hx : a < x) (hw : solutionWronskian u v x ≠ 0) :
    ¬ (IntegrableOn (fun z => u z^2) (Ioi a) ∧ IntegrableOn (fun z => v z^2) (Ioi a)) :=
  fun h => hw (sector_right_wronskian R ℓ hℓ ha hu hv h.1 h.2 hx)

#print axioms cutoff_energy_bound
#print axioms weighted_derivative_integrable
#print axioms right_wronskian_eq_zero
#print axioms sector_right_pair_not_both_L2

end Graviton.Radial
