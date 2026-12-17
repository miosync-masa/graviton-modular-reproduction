import RadialLiouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Compact

/-! A comparison proof at the singular endpoint of Proposition 6.2.
The endpoint IVP is explicit: if it has a solution down to zero, the solution
is not square-integrable there. No Weyl theorem is embedded as an axiom. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Graviton.Radial

/-- A real zero-energy solution of −y″ + Vy = 0 towards the left endpoint. -/
structure LeftSolution (V y : ℝ → ℝ) (b : ℝ) : Prop where
  diff : ∀ x ∈ Ioc 0 b, DifferentiableAt ℝ y x
  diff_deriv : ∀ x ∈ Ioc 0 b, DifferentiableAt ℝ (deriv y) x
  equation : ∀ x ∈ Ioo 0 b, deriv (deriv y) x = V x * y x

private theorem continuous_clip {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun t => f (max a (min b t))) := by
  have hc : Continuous (fun t : ℝ => max a (min b t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hf.comp_continuous hc (fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)

private theorem positive_to_left {V y : ℝ → ℝ} {b : ℝ} (hy : LeftSolution V y b)
    (hV : ∀ x ∈ Ioo 0 b, 0 ≤ V x) (hyb : 0 < y b) (hdyb : deriv y b ≤ 0) :
    ∀ a ∈ Ioc 0 b, 0 < y a := by
  intro a ha
  by_contra! hya
  let Z := {x ∈ Icc a b | y x ≤ 0}
  have hc : ContinuousOn y (Icc a b) :=
    fun t ht => (hy.diff t ⟨lt_of_lt_of_le ha.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt
  have hz : IsCompact Z := by
    have he : Z = Icc a b ∩ {t | y (max a (min b t)) ≤ 0} := by
      ext t
      constructor
      · rintro ⟨ht, hy'⟩
        exact ⟨ht, by simpa only [mem_setOf_eq, min_eq_right ht.2, max_eq_right ht.1] using hy'⟩
      · rintro ⟨ht, hy'⟩
        exact ⟨ht, by simpa only [mem_setOf_eq, min_eq_right ht.2, max_eq_right ht.1] using hy'⟩
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_le (continuous_clip ha.2 hc) continuous_const)
  obtain ⟨c, hcmax⟩ := hz.exists_isGreatest ⟨a, ⟨left_mem_Icc.mpr ha.2, hya⟩⟩
  have hca : a ≤ c := hcmax.1.1.1
  have hcb : c ≤ b := hcmax.1.1.2
  have hcp : 0 < c := ha.1.trans_le hca
  have hc_nonpos : y c ≤ 0 := hcmax.1.2
  have hpos (x : ℝ) (hx : x ∈ Ioc c b) : 0 < y x := by
    by_contra! h
    exact hx.1.not_ge (hcmax.2 (show x ∈ Z from ⟨⟨hca.trans hx.1.le, hx.2⟩, h⟩))
  have hmono : MonotoneOn (deriv y) (Icc c b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc c b)
    · intro x hx
      exact (hy.diff_deriv x ⟨hcp.trans_le hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hy.diff_deriv x ⟨hcp.trans hx.1, hx.2.le⟩).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [hy.equation x ⟨hcp.trans hx.1, hx.2⟩]
      exact mul_nonneg (hV x ⟨hcp.trans hx.1, hx.2⟩) (hpos x ⟨hx.1, hx.2.le⟩).le
  have hanti : AntitoneOn y (Icc c b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc c b)
    · intro x hx
      exact (hy.diff x ⟨hcp.trans_le hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hy.diff x ⟨hcp.trans hx.1, hx.2.le⟩).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hmono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr hcb) hx.2.le).trans hdyb
  have hcy := hanti (left_mem_Icc.mpr hcb) (right_mem_Icc.mpr hcb) hcb
  linarith

/-- Euler comparator, with the critical non-L² exponent. -/
def criticalProfile (x : ℝ) : ℝ := x ^ (-1 / 2 : ℝ)

private theorem critical_pos {x : ℝ} (hx : 0 < x) : 0 < criticalProfile x :=
  Real.rpow_pos_of_pos hx _

private theorem critical_diff {x : ℝ} (hx : 0 < x) :
    HasDerivAt criticalProfile ((-1 / 2) * x ^ (-1 / 2 - 1 : ℝ)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private theorem critical_diff_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv criticalProfile) ((3 / 4) / x^2 * criticalProfile x) x := by
  have he : deriv criticalProfile =ᶠ[𝓝 x] (fun t => (-1 / 2) * t ^ (-1 / 2 - 1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (critical_diff ht).deriv
  have hd := (Real.hasDerivAt_rpow_const (p := (-1 / 2 - 1)) (Or.inl hx.ne')).const_mul (-1 / 2)
  have hn : x ^ (-1 / 2 - 1 - 1 : ℝ) = criticalProfile x / x^2 := by
    change x ^ (-1 / 2 - 1 - 1 : ℝ) = x ^ (-1 / 2 : ℝ) / x^2
    rw [show (-1 / 2 - 1 - 1 : ℝ) = -1 / 2 + -2 by norm_num, Real.rpow_add hx,
      Real.rpow_neg hx.le, Real.rpow_two]
    exact (div_eq_mul_inv _ _).symm
  have h := hd.congr_of_eventuallyEq he
  convert h using 1
  rw [hn]
  ring

private theorem critical_deriv_neg {x : ℝ} (hx : 0 < x) : deriv criticalProfile x < 0 := by
  rw [(critical_diff hx).deriv]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hx _)

private def wronskian (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  criticalProfile x * deriv y x - deriv criticalProfile x * y x

private theorem wronskian_deriv {V y : ℝ → ℝ} {b x : ℝ} (hy : LeftSolution V y b)
    (hx : x ∈ Ioo 0 b) :
    HasDerivAt (wronskian y)
      ((V x - (3 / 4) / x^2) * criticalProfile x * y x) x := by
  have h1 := (critical_diff hx.1).fun_mul (hy.diff_deriv x ⟨hx.1, hx.2.le⟩).hasDerivAt
  have h2 := (critical_diff_deriv hx.1).fun_mul (hy.diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
  change HasDerivAt (wronskian y) _ x
  convert h1.sub h2 using 1
  rw [hy.equation x hx, (critical_diff hx.1).deriv]
  ring

/-- Propagate the critical x^(−1/2) lower bound from normalized matching data.
The comparison is on every interior interval, so it uses no boundary value at 0. -/
theorem critical_lower_comparison {V y : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hy : LeftSolution V y b) (hV : ∀ x ∈ Ioo 0 b, (3 / 4) / x^2 ≤ V x)
    (hmatch : y b = criticalProfile b) (hmatch' : deriv y b = deriv criticalProfile b) :
    ∀ a ∈ Ioc 0 b, criticalProfile a ≤ y a := by
  have hp := positive_to_left hy (fun x hx => (div_nonneg (by norm_num) (sq_nonneg x)).trans (hV x hx))
    (hmatch ▸ critical_pos hb) (hmatch' ▸ (critical_deriv_neg hb).le)
  intro a ha
  have hW : MonotoneOn (wronskian y) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      have hx' : x ∈ Ioc 0 b := ⟨ha.1.trans_le hx.1, hx.2⟩
      exact (((critical_diff hx'.1).continuousAt.mul
        (hy.diff_deriv x hx').continuousAt).sub
        ((critical_diff_deriv hx'.1).continuousAt.mul
          (hy.diff x hx').continuousAt)).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (wronskian_deriv hy ⟨ha.1.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo 0 b := ⟨ha.1.trans hx.1, hx.2⟩
      rw [(wronskian_deriv hy hx').deriv]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hV x hx')) (critical_pos hx'.1).le)
        (hp x ⟨hx'.1, hx'.2.le⟩).le
  have hWb : wronskian y b = 0 := by
    simp only [wronskian, hmatch, hmatch']
    ring
  have hquot : AntitoneOn (fun x => y x / criticalProfile x) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hx
      have hx' : x ∈ Ioc 0 b := ⟨ha.1.trans_le hx.1, hx.2⟩
      exact ((hy.diff x hx').continuousAt.div (critical_diff hx'.1).continuousAt
        (critical_pos hx'.1).ne').continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioc 0 b := ⟨ha.1.trans hx.1, hx.2.le⟩
      exact ((hy.diff x hx').div (critical_diff hx'.1).differentiableAt
        (critical_pos hx'.1).ne').differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioc 0 b := ⟨ha.1.trans hx.1, hx.2.le⟩
      have hd := (hy.diff x hx').hasDerivAt.div (critical_diff hx'.1) (critical_pos hx'.1).ne'
      change deriv (y / criticalProfile) x ≤ 0
      rw [hd.deriv]
      have hh : wronskian y x ≤ 0 :=
        (hW ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr ha.2) hx.2.le).trans_eq hWb
      have he : deriv y x * criticalProfile x - y x * ((-1 / 2) * x ^ (-1 / 2 - 1 : ℝ)) =
          wronskian y x := by
        rw [wronskian, (critical_diff hx'.1).deriv]
        ring
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg hh (sq_nonneg _)
  have h' := hquot (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2
  change y b / criticalProfile b ≤ y a / criticalProfile a at h'
  rw [hmatch, div_self (critical_pos hb).ne'] at h'
  simpa only [one_mul] using (le_div_iff₀ (critical_pos ha.1)).mp h'

private theorem critical_square {x : ℝ} (hx : 0 < x) :
    criticalProfile x ^ 2 = x ^ (-1 : ℝ) := by
  unfold criticalProfile
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

/-- The comparison gives genuine non-integrability, not just a divergent
formal exponent. Only the displayed solution and its matching data are used. -/
theorem matched_solution_not_square_integrable {V y : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hy : LeftSolution V y b) (hV : ∀ x ∈ Ioo 0 b, (3 / 4) / x^2 ≤ V x)
    (hmatch : y b = criticalProfile b) (hmatch' : deriv y b = deriv criticalProfile b) :
    ¬ IntegrableOn (fun x => y x ^ 2) (Ioo 0 b) := by
  intro h
  have hc : ContinuousOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 b) :=
    fun x hx => (Real.hasDerivAt_rpow_const (p := -1)
      (Or.inl (mem_Ioo.mp hx).1.ne')).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 b) := by
    apply h.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hh := critical_lower_comparison hb hy hV hmatch hmatch' x ⟨hx.1, hx.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), ← critical_square hx.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (critical_pos hx.1).le
      ((critical_pos hx.1).le.trans hh))]
  have hfalse := (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hi
  exact (lt_irrefl (-1 : ℝ)) hfalse

/-- An explicit positive comparison radius for every angular sector ℓ ≥ 2. -/
def comparisonRadius (R : ℝ) : ℝ := 1 / (1 + 4 * R^2)

theorem comparisonRadius_pos (R : ℝ) : 0 < comparisonRadius R := by
  unfold comparisonRadius
  positivity

theorem sector_potential_near_zero (R ℓ : ℝ) (hℓ : 2 ≤ ℓ)
    {x : ℝ} (hx : x ∈ Ioo 0 (comparisonRadius R)) :
    (3 / 4) / x^2 ≤ schrodingerPotential R (ℓ * (ℓ + 1) - 2) x := by
  have hR : 0 < 1 + 4 * R^2 := by positivity
  have hx' : x * (1 + 4 * R^2) ≤ 1 := (le_div_iff₀ hR).mp hx.2.le
  have hx1 : x ≤ 1 := by
    nlinarith [mul_nonneg hx.1.le (sq_nonneg R)]
  have hx4 : x^4 ≤ x := by
    calc
      x^4 ≤ x^3 := by simpa only [pow_succ, mul_one] using
        mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx.1.le 3)
      _ ≤ x^2 := by simpa only [pow_succ, mul_one] using
        mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx.1.le 2)
      _ ≤ x := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hx1 hx.1.le
  have hcoeff : 3 / 4 + 1 ≤ 4 * (ℓ * (ℓ + 1) - 2) + 35 / 4 := by
    nlinarith [mul_nonneg (show 0 ≤ ℓ - 2 by linarith) (show 0 ≤ ℓ + 3 by linarith)]
  have hb : 4 * R^2 * x^4 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx4 (show 0 ≤ 4 * R^2 by positivity)
    linarith [show 4 * R^2 * x ≤ 1 by nlinarith]
  unfold schrodingerPotential
  rw [le_sub_iff_add_le]
  apply (le_div_iff₀ (sq_pos_of_pos hx.1)).mpr
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hx.1.ne')]
  nlinarith

/-- No matched zero-energy solution on this interval lies in L² near zero. -/
theorem sector_matched_solution_not_square_integrable (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) (y : ℝ → ℝ)
    (hy : LeftSolution (schrodingerPotential R (ℓ * (ℓ + 1) - 2)) y (comparisonRadius R))
    (hmatch : y (comparisonRadius R) = criticalProfile (comparisonRadius R))
    (hmatch' : deriv y (comparisonRadius R) = deriv criticalProfile (comparisonRadius R)) :
    ¬ IntegrableOn (fun x => y x ^ 2) (Ioo 0 (comparisonRadius R)) :=
  matched_solution_not_square_integrable (comparisonRadius_pos R) hy
    (fun _ hx => sector_potential_near_zero R ℓ hℓ hx) hmatch hmatch'

/-- A real zero-energy solution on a right half-line. -/
structure RightSolution (V y : ℝ → ℝ) (a : ℝ) : Prop where
  diff : ∀ x > a, DifferentiableAt ℝ y x
  diff_deriv : ∀ x > a, DifferentiableAt ℝ (deriv y) x
  equation : ∀ x > a, deriv (deriv y) x = V x * y x

def solutionWronskian (u v : ℝ → ℝ) (x : ℝ) : ℝ := u x * deriv v x - deriv u x * v x

theorem solutionWronskian_constant {V u v : ℝ → ℝ} {a : ℝ}
    (hu : RightSolution V u a) (hv : RightSolution V v a) {x y : ℝ} (hx : a < x) (hy : a < y) :
    solutionWronskian u v x = solutionWronskian u v y := by
  have hd (z : ℝ) (hz : z ∈ Ioi a) : HasDerivAt (solutionWronskian u v) 0 z := by
    have h1 := (hu.diff z hz).hasDerivAt.fun_mul (hv.diff_deriv z hz).hasDerivAt
    have h2 := (hu.diff_deriv z hz).hasDerivAt.fun_mul (hv.diff z hz).hasDerivAt
    convert h1.sub h2 using 1
    rw [hu.equation z hz, hv.equation z hz]
    ring
  have hh := fun z hz => (hd z hz).differentiableAt
  have hz (z : ℝ) (hz : z ∈ interior (Ioi a)) :
      deriv (solutionWronskian u v) z = 0 := (hd z (interior_subset hz)).deriv
  have hm : MonotoneOn (solutionWronskian u v) (Ioi a) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi a) (fun z h => (hh z h).continuousAt.continuousWithinAt)
      (fun z h => (hh z (interior_subset h)).differentiableWithinAt) (fun z h => (hz z h).ge)
  have ha : AntitoneOn (solutionWronskian u v) (Ioi a) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi a) (fun z h => (hh z h).continuousAt.continuousWithinAt)
      (fun z h => (hh z (interior_subset h)).differentiableWithinAt) (fun z h => (hz z h).le)
  rcases le_total x y with h | h
  · exact le_antisymm (hm hx hy h) (ha hx hy h)
  · exact le_antisymm (ha hy hx h) (hm hy hx h)

private theorem scaled_wronskian_bound (u v : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    |solutionWronskian u v x| / x ≤
      (u x ^ 2 + v x ^ 2 + (deriv u x / x)^2 + (deriv v x / x)^2) / 2 := by
  calc
    _ = |solutionWronskian u v x / x| := by rw [abs_div, abs_of_pos hx]
    _ = |u x * (deriv v x / x) - (deriv u x / x) * v x| := by
      congr 1
      unfold solutionWronskian
      ring
    _ ≤ |u x * (deriv v x / x)| + |(deriv u x / x) * v x| := abs_sub _ _
    _ = |u x| * |deriv v x / x| + |deriv u x / x| * |v x| := by simp only [abs_mul]
    _ ≤ _ := by
      nlinarith [sq_nonneg (|u x| - |deriv v x / x|), sq_nonneg (|v x| - |deriv u x / x|),
        sq_abs (u x), sq_abs (v x), sq_abs (deriv u x / x), sq_abs (deriv v x / x)]

/-- The infinity-side Wronskian bridge. The weighted derivative integrability
hypotheses are the part to be supplied by a cutoff energy estimate. -/
theorem wronskian_eq_zero_of_weighted_energy {V u v : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : RightSolution V u a) (hv : RightSolution V v a)
    (hu₂ : IntegrableOn (fun x => u x ^ 2) (Ioi a)) (hv₂ : IntegrableOn (fun x => v x ^ 2) (Ioi a))
    (hud : IntegrableOn (fun x => (deriv u x / x)^2) (Ioi a))
    (hvd : IntegrableOn (fun x => (deriv v x / x)^2) (Ioi a))
    {x₀ : ℝ} (hx₀ : a < x₀) : solutionWronskian u v x₀ = 0 := by
  let w := solutionWronskian u v x₀
  by_contra hw
  have hw' : 0 < |w| := abs_pos.mpr hw
  have he := (((hu₂.add hv₂).add hud).add hvd).div_const 2
  have hc : ContinuousOn (fun x : ℝ => |w| / x) (Ioi a) :=
    continuousOn_const.div continuous_id.continuousOn (fun x hx => (ha.trans hx).ne')
  have hi : IntegrableOn (fun x : ℝ => |w| / x) (Ioi a) := by
    apply he.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := ha.trans hx
    have hh := scaled_wronskian_bound u v hx'
    rw [solutionWronskian_constant hu hv hx hx₀] at hh
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw'.le hx'.le)] using hh
  have hj : IntegrableOn (fun x : ℝ => |w|⁻¹ * (|w| / x)) (Ioi a) := hi.const_mul (|w|)⁻¹
  have hk : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi a) := by
    apply hj.congr_fun _ measurableSet_Ioi
    intro x hx
    change |w|⁻¹ * (|w| / x) = x ^ (-1 : ℝ)
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hw'.ne', one_mul, Real.rpow_neg_one]
  exact (lt_irrefl (-1 : ℝ)) ((integrableOn_Ioi_rpow_iff ha).mp hk)

/-- The cutoff energy identity for zero-energy solutions on finite intervals.
The sign of V is unrestricted. In the infinity argument this identity is
combined with the already verified quadratic lower bound. -/
theorem cutoff_energy_identity {V y χ : ℝ → ℝ} {a b c : ℝ}
    (hy : RightSolution V y a) (hab : a < b) (hbc : b ≤ c)
    (hV : ContinuousOn V (Icc b c))
    (hχ : ∀ x ∈ Icc b c, DifferentiableAt ℝ χ x)
    (hχ' : ContinuousOn (deriv χ) (Icc b c))
    (hχb : χ b = 0) (hχc : χ c = 0) :
    (∫ x in b..c, (deriv χ x * y x + χ x * deriv y x)^2 + V x * (χ x * y x)^2) =
      ∫ x in b..c, (deriv χ x * y x)^2 := by
  let A := fun x => (deriv χ x * y x + χ x * deriv y x)^2 + V x * (χ x * y x)^2
  let B := fun x => (deriv χ x * y x)^2
  let J := fun x => χ x ^ 2 * y x * deriv y x
  have hyc : ContinuousOn y (Icc b c) := fun x hx =>
    (hy.diff x (hab.trans_le hx.1)).continuousAt.continuousWithinAt
  have hyd : ContinuousOn (deriv y) (Icc b c) := fun x hx =>
    (hy.diff_deriv x (hab.trans_le hx.1)).continuousAt.continuousWithinAt
  have hχc' : ContinuousOn χ (Icc b c) := fun x hx => (hχ x hx).continuousAt.continuousWithinAt
  have hA : ContinuousOn A (Icc b c) :=
    (((hχ'.mul hyc).add (hχc'.mul hyd)).pow 2).add (hV.mul ((hχc'.mul hyc).pow 2))
  have hB : ContinuousOn B (Icc b c) := (hχ'.mul hyc).pow 2
  have hAi : IntervalIntegrable A volume b c :=
    hA.intervalIntegrable_of_Icc hbc
  have hBi : IntervalIntegrable B volume b c :=
    hB.intervalIntegrable_of_Icc hbc
  have hJ (x : ℝ) (hx : x ∈ uIcc b c) : HasDerivAt J (A x - B x) x := by
    rw [uIcc_of_le hbc] at hx
    have hx' : a < x := hab.trans_le hx.1
    have hh := (((hχ x hx).hasDerivAt.pow 2).fun_mul (hy.diff x hx').hasDerivAt).fun_mul
      (hy.diff_deriv x hx').hasDerivAt
    convert hh using 1
    dsimp only [A, B]
    rw [hy.equation x hx']
    simp only [Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ (hAi.sub hBi)
  change (∫ x in b..c, A x - B x) = J c - J b at h
  rw [intervalIntegral.integral_sub hAi hBi] at h
  simp only [J, hχb, hχc, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero] at h
  exact sub_eq_zero.mp h

#print axioms critical_lower_comparison
#print axioms sector_potential_near_zero
#print axioms sector_matched_solution_not_square_integrable
#print axioms wronskian_eq_zero_of_weighted_energy
#print axioms cutoff_energy_identity

end Graviton.Radial
