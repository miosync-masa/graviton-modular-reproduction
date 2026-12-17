import DiamondTestTransport

/-! Cartesian finite diamond flow, without a singular radial chart.
The fractional null coordinates are used to prove domain preservation,
not to define the Cartesian map. -/

noncomputable section

open scoped ContDiff
open Set Graviton.Axis Graviton.LocalEnergy Graviton.CurvatureEnergy
open Graviton.ConformalVariation Graviton.CurvaturePairing

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 800000

def flowParameter (s : ℝ) : ℝ := (Real.exp s - 1) / (Real.exp s + 1)

@[simp] theorem flowParameter_zero : flowParameter 0 = 0 := by simp [flowParameter]

theorem flowParameter_abs_lt_one (s : ℝ) : |flowParameter s| < 1 := by
  have he := Real.exp_pos s
  rw [flowParameter, abs_div, abs_of_pos (by linarith : 0 < Real.exp s + 1),
    div_lt_iff₀ (by linarith : 0 < Real.exp s + 1), one_mul, abs_lt]
  constructor <;> linarith

theorem flowParameter_hasDerivAt_zero : HasDerivAt flowParameter (1/2) 0 := by
  have h := ((Real.hasDerivAt_exp 0).sub_const 1).div ((Real.hasDerivAt_exp 0).add_const 1)
    (by simp)
  convert h using 1
  norm_num

def diamondNullMap (R b u : ℝ) : ℝ := (u + R*b) / (1 + b*u/R)

theorem null_den_positive {R b u : ℝ} (hR : 0 < R) (hb : |b| < 1)
    (hu : |u| < R) : 0 < 1 + b*u/R := by
  have hm : |b*u| < R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg u) hb.le).trans_lt hu
  rw [abs_lt] at hm
  have h := (lt_div_iff₀ hR).mpr (show (-1 : ℝ) * R < b*u by simpa using hm.1)
  linarith

theorem diamondNullMap_inside {R b u : ℝ} (hR : 0 < R) (hb : |b| < 1)
    (hu : |u| < R) : |diamondNullMap R b u| < R := by
  have hd := null_den_positive hR hb hu
  rw [abs_lt] at hb hu ⊢
  unfold diamondNullMap
  constructor
  · rw [lt_div_iff₀ hd]
    have hp := mul_pos (show 0 < R + u by linarith [hu.1]) (show 0 < 1+b by linarith [hb.1])
    field_simp [hR.ne']
    nlinarith
  · rw [div_lt_iff₀ hd]
    have hp := mul_pos (show 0 < R-u by linarith [hu.2]) (show 0 < 1-b by linarith [hb.2])
    field_simp [hR.ne']
    nlinarith

def diamondDen (R b : ℝ) (q : Event) : ℝ :=
  (1 + b*q.1/R)^2 - b^2 * sqLength q.2/R^2

def diamondScale (R b : ℝ) (q : Event) : ℝ := (1-b^2)/diamondDen R b q

def diamondTime (R b : ℝ) (q : Event) : ℝ :=
  ((q.1 + R*b)*(1+b*q.1/R) - b*sqLength q.2/R)/diamondDen R b q

def diamondFinite (R s : ℝ) (q : Event) : Event :=
  (diamondTime R (flowParameter s) q, diamondScale R (flowParameter s) q • q.2)

def diamondRadius (q : Event) : ℝ := Real.sqrt (sqLength q.2)

theorem diamondRadius_nonneg (q : Event) : 0 ≤ diamondRadius q := Real.sqrt_nonneg _

theorem diamondRadius_sq (q : Event) : diamondRadius q ^ 2 = sqLength q.2 := by
  apply Real.sq_sqrt
  simp only [sqLength, sum3]
  positivity

theorem diamondDen_eq_null (R b : ℝ) (q : Event) :
    diamondDen R b q = (1+b*(q.1+diamondRadius q)/R) * (1+b*(q.1-diamondRadius q)/R) := by
  rw [diamondDen, ← diamondRadius_sq q]
  ring_nf

private theorem abs_add_of_radius (t r : ℝ) (hr : 0 ≤ r) :
    max |t+r| |t-r| = |t|+r := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, max_eq_left]
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_nonneg (by linarith : 0 ≤ t+r), abs_le]
      constructor <;> linarith
  · rw [abs_of_nonpos ht, max_eq_right]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : t-r ≤ 0), abs_le]
      constructor <;> linarith

theorem diamond_null_iff (R : ℝ) (q : Event) :
    q ∈ diamond R ↔ |q.1+diamondRadius q| < R ∧ |q.1-diamondRadius q| < R := by
  rw [← max_lt_iff, abs_add_of_radius _ _ (diamondRadius_nonneg q)]
  rfl

theorem diamondDen_positive {R b : ℝ} {q : Event} (hR : 0 < R) (hb : |b| < 1)
    (hq : q ∈ diamond R) : 0 < diamondDen R b q := by
  obtain ⟨hp, hm⟩ := (diamond_null_iff R q).mp hq
  rw [diamondDen_eq_null]
  exact mul_pos (null_den_positive hR hb hp) (null_den_positive hR hb hm)

theorem diamondScale_positive {R b : ℝ} {q : Event} (hR : 0 < R) (hb : |b| < 1)
    (hq : q ∈ diamond R) : 0 < diamondScale R b q := by
  rw [abs_lt] at hb
  exact div_pos (by nlinarith [mul_pos (show 0 < 1-b by linarith) (show 0 < 1+b by linarith)])
    (diamondDen_positive hR (abs_lt.mpr hb) hq)

private theorem diamondRadius_smul (k t : ℝ) (p : Position) (hk : 0 ≤ k) :
    diamondRadius (t,k • p) = k * diamondRadius (t,p) := by
  have h : sqLength (k • p) = k^2 * sqLength p := by
    simp only [sqLength, sum3, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [diamondRadius, h]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

theorem diamond_time_scale_eq_null {R b : ℝ} {q : Event} (hR : 0 < R) (hb : |b| < 1)
    (hq : q ∈ diamond R) :
    diamondTime R b q + diamondScale R b q * diamondRadius q =
      diamondNullMap R b (q.1+diamondRadius q) ∧
    diamondTime R b q - diamondScale R b q * diamondRadius q =
      diamondNullMap R b (q.1-diamondRadius q) := by
  obtain ⟨hp,hm⟩ := (diamond_null_iff R q).mp hq
  have h₁ := (null_den_positive hR hb hp).ne'
  have h₂ := (null_den_positive hR hb hm).ne'
  constructor
  · rw [diamondTime, diamondScale, div_mul_eq_mul_div, ← add_div, diamondDen_eq_null,
      ← diamondRadius_sq, diamondNullMap, div_eq_div_iff (mul_ne_zero h₁ h₂) h₁]
    field_simp [hR.ne']
    ring
  · rw [diamondTime, diamondScale, div_mul_eq_mul_div, ← sub_div, diamondDen_eq_null,
      ← diamondRadius_sq, diamondNullMap, div_eq_div_iff (mul_ne_zero h₁ h₂) h₂]
    field_simp [hR.ne']
    ring

theorem diamondFinite_inside {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R)
    (s : ℝ) : diamondFinite R s q ∈ diamond R := by
  have hb := flowParameter_abs_lt_one s
  obtain ⟨hp,hm⟩ := (diamond_null_iff R q).mp hq
  obtain ⟨h₁,h₂⟩ := diamond_time_scale_eq_null hR hb hq
  have hr : diamondRadius (diamondFinite R s q) =
      diamondScale R (flowParameter s) q * diamondRadius q := by
    simpa only [diamondFinite, diamondRadius, Prod.snd] using
      diamondRadius_smul _ (diamondTime R (flowParameter s) q) q.2
        (diamondScale_positive hR hb hq).le
  refine (diamond_null_iff _ _).mpr ⟨?_,?_⟩
  · rw [hr, show (diamondFinite R s q).1 = diamondTime R (flowParameter s) q from rfl, h₁]
    exact diamondNullMap_inside hR hb hp
  · rw [hr, show (diamondFinite R s q).1 = diamondTime R (flowParameter s) q from rfl, h₂]
    exact diamondNullMap_inside hR hb hm

@[simp] theorem diamondFinite_zero (R : ℝ) (q : Event) : diamondFinite R 0 q = q := by
  simp [diamondFinite, diamondTime, diamondDen, diamondScale]

#print axioms diamondFinite_inside


private theorem diamondDen_hasDerivAt_b_zero (R : ℝ) (q : Event) :
    HasDerivAt (fun b => diamondDen R b q) (2*q.1/R) 0 := by
  have ht := (((hasDerivAt_id (0 : ℝ)).mul_const q.1).div_const R).const_add 1
  have hx := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (sqLength q.2)).div_const (R^2)
  convert (ht.pow 2).sub hx using 1
  simp
  ring

private theorem diamondScale_hasDerivAt_b_zero (R : ℝ) (q : Event) :
    HasDerivAt (fun b => diamondScale R b q) (-2*q.1/R) 0 := by
  have hn := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
  have hd := diamondDen_hasDerivAt_b_zero R q
  have h := hn.div hd (by simp [diamondDen])
  convert h using 1
  simp [diamondDen]
  ring

private theorem diamondTime_hasDerivAt_b_zero (R : ℝ) (hR : R ≠ 0) (q : Event) :
    HasDerivAt (fun b => diamondTime R b q) ((R^2-q.1^2-sqLength q.2)/R) 0 := by
  have h₁ := ((hasDerivAt_id (0 : ℝ)).const_mul R).const_add q.1
  have h₂ := (((hasDerivAt_id (0 : ℝ)).mul_const q.1).div_const R).const_add 1
  have h₃ := (((hasDerivAt_id (0 : ℝ)).mul_const (sqLength q.2)).div_const R)
  have h := ((h₁.mul h₂).sub h₃).div (diamondDen_hasDerivAt_b_zero R q) (by simp [diamondDen])
  convert h using 1
  simp [diamondDen]
  field_simp [hR]
  ring

def diamondVelocity (R : ℝ) (q : Event) : Event :=
  ((R^2-q.1^2-sqLength q.2)/(2*R), (-q.1/R) • q.2)

/-- Positive rapidity has the positive vector field as its derivative
at the identity, with the factor 1/2 from the flow parameter. -/
theorem diamondFinite_hasDerivAt_zero (R : ℝ) (hR : R ≠ 0) (q : Event) :
    HasDerivAt (fun s => diamondFinite R s q) (diamondVelocity R q) 0 := by
  have ht := (diamondTime_hasDerivAt_b_zero R hR q).comp_of_eq 0
    flowParameter_hasDerivAt_zero flowParameter_zero.symm
  have hscale := (diamondScale_hasDerivAt_b_zero R q).comp_of_eq 0
    flowParameter_hasDerivAt_zero flowParameter_zero.symm
  convert ht.prodMk (hscale.smul_const q.2) using 1
  apply Prod.ext
  · simp [diamondVelocity]
    ring
  · simp only [diamondVelocity]
    congr 1
    ring

theorem diamondScale_hasDerivAt_zero (R : ℝ) (q : Event) :
    HasDerivAt (fun s => diamondScale R (flowParameter s) q) (-q.1/R) 0 := by
  have h := (diamondScale_hasDerivAt_b_zero R q).comp_of_eq 0
    flowParameter_hasDerivAt_zero flowParameter_zero.symm
  convert h using 1
  ring

/-- Scalar part of the test pullback, with the inverse-flow scale
factor. The finite E/B mixing matrix is not included. -/
def diamondScalarTestPath (R : ℝ) (φ : Event → ℂ) (s : ℝ) (q : Event) : ℂ :=
  (diamondScale R (flowParameter (-s)) q : ℂ) * φ (diamondFinite R (-s) q)

theorem diamondScalarTestPath_hasDerivAt_zero (R : ℝ) (hR : R ≠ 0) (φ : Event → ℂ)
    (q : Event) (hφ : DifferentiableAt ℝ φ q) :
    HasDerivAt (fun s => diamondScalarTestPath R φ s q)
      ((q.1/R : ℝ) * φ q - fderiv ℝ φ q (diamondVelocity R q)) 0 := by
  have hs : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have ht := (diamondFinite_hasDerivAt_zero R hR q).scomp_of_eq 0 hs (by simp)
  have hscale := (diamondScale_hasDerivAt_zero R q).comp_of_eq 0 hs (by simp)
  have h₂ := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hscale
  convert h₁.mul h₂ using 1
  simp [diamondScale, diamondDen, Function.comp_def]
  ring

#print axioms diamondFinite_hasDerivAt_zero
#print axioms diamondScalarTestPath_hasDerivAt_zero


def nullCrossRatio (R u : ℝ) : ℝ := (R+u)/(R-u)

/-- Rapidity multiplies the null cross ratio by exp s. -/
theorem nullCrossRatio_flow {R u : ℝ} (hR : 0 < R) (hu : |u| < R) (s : ℝ) :
    nullCrossRatio R (diamondNullMap R (flowParameter s) u) =
      Real.exp s * nullCrossRatio R u := by
  let b := flowParameter s
  let d := 1+b*u/R
  have hd : d ≠ 0 := (null_den_positive hR (flowParameter_abs_lt_one s) hu).ne'
  have he := Real.exp_pos s
  have hb : |b| < 1 := flowParameter_abs_lt_one s
  have hb' := abs_lt.mp hb
  have h₁ : R + (u+R*b)/d = (1+b)*(R+u)/d := by
    rw [add_div_eq_mul_add_div _ _ hd, div_left_inj' hd]
    dsimp [d]
    field_simp [hR.ne']
    ring
  have h₂ : R - (u+R*b)/d = (1-b)*(R-u)/d := by
    rw [sub_div' hd, div_left_inj' hd]
    dsimp [d]
    field_simp [hR.ne']
    ring
  have hx : 1+b = Real.exp s*(1-b) := by
    dsimp [b, flowParameter]
    field_simp [show Real.exp s + 1 ≠ 0 by positivity]
    ring
  change (R + (u+R*b)/d)/(R - (u+R*b)/d) = Real.exp s*((R+u)/(R-u))
  rw [h₁,h₂, hx]
  field_simp [hd, show 1-b ≠ 0 by linarith [hb'.2], show R-u ≠ 0 by linarith [(abs_lt.mp hu).2]]

private theorem nullCrossRatio_injective_inside {R u v : ℝ} (hR : 0 < R)
    (hu : |u| < R) (hv : |v| < R) (h : nullCrossRatio R u = nullCrossRatio R v) : u = v := by
  unfold nullCrossRatio at h
  rw [div_eq_div_iff (show R-u ≠ 0 by linarith [(abs_lt.mp hu).2])
    (show R-v ≠ 0 by linarith [(abs_lt.mp hv).2])] at h
  have hh : 2*R*(u-v) = 0 := by linarith only [show
    (R+u)*(R-v)-(R+v)*(R-u) = 2*R*(u-v) by ring, h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))

/-- The null-characteristic maps form a one-parameter group on the
open interval. -/
theorem diamondNullMap_add {R u : ℝ} (hR : 0 < R) (hu : |u| < R) (s t : ℝ) :
    diamondNullMap R (flowParameter s) (diamondNullMap R (flowParameter t) u) =
      diamondNullMap R (flowParameter (s+t)) u := by
  have ht := diamondNullMap_inside hR (flowParameter_abs_lt_one t) hu
  apply nullCrossRatio_injective_inside hR
    (diamondNullMap_inside hR (flowParameter_abs_lt_one s) ht)
    (diamondNullMap_inside hR (flowParameter_abs_lt_one (s+t)) hu)
  rw [nullCrossRatio_flow hR ht, nullCrossRatio_flow hR hu,
    nullCrossRatio_flow hR hu, Real.exp_add]
  ring

#print axioms diamondNullMap_add


theorem diamondFinite_radius {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R)
    (s : ℝ) :
    diamondRadius (diamondFinite R s q) = diamondScale R (flowParameter s) q * diamondRadius q := by
  exact diamondRadius_smul _ _ _ (diamondScale_positive hR (flowParameter_abs_lt_one s) hq).le

theorem diamondFinite_null {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R) (s : ℝ) :
    (diamondFinite R s q).1 + diamondRadius (diamondFinite R s q) =
      diamondNullMap R (flowParameter s) (q.1+diamondRadius q) ∧
    (diamondFinite R s q).1 - diamondRadius (diamondFinite R s q) =
      diamondNullMap R (flowParameter s) (q.1-diamondRadius q) := by
  rw [diamondFinite_radius hR hq s]
  exact diamond_time_scale_eq_null hR (flowParameter_abs_lt_one s) hq

theorem diamondFinite_add {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R)
    (s t : ℝ) : diamondFinite R s (diamondFinite R t q) = diamondFinite R (s+t) q := by
  have ht := diamondFinite_inside hR hq t
  obtain ⟨hqp,hqm⟩ := (diamond_null_iff R q).mp hq
  obtain ⟨hs₁,hs₂⟩ := diamondFinite_null hR ht s
  obtain ⟨ht₁,ht₂⟩ := diamondFinite_null hR hq t
  obtain ⟨hst₁,hst₂⟩ := diamondFinite_null hR hq (s+t)
  rw [ht₁, diamondNullMap_add hR hqp] at hs₁
  rw [ht₂, diamondNullMap_add hR hqm] at hs₂
  have he₁ := hs₁.trans hst₁.symm
  have he₂ := hs₂.trans hst₂.symm
  have hrad : diamondRadius (diamondFinite R s (diamondFinite R t q)) =
      diamondRadius (diamondFinite R (s+t) q) := by linarith only [he₁,he₂]
  apply Prod.ext
  · linarith only [he₁, he₂]
  · by_cases hz : diamondRadius q = 0
    · have hp : q.2 = 0 := by
        have hh := diamondRadius_sq q
        rw [hz, zero_pow (by decide : 2 ≠ 0)] at hh
        funext a
        change q.2 a = 0
        cases a <;> simp only [sqLength, sum3] at hh <;>
          nlinarith [sq_nonneg (q.2 x), sq_nonneg (q.2 y), sq_nonneg (q.2 z)]
      simp [diamondFinite, hp]
    · rw [diamondFinite_radius hR ht s, diamondFinite_radius hR hq t,
        diamondFinite_radius hR hq (s+t), ← mul_assoc] at hrad
      have hk := mul_right_cancel₀ hz hrad
      change diamondScale R (flowParameter s) (diamondFinite R t q) •
        (diamondScale R (flowParameter t) q • q.2) = diamondScale R (flowParameter (s+t)) q • q.2
      rw [smul_smul, hk]

theorem diamondFinite_inverse {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R)
    (s : ℝ) : diamondFinite R (-s) (diamondFinite R s q) = q := by
  rw [diamondFinite_add hR hq, neg_add_cancel, diamondFinite_zero]

/-- The finite maps integrate the prescribed diamond vector field
at every parameter, not only at the identity. -/
theorem diamondFinite_hasDerivAt {R : ℝ} {q : Event} (hR : 0 < R) (hq : q ∈ diamond R)
    (t : ℝ) : HasDerivAt (fun s => diamondFinite R s q)
      (diamondVelocity R (diamondFinite R t q)) t := by
  have hd := (diamondFinite_hasDerivAt_zero R hR.ne' (diamondFinite R t q)).scomp_of_eq t
    ((hasDerivAt_id t).sub_const t) (by simp)
  have hh : (fun s => diamondFinite R s q) =
      (fun s => diamondFinite R s (diamondFinite R t q)) ∘ (fun s => s-t) := by
    funext s
    simp only [Function.comp_apply, diamondFinite_add hR hq, sub_add_cancel]
  rw [hh]
  simpa using hd

#print axioms diamondFinite_hasDerivAt
#print axioms diamondFinite_add
#print axioms diamondFinite_inverse


private def finiteChartCLM : Event →L[ℝ] SpacetimeFrequency :=
  LinearMap.toContinuousLinearMap {
    toFun := eventToChart
    map_add' := fun _ _ => Prod.ext rfl (by ext a; rfl)
    map_smul' := fun _ _ => Prod.ext rfl (by ext a; rfl) }

private theorem finiteChart_velocity (R : ℝ) (w : SpacetimeFrequency) :
    finiteChartCLM (diamondVelocity R (eventCoords w)) =
      diamondCoefficient R none w • diamondDirection none +
      diamondCoefficient R (some x) w • diamondDirection (some x) +
      diamondCoefficient R (some y) w • diamondDirection (some y) +
      diamondCoefficient R (some z) w • diamondDirection (some z) := by
  apply Prod.ext
  · change (R^2-w.1^2-sqLength (eventCoords w).2)/(2*R) =
      diamondCoefficient R none w * 1 + diamondCoefficient R (some x) w * 0 +
      diamondCoefficient R (some y) w * 0 + diamondCoefficient R (some z) w * 0
    simp only [mul_one, mul_zero, add_zero]
    rfl
  · have hh (a : Axis) : diamondCoefficient R (some a) w =
        -(w.1 * w.2 (index a))/R := rfl
    have hleft (a : Fin 3) :
        (finiteChartCLM (diamondVelocity R (eventCoords w))).2 a =
          (-w.1/R) * w.2 a := by
      fin_cases a <;> rfl
    ext a
    rw [hleft]
    change (-w.1/R) * w.2 a =
      ((diamondCoefficient R none w • (0 : Space) +
        diamondCoefficient R (some x) w • basis x +
        diamondCoefficient R (some y) w • basis y +
        diamondCoefficient R (some z) w • basis z) : Space) a
    simp only [smul_zero, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basis,
      EuclideanSpace.single_apply, hh]
    fin_cases a <;> simp [index] <;> ring

/-- Pointwise identification in the same chart as the smearing. This is
not yet differentiation in the one-particle norm. -/
theorem diamondScalarTestPath_chart_hasDerivAt_zero (R : ℝ) (hR : R ≠ 0)
    (φ : SpacetimeSchwartz) (hφ : HasCompactSupport (φ : SpacetimeFrequency → ℂ))
    (w : SpacetimeFrequency) :
    HasDerivAt (fun s => diamondScalarTestPath R (φ ∘ eventToChart) s (eventCoords w))
      (diamondScalarTranspose R φ hφ w) 0 := by
  have hd : HasFDerivAt (φ ∘ eventToChart)
      ((fderiv ℝ (φ : SpacetimeFrequency → ℂ) w).comp finiteChartCLM) (eventCoords w) := by
    have h := (φ.differentiable w).hasFDerivAt
    rw [← eventToChart_eventCoords w] at h
    simpa only [eventToChart_eventCoords] using h.comp (eventCoords w) finiteChartCLM.hasFDerivAt
  have hh := diamondScalarTestPath_hasDerivAt_zero R hR (φ ∘ eventToChart) (eventCoords w)
    hd.differentiableAt
  rw [hd.fderiv] at hh
  convert hh using 1
  rw [diamondScalarTranspose_apply R hR]
  simp only [Function.comp_apply, eventToChart_eventCoords, ContinuousLinearMap.comp_apply,
    finiteChart_velocity, map_add, map_smul, diamondTransportScalar, sum3,
    Complex.real_smul]
  change _ - (↑(-w.1/R) : ℂ) * φ w = (↑(w.1/R) : ℂ) * φ w - _
  push_cast
  ring

#print axioms diamondScalarTestPath_chart_hasDerivAt_zero

end Graviton.SchwartzFourier
