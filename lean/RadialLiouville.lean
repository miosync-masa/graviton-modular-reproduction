import OneParticleReality
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The radial calculations in Proposition 6.2.
The angular eigenvalue is a parameter: this file does not assume or prove
completeness of the tensor spherical harmonics or the limit-point theorem. -/

noncomputable section

open scoped Topology ContDiff
open Complex Set MeasureTheory Filter

namespace Graviton.Radial

/-- The Fourier TT projector is constant along each positively oriented ray. -/
theorem unitDirection_positive_ray (ξ : SchwartzFourier.Space) (t : ℝ) (ht : 0 < t) :
    SchwartzFourier.unitDirection (t • ξ) = SchwartzFourier.unitDirection ξ := by
  funext i
  simp only [SchwartzFourier.unitDirection, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

/-- A profile with two derivatives at every positive argument. -/
def TwiceDiffPos (F : ℝ → ℂ) : Prop :=
  (∀ x > 0, DifferentiableAt ℝ F x) ∧ (∀ x > 0, DifferentiableAt ℝ (deriv F) x)

def weight (a x : ℝ) : ℂ := (x ^ a : ℝ)

private theorem weight_nonzero (a : ℝ) {x : ℝ} (hx : 0 < x) : weight a x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx a).ne'

private theorem weight_add (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    weight (a + b) x = weight a x * weight b x := by
  simp only [weight, Real.rpow_add hx, Complex.ofReal_mul]

private theorem weight_sub_one (a : ℝ) {x : ℝ} (hx : 0 < x) :
    weight (a - 1) x = weight a x / (x : ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hx.ne')]
  have h := weight_add (a - 1) 1 hx
  rw [sub_add_cancel] at h
  simpa [weight, Real.rpow_one] using h.symm

private theorem weight_sub_two (a : ℝ) {x : ℝ} (hx : 0 < x) :
    weight (a - 1 - 1) x = weight a x / (x : ℂ)^2 := by
  rw [weight_sub_one _ hx, weight_sub_one _ hx, div_div, pow_two]

private theorem weight_half_sq {x : ℝ} (hx : 0 < x) :
    weight (-1 / 2) x ^ 2 = (x : ℂ)⁻¹ := by
  rw [pow_two, ← weight_add _ _ hx, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num]
  simp [weight, Real.rpow_neg_one]

private theorem hasDerivAt_weight (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weight a) ((a : ℂ) * weight (a - 1) x) x := by
  simpa only [weight, Complex.ofReal_mul] using
    (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).ofReal_comp

private theorem weighted_first (a : ℝ) {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {x : ℝ} (hx : 0 < x) :
    deriv (fun t => weight a t * F t) x =
      (a : ℂ) * weight (a - 1) x * F x + weight a x * deriv F x := by
  have hh := (hasDerivAt_weight a hx).fun_mul (hF.1 x hx).hasDerivAt
  rw [hh.deriv]

private theorem weighted_second (a : ℝ) {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t => weight a t * F t)) x =
      (a : ℂ) * ((a : ℂ) - 1) * weight (a - 1 - 1) x * F x +
      2 * (a : ℂ) * weight (a - 1) x * deriv F x +
      weight a x * deriv (deriv F) x := by
  let G := fun t => (a : ℂ) * weight (a - 1) t * F t + weight a t * deriv F t
  have he : deriv (fun t => weight a t * F t) =ᶠ[𝓝 x] G := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact weighted_first a hF hy
  rw [he.deriv_eq]
  have h₁ := ((hasDerivAt_weight (a - 1) hx).const_mul (a : ℂ)).fun_mul (hF.1 x hx).hasDerivAt
  have h₂ := (hasDerivAt_weight a hx).fun_mul (hF.2 x hx).hasDerivAt
  have hd := h₁.add h₂
  change HasDerivAt G _ x at hd
  rw [hd.deriv]
  push_cast
  ring

/-- The polar-sector expression for Π L_N Π, with an angular eigenvalue lam. -/
def polar (R lam : ℝ) (F : ℝ → ℂ) (p : ℝ) : ℂ :=
  (1 / (2 * (R : ℂ))) *
    ((((R : ℂ)^2 * (p : ℂ)^2) - (lam : ℂ)) * F p +
      (p : ℂ)^2 * deriv (deriv F) p + 4 * (p : ℂ) * deriv F p)

/-- The p-sector expression for k_R. -/
def radial (R lam : ℝ) (F : ℝ → ℂ) (p : ℝ) : ℂ :=
  (1 / (2 * (R : ℂ))) *
    ((p : ℂ) * deriv (deriv F) p + 3 * deriv F p -
      ((lam : ℂ) + 5 / 4) / (p : ℂ) * F p + (R : ℂ)^2 * (p : ℂ) * F p)

/-- The two D^(-1/2) multipliers yield precisely the p-sector expression. -/
theorem radial_of_polar (R lam : ℝ) {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {p : ℝ} (hp : 0 < p) :
    weight (-1 / 2) p * polar R lam (fun q => weight (-1 / 2) q * F q) p =
      radial R lam F p := by
  unfold polar radial
  rw [weighted_first _ hF hp, weighted_second _ hF hp, weight_sub_two _ hp, weight_sub_one _ hp]
  have h : weight (-1 / 2) p ^ 2 = (p : ℂ)⁻¹ := weight_half_sq hp
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  by_cases hR : (R : ℂ) = 0
  · simp [hR]
  · linear_combination (norm := skip) (1 / (2 * (R : ℂ))) *
      (((R : ℂ)^2 * (p : ℂ)^2 - (lam : ℂ) - 5 / 4) * F p +
        (p : ℂ)^2 * deriv (deriv F) p + 3 * (p : ℂ) * deriv F p) * h
    field_simp [hp', hR]
    push_cast
    ring

private theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem square_comp_first {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {x : ℝ} (hx : 0 < x) :
    deriv (fun t => F (t ^ 2)) x = 2 * (x : ℂ) * deriv F (x^2) := by
  have h := (hF.1 (x^2) (sq_pos_of_pos hx)).hasDerivAt.scomp (h := fun t : ℝ => t^2) x (hasDerivAt_sq x)
  simpa only [Function.comp_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using h.deriv

private theorem square_comp_second {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t => F (t ^ 2))) x =
      2 * deriv F (x^2) + 4 * (x : ℂ)^2 * deriv (deriv F) (x^2) := by
  let G := fun t : ℝ => 2 * (t : ℂ) * deriv F (t^2)
  have he : deriv (fun t => F (t^2)) =ᶠ[𝓝 x] G := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact square_comp_first hF hy
  rw [he.deriv_eq]
  have h₁ := ((hasDerivAt_id x).ofReal_comp).const_mul (2 : ℂ)
  have h₂ := (hF.2 (x^2) (sq_pos_of_pos hx)).hasDerivAt.scomp (h := fun t : ℝ => t^2) x (hasDerivAt_sq x)
  have hd := h₁.fun_mul h₂
  change HasDerivAt G _ x at hd
  rw [hd.deriv]
  push_cast
  simp only [Complex.real_smul, Function.comp_apply, id_eq]
  push_cast
  ring

private theorem square_comp_twice {F : ℝ → ℂ} (hF : TwiceDiffPos F) :
    TwiceDiffPos (fun t => F (t^2)) := by
  constructor
  · intro x hx
    exact ((hF.1 (x^2) (sq_pos_of_pos hx)).hasDerivAt.scomp (h := fun t : ℝ => t^2) x (hasDerivAt_sq x)).differentiableAt
  · intro x hx
    have he : deriv (fun t => F (t^2)) =ᶠ[𝓝 x] (fun t : ℝ => 2 * (t : ℂ) * deriv F (t^2)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact square_comp_first hF hy
    have h₁ := ((hasDerivAt_id x).ofReal_comp).const_mul (2 : ℂ)
    have h₂ := (hF.2 (x^2) (sq_pos_of_pos hx)).hasDerivAt.scomp (h := fun t : ℝ => t^2) x (hasDerivAt_sq x)
    exact (h₁.fun_mul h₂).differentiableAt.congr_of_eventuallyEq he

/-- The radial L² transformation of Proposition 6.2. -/
def liouville (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (weight (5 / 2) x * F (x^2))

/-- The positive-half-line inverse. -/
def inverseLiouville (g : ℝ → ℂ) (p : ℝ) : ℂ :=
  g (Real.sqrt p) / ((Real.sqrt 2 : ℂ) * weight (5 / 2) (Real.sqrt p))

private theorem sqrt_two_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

theorem inverseLiouville_liouville (F : ℝ → ℂ) {p : ℝ} (hp : 0 < p) :
    inverseLiouville (liouville F) p = F p := by
  unfold inverseLiouville liouville
  rw [Real.sq_sqrt hp.le, ← mul_assoc, mul_comm _ (F p),
    mul_div_cancel_right₀ _ (mul_ne_zero sqrt_two_ne (weight_nonzero _ (Real.sqrt_pos.2 hp)))]

theorem liouville_inverseLiouville (g : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    liouville (inverseLiouville g) x = g x := by
  unfold liouville inverseLiouville
  rw [Real.sqrt_sq hx.le, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero sqrt_two_ne (weight_nonzero _ hx))]

/-- Smooth on the open half-line, with support bounded away from both endpoints. -/
def RadialTest (F : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ F (Ioi 0) ∧ ∃ a b : ℝ, 0 < a ∧
    ∀ p > 0, p ∉ Icc a b → F p = 0

private theorem weight_smooth (a : ℝ) : ContDiffOn ℝ ∞ (weight a) (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ => p^a) (Ioi 0) :=
    contDiff_id.contDiffOn.rpow_const_of_ne (fun _ hp => (mem_Ioi.mp hp).ne')
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h

private theorem sqrt_smooth : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := by
  rw [show Real.sqrt = (fun p : ℝ => p ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
  exact contDiff_id.contDiffOn.rpow_const_of_ne (fun _ hp => (mem_Ioi.mp hp).ne')

theorem liouville_test {F : ℝ → ℂ} (hF : RadialTest F) : RadialTest (liouville F) := by
  constructor
  · have hp : ContDiffOn ℝ ∞ (fun x : ℝ => x^2) (Ioi 0) := (contDiff_id.pow 2).contDiffOn
    have hm : MapsTo (fun x : ℝ => x^2) (Ioi 0) (Ioi 0) := by
      intro x hx
      change 0 < x ^ 2
      exact sq_pos_of_pos (show 0 < x from hx)
    exact contDiffOn_const.mul ((weight_smooth _).mul (hF.1.comp hp hm))
  · obtain ⟨a, b, ha, hs⟩ := hF.2
    refine ⟨Real.sqrt a, Real.sqrt b, Real.sqrt_pos.2 ha, ?_⟩
    intro x hx hnot
    have hq : x^2 ∉ Icc a b := by
      intro h
      obtain ⟨h1, h2⟩ := h
      apply hnot
      have h1' := Real.sqrt_le_sqrt h1
      have h2' := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq hx.le] at h1' h2'
      exact ⟨h1', h2'⟩
    simp only [liouville, hs (x^2) (sq_pos_of_pos hx) hq, mul_zero]

theorem inverseLiouville_test {g : ℝ → ℂ} (hg : RadialTest g) :
    RadialTest (inverseLiouville g) := by
  constructor
  · have hm : MapsTo Real.sqrt (Ioi 0) (Ioi 0) := fun _ hx => Real.sqrt_pos.2 hx
    have hw : ContDiffOn ℝ ∞ (fun p => (Real.sqrt 2 : ℂ) * weight (5 / 2) (Real.sqrt p)) (Ioi 0) :=
      contDiffOn_const.mul ((weight_smooth _).comp sqrt_smooth hm)
    have hi := hw.inv fun p hp => mul_ne_zero sqrt_two_ne (weight_nonzero _ (Real.sqrt_pos.2 hp))
    simpa only [inverseLiouville, div_eq_mul_inv] using (hg.1.comp sqrt_smooth hm).mul hi
  · obtain ⟨a, b, ha, hs⟩ := hg.2
    refine ⟨a^2, b^2, sq_pos_of_pos ha, ?_⟩
    intro p hp hnot
    have hq : Real.sqrt p ∉ Icc a b := by
      intro h
      obtain ⟨h1, h2⟩ := h
      have hsp := Real.sq_sqrt hp.le
      have hb : 0 ≤ b := (Real.sqrt_nonneg p).trans h2
      apply hnot
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg ha.le (Real.sqrt_nonneg p))],
        by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hb (Real.sqrt_nonneg p))]⟩
    simp only [inverseLiouville, hs _ (Real.sqrt_pos.2 hp) hq, zero_div]

/-- The normal expression after the Liouville change of variable. -/
def normal (R lam : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (8 * (R : ℂ))) *
    (deriv (deriv g) x - (4 * (lam : ℂ) + 35 / 4) / (x : ℂ)^2 * g x +
      4 * (R : ℂ)^2 * (x : ℂ)^2 * g x)

/-- Intertwining on twice-differentiable profiles at every x > 0. -/
theorem liouville_intertwines (R lam : ℝ) {F : ℝ → ℂ} (hF : TwiceDiffPos F)
    {x : ℝ} (hx : 0 < x) :
    normal R lam (liouville F) x = liouville (radial R lam F) x := by
  have hd : deriv (deriv (liouville F)) x =
      (Real.sqrt 2 : ℂ) * deriv (deriv (fun t => weight (5 / 2) t * F (t^2))) x := by
    change deriv (deriv (fun t : ℝ => (Real.sqrt 2 : ℂ) *
      (weight (5 / 2) t * F (t^2)))) x = _
    rw [deriv_const_mul_field', deriv_const_mul_field]
  unfold normal
  rw [hd, weighted_second _ (square_comp_twice hF) hx, square_comp_first hF hx,
    square_comp_second hF hx, weight_sub_two _ hx, weight_sub_one _ hx]
  simp only [liouville, radial, Complex.ofReal_pow]
  push_cast
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  by_cases hR : (R : ℂ) = 0
  · simp [hR]
  · field_simp [hx', hR]
    ring

private theorem liouville_norm_density (F : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    ‖liouville F x‖^2 = (2 * x) * ((x^2)^2 * ‖F (x^2)‖^2) := by
  have hw : (x ^ (5 / 2 : ℝ))^2 = x^5 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num [Real.rpow_natCast]
  simp only [liouville, weight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.rpow_nonneg hx.le _),
    mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hw]
  ring

/-- The Jacobian and the square of the amplitude match exactly. -/
theorem liouville_norm_integral (F : ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ), ‖liouville F x‖^2) =
      ∫ p in Ioi (0 : ℝ), p^2 * ‖F p‖^2 := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun p => p^2 * ‖F p‖^2)
    (show (0 : ℝ) < 2 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖liouville F x‖ ^ 2 = (2 * x ^ (2 - 1 : ℝ)) • ((x ^ (2 : ℝ))^2 * ‖F (x ^ (2 : ℝ))‖^2)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul]
  exact liouville_norm_density F hx

/-- Square integrability is carried to and from the standard dx measure. -/
theorem liouville_square_integrable (F : ℝ → ℂ) :
    IntegrableOn (fun x => ‖liouville F x‖^2) (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun p => p^2 * ‖F p‖^2) (Ioi (0 : ℝ)) := by
  have himage : (fun x : ℝ => x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 < x^2
      exact sq_pos_of_pos (show 0 < x from hx)
    · intro hp
      exact ⟨Real.sqrt p, Real.sqrt_pos.2 hp, Real.sq_sqrt (le_of_lt hp)⟩
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioi (0 : ℝ)) := by
    intro x hx y hy he
    have hh := congrArg Real.sqrt he
    simpa only [Real.sqrt_sq (le_of_lt hx), Real.sqrt_sq (le_of_lt hy)] using hh
  have hsub := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hasDerivAt_sq x).hasDerivWithinAt) hinj (fun p => p^2 * ‖F p‖^2)
  rw [himage] at hsub
  rw [hsub]
  apply integrableOn_congr_fun _ measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  change ‖liouville F x‖ ^ 2 = |2 * x| • ((x ^ 2) ^ 2 * ‖F (x ^ 2)‖ ^ 2)
  rw [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hx'), smul_eq_mul]
  exact liouville_norm_density F hx'

/-- Coefficient for the angular eigenvalue ℓ(ℓ+1)−2. -/
theorem angular_coefficient (ℓ : ℝ) :
    4 * (ℓ * (ℓ + 1) - 2) + 35 / 4 = (2 * ℓ + 1)^2 - 1 / 4 := by ring

/-- The inverse-square coefficient in every ℓ ≥ 2 sector is above 3/4. -/
theorem inverse_square_above_threshold {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    (3 / 4 : ℝ) < 4 * (ℓ * (ℓ + 1) - 2) + 35 / 4 := by
  rw [angular_coefficient ℓ]
  nlinarith [mul_nonneg (show 0 ≤ ℓ - 2 by linarith) (show 0 ≤ ℓ + 3 by linarith)]

/-- The potential of the negative of the normalized differential expression. -/
def schrodingerPotential (R lam x : ℝ) : ℝ :=
  (4 * lam + 35 / 4) / x^2 - 4 * R^2 * x^2

/-- The infinity-side quadratic lower bound used in the limit-point argument. -/
theorem potential_quadratic_lower (R ℓ x : ℝ) (hℓ : 2 ≤ ℓ) :
    -(4 * R^2) * (1 + x^2) ≤ schrodingerPotential R (ℓ * (ℓ + 1) - 2) x := by
  have h := inverse_square_above_threshold hℓ
  have hd : 0 ≤ (4 * (ℓ * (ℓ + 1) - 2) + 35 / 4) / x^2 :=
    div_nonneg (by linarith) (sq_nonneg x)
  unfold schrodingerPotential
  nlinarith [sq_nonneg R]

#print axioms unitDirection_positive_ray
#print axioms radial_of_polar
#print axioms liouville_intertwines
#print axioms liouville_norm_integral
#print axioms liouville_square_integrable
#print axioms liouville_test
#print axioms inverseLiouville_test
#print axioms inverse_square_above_threshold
#print axioms potential_quadratic_lower

end Graviton.Radial
