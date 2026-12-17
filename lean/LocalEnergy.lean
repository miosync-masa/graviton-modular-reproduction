import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Section5
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A fixed-domain energy step for the local comparison of curvature
fields. The spatial integration by parts is kept distinct from the scalar
monotonicity argument so that no regularity at the diamond edge is used. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Graviton.LocalEnergy

/-- Squared positive part used in the interior energy estimate. -/
def interiorWeight (s : ℝ) : ℝ := (max 0 s)^2

theorem interiorWeight_pos {s : ℝ} (hs : 0 < s) : 0 < interiorWeight s := by
  simp only [interiorWeight, max_eq_right hs.le]
  positivity

/-- A smoothed distance with gradient norm at most one. -/
def softRadius (r δ : ℝ) : ℝ := Real.sqrt (r^2 + δ^2)

/-- A strictly interior point has positive weight for some strictly
interior truncation radius and a positive smoothing parameter. -/
theorem exists_positive_weight {R t r : ℝ} (hr : 0 ≤ r) (h : t + r < R) :
    ∃ ρ δ : ℝ, ρ < R ∧ 0 < δ ∧ 0 < interiorWeight (ρ - t - softRadius r δ) := by
  let ρ := (t + r + R) / 2
  let δ := (ρ - t - r) / 2
  have hδ : 0 < δ := by dsimp [δ, ρ]; linarith
  have hd : 0 < ρ - t := by dsimp [δ] at hδ; linarith
  have hs : softRadius r δ < ρ - t := by
    unfold softRadius
    apply (Real.sqrt_lt' hd).2
    have h1 : 0 < (ρ - t) - (r + δ) := by dsimp [δ] at *; linarith
    have h2 : 0 < (ρ - t) + (r + δ) := by linarith
    nlinarith [mul_pos h1 h2, mul_nonneg hr hδ.le]
  exact ⟨ρ, δ, by dsimp [ρ]; linarith, hδ, interiorWeight_pos (sub_pos.mpr hs)⟩

/-- Scalar energy estimate, after differentiation under the integral and
spatial integration by parts. The density `q` is the contraction of the
flux with the smoothed radial gradient; the causal flux bound is `q ≤ e`. -/
theorem weighted_integral_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ} (hT : 0 ≤ T) (e w b q : ℝ → X → ℝ)
    (hen : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e t x)
    (hwn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w t x)
    (hbn : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ b t x)
    (hq : ∀ t ∈ Ioo 0 T, ∀ x, q t x ≤ e t x)
    (hcon : ContinuousOn (fun t => ∫ x, w t x * e t x ∂μ) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ∫ x, w s x * e s x ∂μ)
      (∫ x, b t x * (q t x - e t x) ∂μ) t)
    (hinit : ∀ x, w 0 x * e 0 x = 0) :
    ∀ t ∈ Icc 0 T, (∫ x, w t x * e t x ∂μ) = 0 := by
  let J : ℝ → ℝ := fun t => ∫ x, w t x * e t x ∂μ
  have hanti : AntitoneOn J (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcon
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      apply integral_nonpos
      intro x
      exact mul_nonpos_of_nonneg_of_nonpos (hbn t ht x) (sub_nonpos.mpr (hq t ht x))
  have h0 : J 0 = 0 := by simp [J, hinit]
  intro t ht
  exact le_antisymm ((hanti ⟨le_rfl, hT⟩ ht ht.1).trans_eq h0)
    (integral_nonneg (fun x => mul_nonneg (hwn t ht x) (hen t ht x)))

/-- Vanishing nonnegative continuous energy density against a positive
weight gives pointwise vanishing wherever the weight is positive. -/
theorem energy_vanishes_of_weighted_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {e w : X → ℝ} (hen : ∀ x, 0 ≤ e x) (hwn : ∀ x, 0 ≤ w x)
    (hcont : Continuous (fun x => w x * e x))
    (hi : Integrable (fun x => w x * e x) μ)
    (hzero : (∫ x, w x * e x ∂μ) = 0)
    {x : X} (hx : 0 < w x) : e x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (hwn x) (hen x)) hi).1 hzero
  have hall : (fun x => w x * e x) = 0 :=
    Measure.eq_of_ae_eq hae hcont continuous_zero
  exact (mul_eq_zero.mp (congrFun hall x)).resolve_left hx.ne'


/-- The differentiated fixed-domain integral, obtained from a local
integrable bound on the time derivative. The final equality is the
spatial integration-by-parts identity; it is an explicit hypothesis. -/
theorem weighted_derivative_of_dominated
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t ε : ℝ} (hε : 0 < ε) (G G' : ℝ → X → ℝ) (bound J' : X → ℝ)
    (hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) μ)
    (hi : Integrable (G t) μ) (hm' : AEStronglyMeasurable (G' t) μ)
    (hb : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t ε, ‖G' s x‖ ≤ bound x)
    (hbi : Integrable bound μ)
    (hd : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t ε, HasDerivAt (fun v => G v x) (G' s x) s)
    (hibp : (∫ x, G' t x ∂μ) = ∫ x, J' x ∂μ) :
    HasDerivAt (fun s => ∫ x, G s x ∂μ) (∫ x, J' x ∂μ) t := by
  rw [← hibp]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε hm hi hm' hb hbi hd).2

#print axioms weighted_derivative_of_dominated
#print axioms exists_positive_weight
#print axioms weighted_integral_eq_zero
#print axioms energy_vanishes_of_weighted_integral


section Flux

open Graviton.Axis

/-- Curl of a column from its Cartesian derivative array. The first
index of the array is the differentiation direction. -/
def columnCurl (d : Tensor ℝ) : Vec ℝ :=
  fun i => sum3 fun a => sum3 fun b => eps i a b * d a b

/-- Cross product of two spatial vectors. -/
def cross (b e : Vec ℝ) : Vec ℝ :=
  fun i => sum3 fun a => sum3 fun c => eps i a c * b a * e c

/-- Spatial divergence of the energy flux of a single column, after
applying the product rule. The sign is for `∂ₜE=curl B`. -/
theorem div_cross (b e : Vec ℝ) (db de : Tensor ℝ) :
    sum3 (fun i => cross (db i) e i + cross b (de i) i) =
      dot e (columnCurl db) - dot b (columnCurl de) := by
  simp only [cross, columnCurl, dot, sum3, eps]
  ring

def contract (S T : Tensor ℝ) : ℝ :=
  sum3 (fun i => sum3 (fun j => S i j * T i j))

def symmetricPart (T : Tensor ℝ) : Tensor ℝ :=
  fun i j => (T i j + T j i) / 2

/-- In the energy balance the symmetric part of curl can be replaced
by the full columnwise curl. Thus the symmetric-test weak equations
suffice; separate TT constraints on the difference are unnecessary. -/
theorem contract_symmetricPart (S T : Tensor ℝ) (hS : ∀ i j, S i j = S j i) :
    contract S (symmetricPart T) = contract S T := by
  simp only [contract, symmetricPart, sum3, hS y x, hS z x, hS z y]
  ring


/-- Euclidean squared length in the three spatial coordinates. -/
def sqLength (u : Vec ℝ) : ℝ := sum3 (fun i => u i ^ 2)

private theorem sqLength_nonneg (u : Vec ℝ) : 0 ≤ sqLength u := by
  simp only [sqLength, sum3]
  positivity

private theorem lagrange (u v : Vec ℝ) :
    sqLength (cross u v) + (dot u v)^2 = sqLength u * sqLength v := by
  simp only [sqLength, cross, dot, sum3, eps]
  ring

/-- The absolute energy flux of a column against a covector of norm at
most one is bounded by the column energy. -/
theorem column_flux_le_energy (b e g : Vec ℝ) (hg : sqLength g ≤ 1) :
    |2 * dot g (cross b e)| ≤ sqLength b + sqLength e := by
  have h₁ : (dot g (cross b e))^2 ≤ sqLength g * sqLength (cross b e) := by
    linarith [lagrange g (cross b e), sqLength_nonneg (cross g (cross b e))]
  have h₂ : sqLength (cross b e) ≤ sqLength b * sqLength e := by
    linarith [lagrange b e, sq_nonneg (dot b e)]
  have h₃ : (dot g (cross b e))^2 ≤ sqLength b * sqLength e := h₁.trans
    ((by simpa using mul_le_mul_of_nonneg_right hg (sqLength_nonneg (cross b e)) :
      sqLength g * sqLength (cross b e) ≤ sqLength (cross b e)).trans h₂)
  have hs : 0 ≤ sqLength b + sqLength e := add_nonneg (sqLength_nonneg _) (sqLength_nonneg _)
  have habs : |2 * dot g (cross b e)| ^ 2 ≤ (sqLength b + sqLength e)^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (sqLength b - sqLength e)]
  exact le_of_sq_le_sq habs hs

/-- Full column sum, with the same bound as for one column. -/
theorem flux_le_energy (B E : Tensor ℝ) (g : Vec ℝ) (hg : sqLength g ≤ 1) :
    |sum3 (fun j => 2 * dot g (cross (fun i => B i j) (fun i => E i j)))| ≤
      sum3 (fun j => sqLength (fun i => B i j) + sqLength (fun i => E i j)) := by
  let f : Axis → ℝ := fun j => 2 * dot g (cross (fun i => B i j) (fun i => E i j))
  let q : Axis → ℝ := fun j => sqLength (fun i => B i j) + sqLength (fun i => E i j)
  have h (j : Axis) : |f j| ≤ q j := column_flux_le_energy _ _ _ hg
  change |f x + f y + f z| ≤ q x + q y + q z
  exact (abs_add_le (f x + f y) (f z)).trans
    (add_le_add ((abs_add_le (f x) (f y)).trans (add_le_add (h x) (h y))) (h z))

#print axioms flux_le_energy

end Flux

#print axioms div_cross
#print axioms contract_symmetricPart


section Box
open scoped BigOperators

/-- Fixed rectangular domain: no boundary flux when the weighted field
vanishes on its faces. The domain has no time dependence. -/
theorem integral_box_div_eq_zero {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x, HasFDerivAt F (F' x) x)
    (hi : IntegrableOn (fun x => ∑ i, F' x (Pi.single i 1) i) (Icc a b))
    (hfa : ∀ i (z : Fin n → ℝ), F (Fin.insertNth i (a i) z) i = 0)
    (hfb : ∀ i (z : Fin n → ℝ), F (Fin.insertNth i (b i) z) i = 0) :
    (∫ x in Icc a b, ∑ i, F' x (Pi.single i 1) i) = 0 := by
  rw [integral_divergence_of_hasFDerivAt_off_countable a b hab F F'
    ∅ countable_empty hc (fun x _ => hd x) hi]
  simp [hfa, hfb]

/-- Integration by parts for the derivative of the weighted integrand.
If the product derivative differs from the desired flux expression by
the divergence of a field supported away from the box faces, the extra
term integrates to zero. This is the fixed-domain alternative to a
moving-boundary formula. -/
theorem integral_box_remove_div {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x, HasFDerivAt F (F' x) x)
    (hi : IntegrableOn (fun x => ∑ i, F' x (Pi.single i 1) i) (Icc a b))
    (hfa : ∀ i (z : Fin n → ℝ), F (Fin.insertNth i (a i) z) i = 0)
    (hfb : ∀ i (z : Fin n → ℝ), F (Fin.insertNth i (b i) z) i = 0)
    (G Q : (Fin (n + 1) → ℝ) → ℝ) (hq : IntegrableOn Q (Icc a b))
    (hprod : ∀ x ∈ Icc a b, G x = Q x + ∑ i, F' x (Pi.single i 1) i) :
    (∫ x in Icc a b, G x) = ∫ x in Icc a b, Q x := by
  rw [setIntegral_congr_fun measurableSet_Icc hprod, integral_add hq hi,
    integral_box_div_eq_zero hab F F' hc hd hi hfa hfb, add_zero]

end Box

#print axioms integral_box_div_eq_zero
#print axioms integral_box_remove_div


/-- The scalar factor in the radial derivative is at most light speed. -/
theorem softRadius_speed_le_one {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    r / softRadius r δ ≤ 1 := by
  have hp : 0 < softRadius r δ := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hp, one_mul]
  exact (Real.le_sqrt hr (by positivity)).2 (by nlinarith [sq_nonneg δ])

/-- Data required for an energy identity after integrating by parts.
This records analytic obligations rather than encoding a hidden
assumption of pointwise uniqueness. -/
structure WeightedBalance {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (T : ℝ) (e w : ℝ → X → ℝ) where
  slope : ℝ → X → ℝ
  flux : ℝ → X → ℝ
  slope_nonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ slope t x
  flux_le_energy : ∀ t ∈ Ioo 0 T, ∀ x, flux t x ≤ e t x
  integral_continuous : ContinuousOn (fun t => ∫ x, w t x * e t x ∂μ) (Icc 0 T)
  integral_derivative : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ∫ x, w s x * e s x ∂μ)
    (∫ x, slope t x * (flux t x - e t x) ∂μ) t
  product_continuous : ∀ t ∈ Icc 0 T, Continuous (fun x => w t x * e t x)
  product_integrable : ∀ t ∈ Icc 0 T, Integrable (fun x => w t x * e t x) μ

/-- A weighted local uniqueness criterion on the entire forward open
diamond, with no radial limit. The weight family must satisfy the
fixed-domain balance; this theorem selects one member at the target
point, then applies the integral and pointwise uniqueness results. -/
theorem forward_diamond_of_weighted_balance
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {R T : ℝ} (r : X → ℝ) (e : ℝ → X → ℝ)
    (hr : ∀ x, 0 ≤ r x) (he : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e t x)
    (hinit : ∀ x, r x < R → e 0 x = 0)
    (hbal : ∀ ρ < R, ∀ δ > 0, WeightedBalance μ T e
      (fun t x => interiorWeight (ρ - t - softRadius (r x) δ)))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : X} (hx : t + r x < R) :
    e t x = 0 := by
  obtain ⟨ρ, δ, hρ, hδ, hwx⟩ := exists_positive_weight (hr x) hx
  let w := fun s y => interiorWeight (ρ - s - softRadius (r y) δ)
  let B := hbal ρ hρ δ hδ
  have hwn (s : ℝ) (y : X) : 0 ≤ w s y := sq_nonneg _
  have hi (y : X) : w 0 y * e 0 y = 0 := by
    by_cases hy : r y < R
    · rw [hinit y hy, mul_zero]
    · have hs : r y ≤ softRadius (r y) δ :=
        (Real.le_sqrt (hr y) (by positivity)).2 (by nlinarith [sq_nonneg δ])
      have hz : ρ - 0 - softRadius (r y) δ ≤ 0 := by linarith [le_of_not_gt hy]
      simp only [w, interiorWeight, max_eq_left hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  have hz := weighted_integral_eq_zero (ht.1.trans ht.2) e w B.slope B.flux
    he (fun s _ y => hwn s y) B.slope_nonneg B.flux_le_energy
    B.integral_continuous B.integral_derivative hi t ht
  exact energy_vanishes_of_weighted_integral (he t ht) (hwn t)
    (B.product_continuous t ht) (B.product_integrable t ht) hz hwx

#print axioms softRadius_speed_le_one
#print axioms forward_diamond_of_weighted_balance

end Graviton.LocalEnergy
