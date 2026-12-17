import LocalEnergy

/-! Pointwise energy conservation for smooth real, symmetric electric and
magnetic curvature fields in the flat first-order system. The proof uses
ordinary time and Cartesian derivatives of the fields. -/

noncomputable section

open Graviton.Axis Filter
open scoped Topology

namespace Graviton.CurvatureEnergy

open LocalEnergy

/-- Spatial coordinates in the same three axes as the tensor indices. -/
abbrev Position := Axis → ℝ

/-- Real electric or magnetic tensor field on flat spacetime. -/
abbrev Field := ℝ → Position → Tensor ℝ

/-- An array of three directional derivative tensors, indexed first by
the differentiation direction. -/
abbrev SpatialJet := Axis → Tensor ℝ

def axisUnit (i : Axis) : Position := Pi.single i 1

def energy (E B : Tensor ℝ) : ℝ := contract E E + contract B B

def flux (E B : Tensor ℝ) (i : Axis) : ℝ :=
  2 * sum3 (fun j => cross (fun a => B a j) (fun a => E a j) i)

def curl (d : SpatialJet) : Tensor ℝ :=
  fun i j => columnCurl (fun a b => d a b j) i

def fluxJet (E B : Tensor ℝ) (dE dB : SpatialJet) (i : Axis) : ℝ :=
  2 * sum3 (fun j =>
    cross (fun a => dB i a j) (fun a => E a j) i +
    cross (fun a => B a j) (fun a => dE i a j) i)

/-- The divergence of the bilinear flux after the spatial product rule. -/
theorem sum_fluxJet (E B : Tensor ℝ) (dE dB : SpatialJet) :
    sum3 (fluxJet E B dE dB) =
      2 * (contract E (curl dB) - contract B (curl dE)) := by
  have hc (j : Axis) := div_cross (fun a => B a j) (fun a => E a j)
    (fun a b => dB a b j) (fun a b => dE a b j)
  simp only [fluxJet, contract, curl, sum3, dot] at *
  linear_combination 2 * hc x + 2 * hc y + 2 * hc z

private theorem hasDerivAt_sum3 {f : Axis → ℝ → ℝ} {f' : Axis → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s => sum3 (fun i => f i s)) (sum3 f') t :=
  ((h x).add (h y)).add (h z)

private theorem hasDerivAt_contract_self {S : ℝ → Tensor ℝ} {S' : Tensor ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivAt (fun s => S s i j) (S' i j) t) :
    HasDerivAt (fun s => contract (S s) (S s)) (2 * contract (S t) S') t := by
  have h₁ (i j : Axis) :
      HasDerivAt (fun s => S s i j * S s i j) (2 * (S t i j * S' i j)) t := by
    convert (h i j).mul (h i j) using 1; ring
  convert hasDerivAt_sum3 (fun i => hasDerivAt_sum3 (h₁ i)) using 1
  simp only [contract, sum3]
  ring

private theorem hasDerivAt_cross {X Y : ℝ → Vec ℝ} {X' Y' : Vec ℝ} {t : ℝ}
    (hX : ∀ a, HasDerivAt (fun s => X s a) (X' a) t)
    (hY : ∀ a, HasDerivAt (fun s => Y s a) (Y' a) t) (i : Axis) :
    HasDerivAt (fun s => cross (X s) (Y s) i)
      (cross X' (Y t) i + cross (X t) Y' i) t := by
  have h (a b : Axis) :
      HasDerivAt (fun s => eps i a b * X s a * Y s b)
        (eps i a b * X' a * Y t b + eps i a b * X t a * Y' b) t := by
    exact ((hX a).const_mul (eps i a b)).mul (hY b)
  convert hasDerivAt_sum3 (fun a => hasDerivAt_sum3 (h a)) using 1
  simp only [cross, sum3]
  ring

/-- Time and spatial derivatives at a given spacetime point. The evolution
equation imposes only symmetric curl, not divergence or trace constraints. -/
structure SymmetricSystemAt (E B : Field) (t : ℝ) (p : Position) where
  dE : SpatialJet
  dB : SpatialJet
  symmE : ∀ i j, E t p i j = E t p j i
  symmB : ∀ i j, B t p i j = B t p j i
  spaceE : ∀ a i j, HasDerivAt (fun s : ℝ => E t (p + s • axisUnit a) i j) (dE a i j) 0
  spaceB : ∀ a i j, HasDerivAt (fun s : ℝ => B t (p + s • axisUnit a) i j) (dB a i j) 0
  timeE : ∀ i j, HasDerivAt (fun s => E s p i j) (symmetricPart (curl dB) i j) t
  timeB : ∀ i j, HasDerivAt (fun s => B s p i j) (-symmetricPart (curl dE) i j) t

theorem flux_spatial_derivative {E B : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B t p) (i : Axis) :
    HasDerivAt (fun s : ℝ => flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i)
      (fluxJet (E t p) (B t p) h.dE h.dB i) 0 := by
  have hc (j : Axis) := hasDerivAt_cross
    (fun a => h.spaceB i a j) (fun a => h.spaceE i a j) i
  simpa [flux, fluxJet] using (hasDerivAt_sum3 hc).const_mul 2

/-- The actual time derivative of the energy equals the Cartesian
divergence of the actual flux, with the sign fixed by the free equations. -/
theorem curvature_energy_balance {E B : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B t p) :
    HasDerivAt (fun s => energy (E s p) (B s p))
      (sum3 (fun i =>
        deriv (fun s : ℝ => flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i) 0)) t := by
  have he := hasDerivAt_contract_self h.timeE
  have hb := hasDerivAt_contract_self h.timeB
  have hneg : contract (B t p) (fun i j => -symmetricPart (curl h.dE) i j) =
      -contract (B t p) (symmetricPart (curl h.dE)) := by
    simp only [contract, sum3]
    ring
  have hd (i : Axis) := (flux_spatial_derivative h i).deriv
  simp_rw [hd]
  rw [sum_fluxJet]
  convert he.add hb using 1
  rw [hneg, contract_symmetricPart _ _ h.symmE, contract_symmetricPart _ _ h.symmB]
  ring

/-- The flux inequality in exactly the tensor convention of the
pointwise balance theorem. -/
theorem curvature_flux_le_energy (E B : Tensor ℝ) (g : Vec ℝ) (hg : sqLength g ≤ 1) :
    |dot g (flux E B)| ≤ energy E B := by
  have hh := flux_le_energy B E g hg
  have hf : dot g (flux E B) =
      sum3 (fun j => 2 * dot g (cross (fun i => B i j) (fun i => E i j))) := by
    simp only [dot, flux, sum3]
    ring
  rw [hf]
  convert hh using 1
  simp only [energy, contract, sqLength, sum3]
  ring

#print axioms curvature_energy_balance
#print axioms curvature_flux_le_energy


/-- Local product rule for the weighted curvature energy. The derivative
of the time weight is `-b` and its spatial derivative is `-b*g`.
The divergence is that of the weighted flux, not the original flux. -/
theorem weighted_curvature_balance {E B : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B t p) (W : ℝ → Position → ℝ) (b : ℝ) (g : Vec ℝ)
    (ht : HasDerivAt (fun s => W s p) (-b) t)
    (hx : ∀ i, HasDerivAt (fun s : ℝ => W t (p + s • axisUnit i)) (-b * g i) (0 : ℝ)) :
    HasDerivAt (fun s => W s p * energy (E s p) (B s p))
      (b * (dot g (flux (E t p) (B t p)) - energy (E t p) (B t p)) +
        sum3 (fun i => deriv (fun s : ℝ =>
          W t (p + s • axisUnit i) *
            flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i) 0)) t := by
  have hs (i : Axis) : deriv (fun s : ℝ => W t (p + s • axisUnit i) *
      flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i) 0 =
      (-b * g i) * flux (E t p) (B t p) i +
        W t p * fluxJet (E t p) (B t p) h.dE h.dB i := by
    simpa using ((hx i).mul (flux_spatial_derivative h i)).deriv
  have he := curvature_energy_balance h
  have hd (i : Axis) := (flux_spatial_derivative h i).deriv
  simp_rw [hd] at he
  simp_rw [hs]
  convert ht.mul he using 1
  simp only [dot, sum3]
  ring

/-- After removal of the divergence, the weighted production term is
nonpositive for an inward radial gradient of norm at most one. -/
theorem curvature_weight_production_nonpos (E B : Tensor ℝ) (g : Vec ℝ)
    (hg : sqLength g ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    b * (dot g (flux E B) - energy E B) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr
    ((le_abs_self _).trans (curvature_flux_le_energy E B g hg)))

#print axioms weighted_curvature_balance
#print axioms curvature_weight_production_nonpos


/-- The squared positive part is differentiable even where the weight
switches off. Its derivative there is zero. -/
theorem hasDerivAt_interiorWeight (s : ℝ) :
    HasDerivAt interiorWeight (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hn | rfl | hp
  · rw [max_eq_left hn.le, mul_zero]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with v hv
    simp [interiorWeight, max_eq_left hv.le]
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have hs : (fun v : ℝ => (interiorWeight v - interiorWeight 0) / (v - 0)) =
        fun v => max 0 v := by
      funext v
      by_cases hv : 0 < v
      · simp only [interiorWeight, max_eq_right hv.le, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero]
        rw [pow_two, mul_div_cancel_right₀ _ hv.ne']
      · simp [interiorWeight, max_eq_left (le_of_not_gt hv)]
    rw [hs]
    have hc : ContinuousAt (fun v : ℝ => max 0 v) 0 :=
      (continuous_const.max continuous_id).continuousAt
    have hcw := hc.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    simpa [ContinuousWithinAt] using hcw
  · rw [max_eq_right hp.le]
    apply (by simpa [mul_comm] using (hasDerivAt_id s).pow 2 :
      HasDerivAt (fun v : ℝ => v^2) (2 * s) s).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with v hv
    simp [interiorWeight, max_eq_right hv.le]

def radius (δ : ℝ) (p : Position) : ℝ := Real.sqrt (sqLength p + δ^2)

def radialGradient (δ : ℝ) (p : Position) : Vec ℝ :=
  fun i => p i / radius δ p

private theorem radius_pos {δ : ℝ} (hδ : 0 < δ) (p : Position) :
    0 < radius δ p := by
  apply Real.sqrt_pos.2
  have h : 0 ≤ sqLength p := by simp only [sqLength, sum3]; positivity
  positivity

private theorem hasDerivAt_radius {δ : ℝ} (hδ : 0 < δ) (p : Position) (i : Axis) :
    HasDerivAt (fun s : ℝ => radius δ (p + s • axisUnit i))
      (radialGradient δ p i) (0 : ℝ) := by
  have hl (a : Axis) : HasDerivAt (fun s : ℝ => (p + s • axisUnit i) a)
      (axisUnit i a) (0 : ℝ) := by
    change HasDerivAt (fun s : ℝ => p a + s * axisUnit i a) (axisUnit i a) (0 : ℝ)
    simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using
      ((hasDerivAt_const (0 : ℝ) (p a)).add ((hasDerivAt_id (0 : ℝ)).mul_const (axisUnit i a)))
  have hh (a : Axis) : HasDerivAt (fun s : ℝ => ((p + s • axisUnit i) a)^2)
      (2 * (p a * axisUnit i a)) (0 : ℝ) := by
    simpa [mul_assoc] using (hl a).pow 2
  have hh' : HasDerivAt (fun s : ℝ => sqLength (p + s • axisUnit i) + δ^2)
      (2 * p i) (0 : ℝ) := by
    cases i <;> simpa [sqLength, sum3, axisUnit, Pi.single_apply, mul_assoc] using
      (hasDerivAt_sum3 hh).add_const (δ^2)
  have hp' : sqLength (p + (0 : ℝ) • axisUnit i) + δ^2 ≠ 0 := by
    have hn : 0 ≤ sqLength p := by simp only [sqLength, sum3]; positivity
    simp only [zero_smul, add_zero]
    positivity
  convert hh'.sqrt hp' using 1
  simp only [zero_smul, add_zero, radialGradient, radius]
  ring

theorem radialGradient_bound {δ : ℝ} (hδ : 0 < δ) (p : Position) :
    sqLength (radialGradient δ p) ≤ 1 := by
  have hn : 0 ≤ sqLength p := by simp only [sqLength, sum3]; positivity
  have hr : radius δ p ^ 2 = sqLength p + δ^2 := Real.sq_sqrt (by positivity)
  have he : sqLength (radialGradient δ p) = sqLength p / (radius δ p)^2 := by
    simp only [sqLength, radialGradient, sum3, div_pow, add_div]
  rw [he, hr, div_le_iff₀ (by positivity), one_mul]
  linarith [sq_nonneg δ]

def coneWeight (ρ δ : ℝ) (t : ℝ) (p : Position) : ℝ :=
  interiorWeight (ρ - t - radius δ p)

def coneWeightSlope (ρ δ : ℝ) (t : ℝ) (p : Position) : ℝ :=
  2 * max 0 (ρ - t - radius δ p)

/-- The concrete inward cone cutoff satisfies the field-level weighted
balance, with its normalized spatial gradient. -/
theorem cone_weighted_balance {E B : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B t p) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun s => coneWeight ρ δ s p * energy (E s p) (B s p))
      (coneWeightSlope ρ δ t p *
          (dot (radialGradient δ p) (flux (E t p) (B t p)) - energy (E t p) (B t p)) +
        sum3 (fun i => deriv (fun s : ℝ => coneWeight ρ δ t (p + s • axisUnit i) *
          flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i) 0)) t := by
  let hχ := hasDerivAt_interiorWeight (ρ - t - radius δ p)
  apply weighted_curvature_balance h
  · have hh := (((hasDerivAt_id t).const_sub ρ).sub_const (radius δ p))
    simpa [coneWeight, coneWeightSlope, Function.comp_def] using hχ.comp t hh
  · intro i
    have hh := (hasDerivAt_radius hδ p i).const_sub (ρ - t)
    have hc := hasDerivAt_interiorWeight (ρ - t - radius δ (p + (0 : ℝ) • axisUnit i))
    simpa [coneWeight, coneWeightSlope, Function.comp_def, mul_neg, neg_mul] using hc.comp 0 hh

#print axioms hasDerivAt_interiorWeight
#print axioms radialGradient_bound
#print axioms cone_weighted_balance


private theorem symmCurl_sub (U V : SpatialJet) (i j : Axis) :
    symmetricPart (curl (U - V)) i j =
      symmetricPart (curl U) i j - symmetricPart (curl V) i j := by
  simp only [symmetricPart, curl, columnCurl, sum3, Pi.sub_apply]
  ring

/-- The actual difference of two smooth symmetric curvature fields obeys
the same equation and therefore the same cone-weight identity. -/
def SymmetricSystemAt.sub {E B E' B' : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B t p) (h' : SymmetricSystemAt E' B' t p) :
    SymmetricSystemAt (E - E') (B - B') t p where
  dE := h.dE - h'.dE
  dB := h.dB - h'.dB
  symmE i j := congrArg₂ (· - ·) (h.symmE i j) (h'.symmE i j)
  symmB i j := congrArg₂ (· - ·) (h.symmB i j) (h'.symmB i j)
  spaceE a i j := (h.spaceE a i j).sub (h'.spaceE a i j)
  spaceB a i j := (h.spaceB a i j).sub (h'.spaceB a i j)
  timeE i j := by
    rw [symmCurl_sub]
    exact (h.timeE i j).sub (h'.timeE i j)
  timeB i j := by
    rw [symmCurl_sub, neg_sub]
    simpa only [neg_sub_neg] using (h.timeB i j).sub (h'.timeB i j)

theorem energy_nonneg (E B : Tensor ℝ) : 0 ≤ energy E B := by
  simp only [energy, contract, sum3, ← sq]
  positivity

private theorem contract_self_nonneg (E : Tensor ℝ) : 0 ≤ contract E E := by
  simp only [contract, sum3, ← sq]
  positivity

private theorem contract_self_eq_zero (E : Tensor ℝ) (h : contract E E = 0) : E = 0 := by
  have hi (i : Axis) : 0 ≤ sum3 (fun j => E i j ^ 2) := by simp only [sum3]; positivity
  have hall (i : Axis) : sum3 (fun j => E i j ^ 2) = 0 := by
    have hx := hi x
    have hy := hi y
    have hz := hi z
    have hs : sum3 (fun i => sum3 (fun j => E i j ^ 2)) = 0 := by
      simpa only [contract, ← sq] using h
    cases i <;> (simp only [sum3] at *; linarith)
  funext i j
  have hs := hall i
  have hj : E i j ^ 2 = 0 := by
    cases j <;> simp only [sum3] at hs <;>
      nlinarith [sq_nonneg (E i x), sq_nonneg (E i y), sq_nonneg (E i z)]
  exact pow_eq_zero hj

/-- Zero energy of the difference identifies both tensor fields. -/
theorem fields_eq_of_energy_sub_zero {E B E' B' : Tensor ℝ}
    (h : energy (E - E') (B - B') = 0) : E = E' ∧ B = B' := by
  unfold energy at h
  have he := contract_self_nonneg (E - E')
  have hb := contract_self_nonneg (B - B')
  exact ⟨sub_eq_zero.mp (contract_self_eq_zero _ (by linarith)),
    sub_eq_zero.mp (contract_self_eq_zero _ (by linarith))⟩

#print axioms SymmetricSystemAt.sub
#print axioms fields_eq_of_energy_sub_zero


/-- Conditional local comparison on the forward diamond. The only
analytic input here is the weighted integral balance for the concrete
difference energy; the conclusion is equality of both curvature fields. -/
theorem curvature_eq_on_forward_diamond
    {μ : MeasureTheory.Measure Position} [μ.IsOpenPosMeasure]
    {R T : ℝ} (E B E' B' : Field)
    (hinit : ∀ p, Real.sqrt (sqLength p) < R →
      E 0 p = E' 0 p ∧ B 0 p = B' 0 p)
    (hbalance : ∀ ρ < R, ∀ δ > 0, WeightedBalance μ T
      (fun t p => energy (E t p - E' t p) (B t p - B' t p))
      (coneWeight ρ δ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {p : Position}
    (hp : t + Real.sqrt (sqLength p) < R) :
    E t p = E' t p ∧ B t p = B' t p := by
  apply fields_eq_of_energy_sub_zero
  apply forward_diamond_of_weighted_balance (μ := μ) (R := R)
    (fun p => Real.sqrt (sqLength p))
    (fun t p => energy (E t p - E' t p) (B t p - B' t p))
    (fun _ => Real.sqrt_nonneg _) (fun _ _ _ => energy_nonneg _ _) _ _ ht hp
  · intro q hq
    obtain ⟨he, hb⟩ := hinit q hq
    simp [he, hb, energy, contract, sum3]
  · intro ρ hρ δ hδ
    have hh : (fun t (q : Position) =>
        interiorWeight (ρ - t - softRadius (Real.sqrt (sqLength q)) δ)) =
        coneWeight ρ δ := by
      funext s q
      have hq : 0 ≤ sqLength q := by simp only [sqLength, sum3]; positivity
      simp [coneWeight, softRadius, radius, Real.sq_sqrt hq]
    rw [hh]
    exact hbalance ρ hρ δ hδ

#print axioms curvature_eq_on_forward_diamond

end Graviton.CurvatureEnergy
