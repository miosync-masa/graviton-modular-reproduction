import CurvatureEnergy

/-! Fixed-box integration of a pointwise weighted curvature balance. -/
noncomputable section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace Graviton.CurvatureIntegral

open LocalEnergy CurvatureEnergy Graviton.Axis

/-- On a fixed compact set the derivative can be integrated whenever it
is jointly continuous on a time neighborhood. The compactness bound is
constructed here, not an additional integrable domination assumption. -/
theorem hasDerivAt_setIntegral_of_continuous
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (G D : ℝ → X → ℝ) (hG : Continuous (Function.uncurry G))
    (Dcon : Continuous (Function.uncurry D)) {t : ℝ}
    (hd : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, HasDerivAt (fun v => G v x) (D s x) s) :
    HasDerivAt (fun s => ∫ x in K, G s x ∂μ) (∫ x in K, D t x ∂μ) t := by
  let ν := μ.restrict K
  have hm (s : ℝ) : Continuous (G s) := hG.comp (continuous_const.prodMk continuous_id)
  have hm' : Continuous (D t) := Dcon.comp (continuous_const.prodMk continuous_id)
  have hC : IsCompact (Icc (t-1) (t+1) ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn Dcon.continuousOn
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (hK.measure_lt_top (μ := μ))⟩
  have hae : ∀ᵐ x ∂ν, x ∈ K := ae_restrict_mem hK.measurableSet
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hd
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (ε := min ε 1) (bound := fun _ => M) (lt_min hε zero_lt_one)
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    ((hm t).continuousOn.integrableOn_compact hK) hm'.aestronglyMeasurable
    ?_ (integrable_const M) ?_).2
  · filter_upwards [hae] with x hx
    intro s hs
    have hh : s ∈ Icc (t-1) (t+1) := by
      have h' : s ∈ Metric.ball t 1 := Metric.ball_subset_ball (min_le_right _ _) hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h'
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    exact hM (s,x) ⟨hh,hx⟩
  · exact hae.mono fun x hx s hs => hsub (Metric.ball_subset_ball (min_le_left _ _) hs) x hx

/-- One closed box, with the evolution identity and zero-face condition
on the concrete weighted flux. -/
theorem fixed_box_energy_derivative
    {n : ℕ} {a b : Fin (n+1) → ℝ} (hab : a ≤ b)
    (G Q : ℝ → (Fin (n+1) → ℝ) → ℝ)
    (F : ℝ → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ))
    (F' : ℝ → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ))
    (hcG : Continuous (Function.uncurry G)) (hcQ : Continuous (Function.uncurry Q))
    (hcF : ∀ s, Continuous (F s)) (hcF' : Continuous (Function.uncurry F'))
    (hx : ∀ s x, HasFDerivAt (F s) (F' s x) x)
    (s : ℝ)
    (ht : ∀ᶠ v in 𝓝 s, ∀ x ∈ Icc a b, HasDerivAt (fun t => G t x)
      (Q v x + ∑ i, F' v x (Pi.single i 1) i) v)
    (hfa : ∀ i (z : Fin n → ℝ), F s (Fin.insertNth i (a i) z) i = 0)
    (hfb : ∀ i (z : Fin n → ℝ), F s (Fin.insertNth i (b i) z) i = 0) :
    HasDerivAt (fun v => ∫ x in Icc a b, G v x)
      (∫ x in Icc a b, Q s x) s := by
  let Δ : ℝ → (Fin (n+1) → ℝ) → ℝ := fun t x => ∑ i, F' t x (Pi.single i 1) i
  have hcΔ : Continuous (Function.uncurry Δ) := by
    unfold Δ Function.uncurry
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (hcF'.clm_apply continuous_const)
  have hQΔ : Continuous (Function.uncurry (fun t x => Q t x + Δ t x)) := hcQ.add hcΔ
  have hh := hasDerivAt_setIntegral_of_continuous (μ := volume) isCompact_Icc
    G (fun t x => Q t x + Δ t x) hcG hQΔ ht (t := s)
  have hΔi : IntegrableOn (Δ s) (Icc a b) :=
    (hcΔ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hQi : IntegrableOn (Q s) (Icc a b) :=
    (hcQ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hz := integral_box_div_eq_zero hab (F s) (F' s) (hcF s).continuousOn
    (hx s) hΔi hfa hfb
  change (∫ x in Icc a b, Δ s x) = 0 at hz
  rw [integral_add hQi hΔi, hz, add_zero] at hh
  exact hh

#print axioms hasDerivAt_setIntegral_of_continuous
#print axioms fixed_box_energy_derivative


/-- The same coordinate ordering used for the Cartesian curl. -/
def axisFin : Axis ≃ Fin 3 where
  toFun i := match i with | x => 0 | y => 1 | z => 2
  invFun k := ![x,y,z] k
  left_inv i := by cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

def fromBox (p : Fin 3 → ℝ) : Position := fun i => p (axisFin i)

private theorem fromBox_line (p : Fin 3 → ℝ) (s : ℝ) (i : Axis) :
    fromBox (p + s • (Pi.single (axisFin i) 1 : Fin 3 → ℝ)) = fromBox p + s • axisUnit i := by
  funext j
  simp only [fromBox, Pi.add_apply, Pi.smul_apply, axisUnit, Pi.single_apply, axisFin.injective.eq_iff]

private theorem sum3_as_fin (f : Axis → ℝ) :
    sum3 f = ∑ i : Fin 3, f (axisFin.symm i) := by
  simp [sum3, Fin.sum_univ_succ, axisFin, add_assoc]

def boxDensity (E B : Field) (ρ δ : ℝ) (t : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  coneWeight ρ δ t (fromBox p) * energy (E t (fromBox p)) (B t (fromBox p))

def boxFlux (E B : Field) (ρ δ : ℝ) (t : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  coneWeight ρ δ t (fromBox p) * flux (E t (fromBox p)) (B t (fromBox p)) (axisFin.symm i)

def boxProduction (E B : Field) (ρ δ : ℝ) (t : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  coneWeightSlope ρ δ t (fromBox p) *
    (dot (radialGradient δ (fromBox p)) (flux (E t (fromBox p)) (B t (fromBox p))) -
      energy (E t (fromBox p)) (B t (fromBox p)))

theorem boxProduction_nonpos (E B : Field) (ρ δ t : ℝ) (hδ : 0 < δ) (p : Fin 3 → ℝ) :
    boxProduction E B ρ δ t p ≤ 0 :=
  curvature_weight_production_nonpos _ _ _ (radialGradient_bound hδ _) (by unfold coneWeightSlope; positivity)

private theorem boxFlux_line_derivative {E B : Field} {ρ δ t : ℝ} {p : Fin 3 → ℝ}
    {F' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hF' : HasFDerivAt (boxFlux E B ρ δ t) F' p) (i : Axis) :
    deriv (fun s : ℝ => coneWeight ρ δ t (fromBox p + s • axisUnit i) *
      flux (E t (fromBox p + s • axisUnit i)) (B t (fromBox p + s • axisUnit i)) i) 0 =
      F' (Pi.single (axisFin i) 1) (axisFin i) := by
  let u : Fin 3 → ℝ := Pi.single (axisFin i) 1
  have hl : HasDerivAt (fun s : ℝ => p + s • u) u (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (axisFin i)
  have heval := L.hasFDerivAt.comp p hF'
  have h := heval.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simpa [u, L, Function.comp_def, boxFlux, fromBox_line] using h.deriv


/-- Only these unweighted derivatives are needed where the cutoff is
zero. No field equation is used there. -/
structure BareDifferentiable (E B : Field) : Prop where
  time : ∀ t p, DifferentiableAt ℝ (fun s => energy (E s p) (B s p)) t
  spatial : ∀ t p i, DifferentiableAt ℝ (fun s : ℝ =>
    flux (E t (p + s • axisUnit i)) (B t (p + s • axisUnit i)) i) (0 : ℝ)

private theorem boxDensity_time_outside {E B : Field} {ρ δ t : ℝ} {p : Fin 3 → ℝ}
    (hbare : BareDifferentiable E B) (h : ρ - t - radius δ (fromBox p) ≤ 0) :
    HasDerivAt (fun s => boxDensity E B ρ δ s p) 0 t := by
  have hw := (hasDerivAt_interiorWeight (ρ - t - radius δ (fromBox p))).comp t
    (((hasDerivAt_id t).const_sub ρ).sub_const (radius δ (fromBox p)))
  have hout : HasDerivAt (fun s => coneWeight ρ δ s (fromBox p)) 0 t := by
    simpa [coneWeight, Function.comp_def, max_eq_left h] using hw
  simpa [boxDensity, coneWeight, interiorWeight, max_eq_left h] using
    hout.mul (hbare.time t (fromBox p)).hasDerivAt

private theorem boxFlux_spatial_outside {E B : Field} {ρ δ t : ℝ} {p : Fin 3 → ℝ}
    (hδ : 0 < δ) (hbare : BareDifferentiable E B)
    (h : ρ - t - radius δ (fromBox p) ≤ 0) (i : Axis) :
    deriv (fun s : ℝ => coneWeight ρ δ t (fromBox p + s • axisUnit i) *
      flux (E t (fromBox p + s • axisUnit i)) (B t (fromBox p + s • axisUnit i)) i) 0 = 0 := by
  have hw := (hasDerivAt_interiorWeight
    (ρ - t - radius δ (fromBox p + (0 : ℝ) • axisUnit i))).comp (0 : ℝ)
      ((hasDerivAt_radius hδ (fromBox p) i).const_sub (ρ - t))
  have hout : HasDerivAt (fun s : ℝ => coneWeight ρ δ t (fromBox p + s • axisUnit i)) 0 (0 : ℝ) := by
    simpa [coneWeight, Function.comp_def, max_eq_left h] using hw
  have hh := (hout.mul (hbare.spatial t (fromBox p) i).hasDerivAt).deriv
  simpa [coneWeight, interiorWeight, max_eq_left h] using hh

/-- The integral formula with the concrete cone density, flux and
production term. The inputs are continuity and an ordinary spatial
Fréchet derivative of the weighted flux. -/
theorem curvature_box_integral_derivative {E B : Field} {ρ δ : ℝ} (hδ : 0 < δ)
    {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (F' : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hcG : Continuous (Function.uncurry (boxDensity E B ρ δ)))
    (hcQ : Continuous (Function.uncurry (boxProduction E B ρ δ)))
    (hcF' : Continuous (Function.uncurry F'))
    (hx : ∀ s p, HasFDerivAt (boxFlux E B ρ δ s) (F' s p) p)
    (hbare : BareDifferentiable E B) {t : ℝ}
    (hPDE : ∀ᶠ s in 𝓝 t, ∀ p ∈ Icc a b, 0 < ρ - s - radius δ (fromBox p) →
      Nonempty (SymmetricSystemAt E B s (fromBox p)))
    (hfa : ∀ i (z : Fin 2 → ℝ), boxFlux E B ρ δ t (Fin.insertNth i (a i) z) i = 0)
    (hfb : ∀ i (z : Fin 2 → ℝ), boxFlux E B ρ δ t (Fin.insertNth i (b i) z) i = 0) :
    HasDerivAt (fun v => ∫ p in Icc a b, boxDensity E B ρ δ v p)
      (∫ p in Icc a b, boxProduction E B ρ δ t p) t := by
  apply fixed_box_energy_derivative hab _ _ (boxFlux E B ρ δ) F' hcG hcQ
    (fun s => continuous_iff_continuousAt.2 fun p => (hx s p).continuousAt)
    hcF' hx t _ hfa hfb
  filter_upwards [hPDE] with s hs
  intro p hp
  by_cases hpos : 0 < ρ - s - radius δ (fromBox p)
  · obtain ⟨h₁⟩ := hs p hp hpos
    have h := cone_weighted_balance h₁ ρ hδ
    simp_rw [boxFlux_line_derivative (hx s p)] at h
    rw [sum3_as_fin] at h
    simpa [boxDensity, boxProduction] using h
  · have h := le_of_not_gt hpos
    have hsum (i : Fin 3) : F' s p (Pi.single i 1) i = 0 := by
      simpa using (boxFlux_line_derivative (hx s p) (axisFin.symm i)).symm.trans
        (boxFlux_spatial_outside hδ hbare h (axisFin.symm i))
    simpa [boxProduction, coneWeightSlope, max_eq_left h, hsum] using boxDensity_time_outside hbare h

#print axioms curvature_box_integral_derivative


/-- A nonnegative continuous density with zero box integral vanishes in
the interior. Null boundaries and surface measures are not used. -/
private theorem box_density_zero
    {a b : Fin 3 → ℝ} {G : (Fin 3 → ℝ) → ℝ}
    (hc : Continuous G) (hn : ∀ p, 0 ≤ G p)
    (hz : (∫ p in Icc a b, G p) = 0) {p : Fin 3 → ℝ}
    (hp : p ∈ interior (Icc a b)) : G p = 0 := by
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).1 hz
  have hh := ae_restrict_of_ae_restrict_of_subset interior_subset hae
  exact Measure.eqOn_open_of_ae_eq hh isOpen_interior hc.continuousOn continuousOn_const hp

/-- If the initial weighted density is zero and the boundary flux
vanishes during the time interval, the concrete difference energy is
zero at every interior point where the cone weight is positive. -/
theorem curvature_box_vanishes {E B : Field} {ρ δ T : ℝ} (hδ : 0 < δ)
    {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (F' : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hcG : Continuous (Function.uncurry (boxDensity E B ρ δ)))
    (hcQ : Continuous (Function.uncurry (boxProduction E B ρ δ)))
    (hcF' : Continuous (Function.uncurry F'))
    (hx : ∀ s p, HasFDerivAt (boxFlux E B ρ δ s) (F' s p) p)
    (hbare : BareDifferentiable E B)
    (hPDE : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ p ∈ Icc a b,
      0 < ρ - s - radius δ (fromBox p) → Nonempty (SymmetricSystemAt E B s (fromBox p)))
    (hfa : ∀ t ∈ Icc 0 T, ∀ i (z : Fin 2 → ℝ), boxFlux E B ρ δ t (Fin.insertNth i (a i) z) i = 0)
    (hfb : ∀ t ∈ Icc 0 T, ∀ i (z : Fin 2 → ℝ), boxFlux E B ρ δ t (Fin.insertNth i (b i) z) i = 0)
    (h0 : ∀ p ∈ Icc a b, boxDensity E B ρ δ 0 p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {p : Fin 3 → ℝ} (hp : p ∈ interior (Icc a b))
    (hw : 0 < coneWeight ρ δ t (fromBox p)) :
    energy (E t (fromBox p)) (B t (fromBox p)) = 0 := by
  let G := boxDensity E B ρ δ
  let J := fun s => ∫ z in Icc a b, G s z
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt J (∫ z in Icc a b, boxProduction E B ρ δ s z) s :=
    curvature_box_integral_derivative hδ hab F' hcG hcQ hcF' hx hbare (hPDE s hs) (hfa s hs) (hfb s hs)
  have hanti : AntitoneOn J (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).deriv]
      exact integral_nonpos fun q => boxProduction_nonpos E B ρ δ s hδ q
  have hi : J 0 = 0 := by
    unfold J G
    rw [setIntegral_congr_fun measurableSet_Icc h0]
    simp
  have hn (s : ℝ) (q : Fin 3 → ℝ) : 0 ≤ G s q :=
    mul_nonneg (sq_nonneg _) (energy_nonneg _ _)
  have hz : J t = 0 := le_antisymm
    ((hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans_eq hi) (integral_nonneg (hn t))
  have hg : Continuous (G t) := hcG.comp (continuous_const.prodMk continuous_id)
  have he := box_density_zero hg (hn t) hz hp
  exact (mul_eq_zero.mp he).resolve_left hw.ne'

#print axioms curvature_box_vanishes


private theorem coord_le_size (p : Fin 3 → ℝ) (i : Fin 3) :
    |p i| ≤ Real.sqrt (sqLength (fromBox p)) := by
  have hn : 0 ≤ sqLength (fromBox p) := by
    simp only [sqLength, sum3]
    positivity
  apply (Real.le_sqrt (abs_nonneg _) hn).2
  rw [sq_abs]
  let j := axisFin.symm i
  have he : p i = fromBox p j := by simp [fromBox, j]
  rw [he]
  unfold sqLength sum3
  cases j <;> nlinarith [sq_nonneg (fromBox p x), sq_nonneg (fromBox p y),
    sq_nonneg (fromBox p z)]

private theorem size_le_radius (p : Position) (δ : ℝ) :
    Real.sqrt (sqLength p) ≤ radius δ p :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])

private theorem boxFlux_zero_of_coord {E B : Field} {ρ δ t : ℝ} {p : Fin 3 → ℝ}
    {i : Fin 3} (ht : 0 ≤ t) (hi : ρ ≤ |p i|) : boxFlux E B ρ δ t p i = 0 := by
  have hr := hi.trans ((coord_le_size p i).trans (size_le_radius (fromBox p) δ))
  have hz : ρ - t - radius δ (fromBox p) ≤ 0 := by linarith
  simp [boxFlux, coneWeight, interiorWeight, max_eq_left hz]

/-- Joint regularity of the fixed-box quantities. These hypotheses are
ordinary continuity and spatial differentiability, not balance laws. -/
structure ConeRegularity (E B : Field) (ρ δ : ℝ) where
  fluxDerivative : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)
  densityContinuous : Continuous (Function.uncurry (boxDensity E B ρ δ))
  productionContinuous : Continuous (Function.uncurry (boxProduction E B ρ δ))
  fluxDerivativeContinuous : Continuous (Function.uncurry fluxDerivative)
  fluxHasDerivative : ∀ s p, HasFDerivAt (boxFlux E B ρ δ s) (fluxDerivative s p) p

/-- Forward uniqueness from the equations on the open diamond alone.
The fields and their stated regularity are on the ambient coordinates;
no equation is imposed there outside the diamond. -/
theorem curvature_difference_zero_in_forward_diamond
    (E B : Field) {R : ℝ} (hbare : BareDifferentiable E B)
    (hreg : ∀ ρ < R, ∀ δ > 0, ConeRegularity E B ρ δ)
    (hPDE : ∀ s p, |s| + Real.sqrt (sqLength p) < R →
      Nonempty (SymmetricSystemAt E B s p))
    (hinit : ∀ p, Real.sqrt (sqLength p) < R → energy (E 0 p) (B 0 p) = 0)
    {t : ℝ} (ht : 0 ≤ t) {p : Fin 3 → ℝ}
    (hp : t + Real.sqrt (sqLength (fromBox p)) < R) :
    energy (E t (fromBox p)) (B t (fromBox p)) = 0 := by
  have hr : 0 ≤ Real.sqrt (sqLength (fromBox p)) := Real.sqrt_nonneg _
  obtain ⟨ρ, δ, hρ, hδ, hw⟩ := exists_positive_weight hr hp
  have hout : 0 < coneWeight ρ δ t (fromBox p) := by
    have hn : 0 ≤ sqLength (fromBox p) := by simp only [sqLength, sum3]; positivity
    simpa [coneWeight, softRadius, radius, Real.sq_sqrt hn] using hw
  let L := R + 1
  have hL : 0 < L := by dsimp [L]; linarith
  let a : Fin 3 → ℝ := fun _ => -L
  let b : Fin 3 → ℝ := fun _ => L
  have hab : a ≤ b := fun _ => by dsimp [a,b]; linarith
  have hpin : p ∈ interior (Icc a b) := by
    rw [← pi_univ_Icc, interior_pi_set (finite_univ : (univ : Set (Fin 3)).Finite)]
    intro i _
    change p i ∈ interior (Icc (a i) (b i))
    rw [interior_Icc]
    have hi := coord_le_size p i
    have ha : |p i| < L := by dsimp [L]; linarith
    exact abs_lt.mp ha
  let D := hreg ρ hρ δ hδ
  apply curvature_box_vanishes hδ hab D.fluxDerivative D.densityContinuous
    D.productionContinuous D.fluxDerivativeContinuous D.fluxHasDerivative hbare
    _ _ _ _ (t := t) (T := t) ⟨ht,le_rfl⟩ hpin hout
  · intro u hu
    have hε : -(R - ρ)/2 < u := by linarith [hu.1]
    filter_upwards [lt_mem_nhds hε] with s hs
    intro q _ hpos
    apply hPDE
    have hsize := size_le_radius (fromBox q) δ
    by_cases hsn : 0 ≤ s
    · rw [abs_of_nonneg hsn]; linarith
    · rw [abs_of_neg (lt_of_not_ge hsn)]; linarith
  · intro u hu i z
    apply boxFlux_zero_of_coord (i := i) hu.1
    simp [a, abs_of_pos hL]
    dsimp [L]
    linarith
  · intro u hu i z
    apply boxFlux_zero_of_coord (i := i) hu.1
    simp [b, abs_of_pos hL]
    dsimp [L]
    linarith
  · intro q _
    by_cases hq : Real.sqrt (sqLength (fromBox q)) < R
    · simp [boxDensity, hinit _ hq]
    · have hsize := size_le_radius (fromBox q) δ
      have hz : ρ - 0 - radius δ (fromBox q) ≤ 0 := by linarith [le_of_not_gt hq]
      simp only [boxDensity, coneWeight, interiorWeight, max_eq_left hz,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]

#print axioms curvature_difference_zero_in_forward_diamond


/-- Equality of the two curvature fields in the forward open diamond
from equality of their Cauchy data on the open initial ball. -/
theorem curvature_fields_eq_in_forward_diamond
    (E B E' B' : Field) {R : ℝ}
    (hbare : BareDifferentiable (E - E') (B - B'))
    (hreg : ∀ ρ < R, ∀ δ > 0, ConeRegularity (E - E') (B - B') ρ δ)
    (hPDE : ∀ s p, |s| + Real.sqrt (sqLength p) < R →
      Nonempty (SymmetricSystemAt E B s p) ∧ Nonempty (SymmetricSystemAt E' B' s p))
    (hinit : ∀ p, Real.sqrt (sqLength p) < R → E 0 p = E' 0 p ∧ B 0 p = B' 0 p)
    {t : ℝ} (ht : 0 ≤ t) {p : Position} (hp : t + Real.sqrt (sqLength p) < R) :
    E t p = E' t p ∧ B t p = B' t p := by
  let q : Fin 3 → ℝ := fun i => p (axisFin.symm i)
  have hq : fromBox q = p := by funext i; simp [fromBox, q]
  have hd := curvature_difference_zero_in_forward_diamond (E - E') (B - B') hbare hreg
    (fun s u hu => by
      obtain ⟨⟨h⟩, ⟨h'⟩⟩ := hPDE s u hu
      exact ⟨h.sub h'⟩)
    (fun u hu => by
      obtain ⟨he, hb⟩ := hinit u hu
      simp [Pi.sub_apply, he, hb, energy, contract, sum3]) ht
    (p := q) (by rw [hq]; exact hp)
  rw [hq] at hd
  exact fields_eq_of_energy_sub_zero hd

#print axioms curvature_fields_eq_in_forward_diamond


/-- Joint C¹ regularity of the weighted flux gives the needed continuous
spatial derivative by restricting the full derivative to spatial vectors. -/
def ConeRegularity.of_contDiff {E B : Field} {ρ δ : ℝ}
    (hG : Continuous (Function.uncurry (boxDensity E B ρ δ)))
    (hQ : Continuous (Function.uncurry (boxProduction E B ρ δ)))
    (hF : ContDiff ℝ 1 (Function.uncurry (boxFlux E B ρ δ))) :
    ConeRegularity E B ρ δ where
  fluxDerivative s p := (fderiv ℝ (Function.uncurry (boxFlux E B ρ δ)) (s,p)).comp
    (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))
  densityContinuous := hG
  productionContinuous := hQ
  fluxDerivativeContinuous := (hF.continuous_fderiv le_rfl).clm_comp continuous_const
  fluxHasDerivative s p := by
    have h₁ : HasFDerivAt (fun q : Fin 3 → ℝ => (s,q))
        (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) p := by
      simpa using ((ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt (x := p)).const_add (s, 0)
    exact (hF.differentiable (by decide) (s,p)).hasFDerivAt.comp p h₁

#print axioms ConeRegularity.of_contDiff


local instance : Fintype Axis := Fintype.ofEquiv (Fin 3) axisFin.symm

private theorem interiorWeight_c1 : ContDiff ℝ 1 interiorWeight := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (hasDerivAt_interiorWeight s).differentiableAt, ?_⟩
  rw [show deriv interiorWeight = (fun s => 2 * max 0 s) from funext fun s => (hasDerivAt_interiorWeight s).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)

private theorem cdSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Axis → X → ℝ} (h : ∀ i, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun z => sum3 (fun i => f i z)) :=
  ((h x).add (h y)).add (h z)

private theorem cdEnergy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E B : X → Tensor ℝ} (he : ∀ i j, ContDiff ℝ 1 (fun z => E z i j))
    (hb : ∀ i j, ContDiff ℝ 1 (fun z => B z i j)) :
    ContDiff ℝ 1 (fun z => energy (E z) (B z)) :=
  (cdSum (fun i => cdSum (fun j => (he i j).mul (he i j)))).add
    (cdSum (fun i => cdSum (fun j => (hb i j).mul (hb i j))))

private theorem cdFlux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E B : X → Tensor ℝ} (he : ∀ i j, ContDiff ℝ 1 (fun z => E z i j))
    (hb : ∀ i j, ContDiff ℝ 1 (fun z => B z i j)) (i : Axis) :
    ContDiff ℝ 1 (fun z => flux (E z) (B z) i) :=
  contDiff_const.mul (cdSum (fun j => cdSum (fun a => cdSum (fun b =>
    (contDiff_const.mul (hb a j)).mul (he b j)))))

/-- Ambient C¹ regularity of the fields suffices for all box regularity
requirements. No field equation figures in this construction. -/
def coneRegularity_of_c1 {E B : Field} (hE : ContDiff ℝ 1 (Function.uncurry E))
    (hB : ContDiff ℝ 1 (Function.uncurry B)) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ConeRegularity E B ρ δ := by
  let X := ℝ × (Fin 3 → ℝ)
  have hp (i : Axis) : ContDiff ℝ 1 (fun z : X => fromBox z.2 i) := by
    exact (contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))) (axisFin i)).comp contDiff_snd
  have hmap : ContDiff ℝ 1 (fun z : X => (z.1,fromBox z.2)) :=
    contDiff_fst.prodMk (contDiff_pi.mpr hp)
  have he (i j : Axis) : ContDiff ℝ 1 (fun z : X => E z.1 (fromBox z.2) i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp (hE.comp hmap)) i)) j
  have hb (i j : Axis) : ContDiff ℝ 1 (fun z : X => B z.1 (fromBox z.2) i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp (hB.comp hmap)) i)) j
  have hr : ContDiff ℝ 1 (fun z : X => radius δ (fromBox z.2)) := by
    unfold radius
    apply ContDiff.sqrt
    · exact (cdSum fun i => (hp i).pow 2).add contDiff_const
    · intro z
      have hn : 0 ≤ sqLength (fromBox z.2) := by simp only [sqLength, sum3]; positivity
      positivity
  have harg : ContDiff ℝ 1 (fun z : X => ρ - z.1 - radius δ (fromBox z.2)) :=
    (contDiff_const.sub contDiff_fst).sub hr
  have hw : ContDiff ℝ 1 (fun z : X => coneWeight ρ δ z.1 (fromBox z.2)) :=
    interiorWeight_c1.comp harg
  have henergy : ContDiff ℝ 1
      (fun z : X => energy (E z.1 (fromBox z.2)) (B z.1 (fromBox z.2))) :=
    cdEnergy he hb
  have hflux (i : Axis) : ContDiff ℝ 1
      (fun z : X => flux (E z.1 (fromBox z.2)) (B z.1 (fromBox z.2)) i) :=
    cdFlux he hb i
  have hg (i : Axis) : Continuous (fun z : X => radialGradient δ (fromBox z.2) i) := by
    apply (hp i).continuous.div hr.continuous
    intro z
    have hn : 0 ≤ sqLength (fromBox z.2) := by simp only [sqLength, sum3]; positivity
    exact (Real.sqrt_pos.2 (by positivity : 0 < sqLength (fromBox z.2) + δ^2)).ne'
  have hslope : Continuous (fun z : X => coneWeightSlope ρ δ z.1 (fromBox z.2)) :=
    continuous_const.mul (continuous_const.max harg.continuous)
  apply ConeRegularity.of_contDiff (hw.mul henergy).continuous
  · change Continuous (fun z : X => boxProduction E B ρ δ z.1 z.2)
    have hdot : Continuous (fun z : X =>
        dot (radialGradient δ (fromBox z.2)) (flux (E z.1 (fromBox z.2)) (B z.1 (fromBox z.2)))) :=
      (((hg x).mul (hflux x).continuous).add ((hg y).mul (hflux y).continuous)).add
        ((hg z).mul (hflux z).continuous)
    exact hslope.mul (hdot.sub henergy.continuous)
  · exact contDiff_pi.mpr (fun i => hw.mul (hflux (axisFin.symm i)))

#print axioms coneRegularity_of_c1


/-- Classical derivatives of the unweighted quadratic observables follow
directly from componentwise C¹ fields. -/
theorem bareDifferentiable_of_c1 {E B : Field}
    (hE : ContDiff ℝ 1 (Function.uncurry E)) (hB : ContDiff ℝ 1 (Function.uncurry B)) :
    BareDifferentiable E B := by
  have he (i j : Axis) : ContDiff ℝ 1 (fun z : ℝ × Position => E z.1 z.2 i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp hE) i)) j
  have hb (i j : Axis) : ContDiff ℝ 1 (fun z : ℝ × Position => B z.1 z.2 i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp hB) i)) j
  have henergy : ContDiff ℝ 1 (fun z : ℝ × Position => energy (E z.1 z.2) (B z.1 z.2)) :=
    cdEnergy he hb
  have hflux (i : Axis) : ContDiff ℝ 1
      (fun z : ℝ × Position => flux (E z.1 z.2) (B z.1 z.2) i) :=
    cdFlux he hb i
  refine ⟨?_, ?_⟩
  · intro t p
    have hh : ContDiff ℝ 1 (fun s : ℝ => (s,p)) := contDiff_id.prodMk contDiff_const
    exact (henergy.comp hh).differentiable (by decide) t
  · intro t p i
    have hh : ContDiff ℝ 1 (fun s : ℝ => (t,p + s • axisUnit i))  :=
      contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact ((hflux i).comp hh).differentiable (by decide) 0

/-- Forward local uniqueness for C¹ curvature fields. The equations
themselves are required only on the open diamond. -/
theorem c1_curvature_eq_in_forward_diamond (E B E' B' : Field) {R : ℝ}
    (hE : ContDiff ℝ 1 (Function.uncurry E)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hE' : ContDiff ℝ 1 (Function.uncurry E')) (hB' : ContDiff ℝ 1 (Function.uncurry B'))
    (hPDE : ∀ s p, |s| + Real.sqrt (sqLength p) < R →
      Nonempty (SymmetricSystemAt E B s p) ∧ Nonempty (SymmetricSystemAt E' B' s p))
    (hinit : ∀ p, Real.sqrt (sqLength p) < R → E 0 p = E' 0 p ∧ B 0 p = B' 0 p)
    {t : ℝ} (ht : 0 ≤ t) {p : Position} (hp : t + Real.sqrt (sqLength p) < R) :
    E t p = E' t p ∧ B t p = B' t p :=
  curvature_fields_eq_in_forward_diamond E B E' B'
    (bareDifferentiable_of_c1 (hE.sub hE') (hB.sub hB'))
    (fun ρ _ δ hδ => coneRegularity_of_c1 (E := E - E') (B := B - B') (hE.sub hE') (hB.sub hB') ρ (δ := δ) hδ)
    hPDE hinit ht hp

#print axioms c1_curvature_eq_in_forward_diamond


def reverseE (E : Field) : Field := fun t p => E (-t) p
def reverseB (B : Field) : Field := fun t p => -B (-t) p

private theorem symmCurl_neg (D : SpatialJet) (i j : Axis) :
    symmetricPart (curl (-D)) i j = -symmetricPart (curl D) i j := by
  simp only [symmetricPart, curl, columnCurl, sum3, Pi.neg_apply]
  ring

private def reverseSystem {E B : Field} {t : ℝ} {p : Position}
    (h : SymmetricSystemAt E B (-t) p) :
    SymmetricSystemAt (reverseE E) (reverseB B) t p where
  dE := h.dE
  dB := -h.dB
  symmE := h.symmE
  symmB i j := congrArg Neg.neg (h.symmB i j)
  spaceE := h.spaceE
  spaceB a i j := (h.spaceB a i j).neg
  timeE i j := by
    rw [symmCurl_neg]
    simpa [reverseE, Function.comp_def] using (h.timeE i j).comp t (hasDerivAt_id t).neg
  timeB i j := by
    simpa [reverseB, Function.comp_def] using ((h.timeB i j).comp t (hasDerivAt_id t).neg).neg

/-- Two-sided local Cauchy uniqueness on the open causal diamond. -/
theorem c1_curvature_eq_in_diamond (E B E' B' : Field) {R : ℝ}
    (hE : ContDiff ℝ 1 (Function.uncurry E)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hE' : ContDiff ℝ 1 (Function.uncurry E')) (hB' : ContDiff ℝ 1 (Function.uncurry B'))
    (hPDE : ∀ s p, |s| + Real.sqrt (sqLength p) < R →
      Nonempty (SymmetricSystemAt E B s p) ∧ Nonempty (SymmetricSystemAt E' B' s p))
    (hinit : ∀ p, Real.sqrt (sqLength p) < R → E 0 p = E' 0 p ∧ B 0 p = B' 0 p)
    {t : ℝ} {p : Position} (hp : |t| + Real.sqrt (sqLength p) < R) :
    E t p = E' t p ∧ B t p = B' t p := by
  by_cases ht : 0 ≤ t
  · exact c1_curvature_eq_in_forward_diamond E B E' B' hE hB hE' hB' hPDE hinit ht
      (by simpa [abs_of_nonneg ht] using hp)
  · have hm : ContDiff ℝ 1 (fun z : ℝ × Position => (-z.1,z.2)) :=
      contDiff_fst.neg.prodMk contDiff_snd
    have h := c1_curvature_eq_in_forward_diamond
      (reverseE E) (reverseB B) (reverseE E') (reverseB B')
      (hE.comp hm) ((hB.comp hm).neg) (hE'.comp hm) ((hB'.comp hm).neg)
      (fun s q hs => by
        obtain ⟨⟨h₁⟩, ⟨h₂⟩⟩ := hPDE (-s) q (by simpa using hs)
        exact ⟨⟨reverseSystem h₁⟩, ⟨reverseSystem h₂⟩⟩)
      (fun q hq => by simpa [reverseE, reverseB] using hinit q hq)
      (t := -t) (p := p) (neg_nonneg.mpr (le_of_not_ge ht))
      (by simpa [abs_of_neg (lt_of_not_ge ht)] using hp)
    simpa [reverseE, reverseB] using h

#print axioms c1_curvature_eq_in_diamond

end Graviton.CurvatureIntegral
