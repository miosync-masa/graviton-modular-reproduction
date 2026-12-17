import RadialInitialValue

/-! ODE side of Weyl's endpoint test. A nondegenerate square-integrable
fundamental pair at one complex energy forces every solution at every
other energy to be square-integrable at that endpoint. This is proved by
variation of parameters and an integrating factor, without an operator
closure or a self-adjointness assumption. -/

noncomputable section

open Set MeasureTheory Filter Complex
open scoped Topology NNReal Interval RealInnerProductSpace ComplexConjugate

namespace Graviton.Radial

/-- The classical equation −y″ + Vy = μ y on an open interval. -/
structure SpectralSolution (V : ℝ → ℂ) (μ : ℂ) (S : Set ℝ) (y : ℝ → ℂ) : Prop where
  diff : ∀ x ∈ S, DifferentiableAt ℝ y x
  second : ∀ x ∈ S, HasDerivAt (deriv y) ((V x - μ) * y x) x

def spectralWronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * deriv v x - deriv u x * v x

theorem spectralWronskian_constant {V u v : ℝ → ℂ} {μ : ℂ} {S : Set ℝ}
    (ho : IsOpen S) (hc : Convex ℝ S)
    (hu : SpectralSolution V μ S u) (hv : SpectralSolution V μ S v)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    spectralWronskian u v x = spectralWronskian u v y := by
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt (spectralWronskian u v) 0 t := by
    have h₁ := (hu.diff t ht).hasDerivAt.fun_mul (hv.second t ht)
    have h₂ := (hu.second t ht).fun_mul (hv.diff t ht).hasDerivAt
    convert h₁.sub h₂ using 1
    ring
  exact ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

private theorem abs_norm_sq_derivative {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    ∃ d : ℝ, HasDerivAt (fun t => ‖f t‖^2) d x ∧ |d| ≤ 2 * ‖f x‖ * ‖f'‖ := by
  refine ⟨2 * (f' * conj (f x)).re, ?_, ?_⟩
  · simpa only [Complex.inner] using hf.norm_sq
  · rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ 2 * ‖f' * conj (f x)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = _ := by rw [norm_mul, Complex.norm_conj]; ring

private theorem energy_growth_bound {S : Set ℝ} (ho : IsOpen S) (hc : Convex ℝ S)
    {E e H : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hH : ∀ x ∈ S, 0 ≤ H x) (hHc : ∀ x ∈ S, ContinuousAt H x)
    (hHI : IntegrableOn H S) (hE₀ : ∀ x ∈ S, 0 ≤ E x) (hE : ∀ x ∈ S, HasDerivAt E (e x) x)
    (he : ∀ x ∈ S, |e x| ≤ k * H x * E x)
    {s : ℝ} (hs : s ∈ S) :
    ∀ x ∈ S, E x ≤ E s * Real.exp (k * ∫ t in S, H t) := by
  let J := fun x => ∫ t in s..x, H t
  have hinc (x : ℝ) (hx : x ∈ S) : uIcc s x ⊆ S := hc.ordConnected.uIcc_subset hs hx
  have hJ (x : ℝ) (hx : x ∈ S) : HasDerivAt J (H x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ((continuousOn_of_forall_continuousAt hHc).mono (hinc x hx)).intervalIntegrable
    · exact ContinuousAt.stronglyMeasurableAtFilter ho hHc x hx
    · exact hHc x hx
  have hd (sign : ℝ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun t => Real.exp (sign*k*J t) * E t)
        (Real.exp (sign*k*J x) * (e x + sign*k*H x*E x)) x := by
    have hh := (((hJ x hx).const_mul (sign*k)).exp).fun_mul (hE x hx)
    convert hh using 1
    ring
  have hp : AntitoneOn (fun x => Real.exp (-1*k*J x) * E x) S := by
    apply antitoneOn_of_deriv_nonpos hc
    · exact fun x hx => (hd (-1) x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd (-1) x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd (-1) x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [(le_abs_self (e x)).trans (he x hx')]
  have hm : MonotoneOn (fun x => Real.exp (1*k*J x) * E x) S := by
    apply monotoneOn_of_deriv_nonneg hc
    · exact fun x hx => (hd 1 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd 1 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd 1 x hx').deriv]
      apply mul_nonneg (Real.exp_pos _).le
      linarith [(neg_le_abs (e x)).trans (he x hx')]
  intro x hx
  have hJs : J s = 0 := intervalIntegral.integral_same
  have bound (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
      (∫ t in a..b, H t) ≤ ∫ t in S, H t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hHI
      ((ae_restrict_iff' ho.measurableSet).mpr (ae_of_all _ hH))
      (Ioc_subset_Icc_self.trans (by simpa only [uIcc_of_le hab] using hc.ordConnected.out ha hb)).eventuallyLE
  have hstep (d : ℝ) (hd' : d ≤ ∫ t in S, H t) :
      E s * Real.exp (k*d) ≤ E s * Real.exp (k * ∫ t in S, H t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hk)) (hE₀ s hs)
  rcases le_total s x with h | h
  · have hh := hp hs hx h
    change Real.exp (-1*k*J x) * E x ≤ Real.exp (-1*k*J s) * E s at hh
    rw [hJs, mul_zero, Real.exp_zero, one_mul] at hh
    have hi := mul_le_mul_of_nonneg_left hh (Real.exp_pos (k*J x)).le
    rw [← mul_assoc, ← Real.exp_add, show k * J x + -1 * k * J x = 0 by ring,
      Real.exp_zero, one_mul] at hi
    exact (hi.trans_eq (mul_comm _ _)).trans (hstep _ (bound s x hs hx h))
  · have hh := hm hx hs h
    change Real.exp (1*k*J x) * E x ≤ Real.exp (1*k*J s) * E s at hh
    rw [hJs, mul_zero, Real.exp_zero, one_mul] at hh
    have hi := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-k*J x)).le
    rw [← mul_assoc, ← Real.exp_add, show -k * J x + k * J x = 0 by ring] at hi
    simp only [Real.exp_zero, one_mul] at hi
    have hj : -J x = ∫ t in x..s, H t := (intervalIntegral.integral_symm (f := H) s x).symm
    rw [show -k * J x = k * (-J x) by ring, hj, mul_comm _ (E s)] at hi
    exact hi.trans (hstep _ (bound x s hx hs h))

private theorem estimate_products (a b c d : ℝ) :
    (a*d + b*c) * (a*c + b*d) ≤ (a^2 + b^2) * (c^2 + d^2) := by
  have h₁ : (a*d + b*c)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
    nlinarith [sq_nonneg (a*c - b*d)]
  have h₂ : (a*c + b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
    nlinarith [sq_nonneg (a*d - b*c)]
  nlinarith [sq_nonneg ((a*d + b*c) - (a*c + b*d))]

/-- Variation of parameters transports square integrability between
spectral parameters if a nondegenerate L² pair exists at the first one. -/
theorem integrable_of_square_integrable_pair {V u v w : ℝ → ℂ} {μ ν : ℂ} {S : Set ℝ}
    (ho : IsOpen S) (hc : Convex ℝ S)
    (hu : SpectralSolution V μ S u) (hv : SpectralSolution V μ S v)
    (hw : SpectralSolution V ν S w)
    {s : ℝ} (hs : s ∈ S) (hW : spectralWronskian u v s ≠ 0)
    (hu₂ : IntegrableOn (fun x => ‖u x‖^2) S)
    (hv₂ : IntegrableOn (fun x => ‖v x‖^2) S) :
    IntegrableOn (fun x => ‖w x‖^2) S := by
  let W := spectralWronskian u v s
  let A := fun t => (w t * deriv v t - deriv w t * v t) / W
  let B := fun t => (u t * deriv w t - deriv u t * w t) / W
  let D := (ν - μ) / W
  let H := fun t => ‖u t‖^2 + ‖v t‖^2
  let E := fun t => ‖A t‖^2 + ‖B t‖^2
  have hWr (t : ℝ) (ht : t ∈ S) : spectralWronskian u v t = W :=
    spectralWronskian_constant ho hc hu hv ht hs
  have hrepr (t : ℝ) (ht : t ∈ S) : w t = A t * u t + B t * v t := by
    have h := hWr t ht
    unfold spectralWronskian at h
    dsimp only [A, B]
    linear_combination (norm := skip) (-w t / W) * h
    field_simp [show W ≠ 0 from hW]
    ring
  have hA (t : ℝ) (ht : t ∈ S) : HasDerivAt A (D * v t * w t) t := by
    have ha := (hw.diff t ht).hasDerivAt.fun_mul (hv.second t ht)
    have hb := (hw.second t ht).fun_mul (hv.diff t ht).hasDerivAt
    have hd := (ha.sub hb).div_const W
    change HasDerivAt A _ t at hd
    convert hd using 1
    dsimp only [D]
    ring
  have hB (t : ℝ) (ht : t ∈ S) : HasDerivAt B ((-D) * u t * w t) t := by
    have ha := (hu.diff t ht).hasDerivAt.fun_mul (hw.second t ht)
    have hb := (hu.second t ht).fun_mul (hw.diff t ht).hasDerivAt
    have hd := (ha.sub hb).div_const W
    change HasDerivAt B _ t at hd
    convert hd using 1
    dsimp only [D]
    ring
  have hE' (x : ℝ) (hx : x ∈ S) :
      ∃ e : ℝ, HasDerivAt E e x ∧ |e| ≤ (2 * ‖D‖) * H x * E x := by
    obtain ⟨dA, hdA, hAb⟩ := abs_norm_sq_derivative (hA x hx)
    obtain ⟨dB, hdB, hBb⟩ := abs_norm_sq_derivative (hB x hx)
    refine ⟨dA+dB, hdA.add hdB, ?_⟩
    have hw' : ‖w x‖ ≤ ‖A x‖ * ‖u x‖ + ‖B x‖ * ‖v x‖ := by
      rw [hrepr x hx]
      simpa only [norm_mul] using norm_add_le (A x * u x) (B x * v x)
    rw [norm_mul, norm_mul] at hAb hBb
    rw [norm_neg] at hBb
    calc
      _ ≤ |dA| + |dB| := abs_add_le _ _
      _ ≤ (2 * ‖D‖) * (‖A x‖ * ‖v x‖ + ‖B x‖ * ‖u x‖) * ‖w x‖ := by
        nlinarith
      _ ≤ (2 * ‖D‖) * (‖A x‖ * ‖v x‖ + ‖B x‖ * ‖u x‖) *
          (‖A x‖ * ‖u x‖ + ‖B x‖ * ‖v x‖) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (estimate_products ‖A x‖ ‖B x‖ ‖u x‖ ‖v x‖)
          (show 0 ≤ 2 * ‖D‖ by positivity)
        dsimp only [H, E]
        nlinarith
  have hE (x : ℝ) (hx : x ∈ S) : HasDerivAt E (deriv E x) x :=
    let ⟨_, h, _⟩ := hE' x hx; h.differentiableAt.hasDerivAt
  have he (x : ℝ) (hx : x ∈ S) : |deriv E x| ≤ (2 * ‖D‖) * H x * E x := by
    obtain ⟨e, hd, he⟩ := hE' x hx
    rwa [hd.deriv]
  have hHI : IntegrableOn H S := hu₂.add hv₂
  have hHc (x : ℝ) (hx : x ∈ S) : ContinuousAt H x :=
    (((hu.diff x hx).continuousAt.norm).pow 2).add (((hv.diff x hx).continuousAt.norm).pow 2)
  let M := E s * Real.exp ((2 * ‖D‖) * ∫ t in S, H t)
  have hM (x : ℝ) (hx : x ∈ S) : E x ≤ M :=
    energy_growth_bound ho hc (show 0 ≤ 2 * ‖D‖ by positivity)
      (fun t _ => add_nonneg (sq_nonneg ‖u t‖) (sq_nonneg ‖v t‖)) hHc hHI
      (fun t _ => add_nonneg (sq_nonneg ‖A t‖) (sq_nonneg ‖B t‖)) hE he hs x hx
  have hwc : ContinuousOn (fun t => ‖w t‖^2) S := fun t ht =>
    ((hw.diff t ht).continuousAt.norm.pow 2).continuousWithinAt
  apply (hHI.const_mul M).mono' (hwc.aestronglyMeasurable ho.measurableSet)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have hw' : ‖w x‖ ≤ ‖A x‖ * ‖u x‖ + ‖B x‖ * ‖v x‖ := by
    rw [hrepr x hx]
    simpa only [norm_mul] using norm_add_le (A x * u x) (B x * v x)
  have hs' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hw'
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖w x‖ ^ 2 from sq_nonneg _)]
  calc
    _ ≤ E x * H x := by
      dsimp only [E, H]
      nlinarith [sq_nonneg (‖A x‖ * ‖v x‖ - ‖B x‖ * ‖u x‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM x hx) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem real_zero_to_complex {V y : ℝ → ℝ} {S : Set ℝ} (ho : IsOpen S)
    (hy : ∀ x ∈ S, DifferentiableAt ℝ y x)
    (hdy : ∀ x ∈ S, HasDerivAt (deriv y) (V x * y x) x) :
    SpectralSolution (fun t => (V t : ℂ)) 0 S (fun t => (y t : ℂ)) := by
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun t => (y t : ℂ)) (Complex.ofReal (deriv y x)) x := (hy x hx).hasDerivAt.ofReal_comp
  refine ⟨fun x hx => (hd x hx).differentiableAt, ?_⟩
  intro x hx
  have h := (hdy x hx).ofReal_comp
  simp only [Complex.ofReal_mul] at h
  simp only [sub_zero]
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with t ht
  exact (hd t ht).deriv

private theorem real_L2_of_complex_L2 {y : ℝ → ℝ} {S : Set ℝ}
    (h : IntegrableOn (fun t => ‖(y t : ℂ)‖^2) S) :
    IntegrableOn (fun t => y t^2) S := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- At zero, any two L² solutions at any complex spectral value have
vanishing Wronskian. This is the ODE at-most-one condition in Weyl's test. -/
theorem sector_left_wronskian_any_energy (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {c : ℝ} (hc : 0 < c)
    {μ : ℂ} {u v : ℝ → ℂ}
    (hu : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioo 0 c) u)
    (hv : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioo 0 c) v)
    (hu₂ : IntegrableOn (fun t => ‖u t‖^2) (Ioo 0 c))
    (hv₂ : IntegrableOn (fun t => ‖v t‖^2) (Ioo 0 c))
    {x : ℝ} (hx : x ∈ Ioo 0 c) : spectralWronskian u v x = 0 := by
  let b := comparisonRadius R
  let d := min b c
  have hd : 0 < d := lt_min (comparisonRadius_pos R) hc
  let s := d/2
  have hs : s ∈ Ioo 0 d := ⟨half_pos hd, half_lt_self hd⟩
  have hdc : Ioo 0 d ⊆ Ioo 0 c := Ioo_subset_Ioo_right (min_le_right _ _)
  have hdb : Ioo 0 d ⊆ Ioo 0 b := Ioo_subset_Ioo_right (min_le_left _ _)
  obtain ⟨y, hy, hny⟩ := sector_exists_non_L2_near_zero R ℓ hℓ
  have hyy := real_zero_to_complex (S := Ioo 0 d) isOpen_Ioo
    (fun t ht => hy.diff t ⟨ht.1, (hdb ht).2.le⟩)
    (fun t ht => by
      have hh := (hy.diff_deriv t ⟨ht.1, (hdb ht).2.le⟩).hasDerivAt
      rwa [hy.equation t (hdb ht)] at hh)
  have hU : SpectralSolution _ μ (Ioo 0 d) u :=
    ⟨fun t ht => hu.diff t (hdc ht), fun t ht => hu.second t (hdc ht)⟩
  have hV : SpectralSolution _ μ (Ioo 0 d) v :=
    ⟨fun t ht => hv.diff t (hdc ht), fun t ht => hv.second t (hdc ht)⟩
  rw [spectralWronskian_constant isOpen_Ioo (convex_Ioo 0 c) hu hv hx (hdc hs)]
  by_contra hW
  exact hny d hd (real_L2_of_complex_L2
    (integrable_of_square_integrable_pair isOpen_Ioo (convex_Ioo 0 d) hU hV hyy hs hW
      (hu₂.mono_set hdc) (hv₂.mono_set hdc)))

/-- At infinity, the same endpoint property holds for all complex energies,
not just the real zero-energy equation used to construct a witness. -/
theorem sector_right_wronskian_any_energy (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {a : ℝ} (ha : 0 < a)
    {μ : ℂ} {u v : ℝ → ℂ}
    (hu : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioi a) u)
    (hv : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioi a) v)
    (hu₂ : IntegrableOn (fun t => ‖u t‖^2) (Ioi a))
    (hv₂ : IntegrableOn (fun t => ‖v t‖^2) (Ioi a))
    {x : ℝ} (hx : x ∈ Ioi a) : spectralWronskian u v x = 0 := by
  obtain ⟨y, hy, hny⟩ := sector_exists_non_L2_at_infinity R ℓ hℓ ha
  have hyy := real_zero_to_complex (S := Ioi a) isOpen_Ioi
    (fun t ht => hy.diff t ht)
    (fun t ht => by
      have hh := (hy.diff_deriv t ht).hasDerivAt
      rwa [hy.equation t ht] at hh)
  by_contra hW
  exact hny (real_L2_of_complex_L2
    (integrable_of_square_integrable_pair isOpen_Ioi (convex_Ioi a) hu hv hyy hx hW hu₂ hv₂))

private def spectralField (V : ℝ → ℂ) (μ : ℂ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2, (V t - μ) * z.1)

private theorem spectralField_lipschitz (V : ℝ → ℂ) (μ : ℂ) {t : ℝ} {K : ℝ≥0}
    (hK : 1 ≤ (K : ℝ)) (ht : ‖V t - μ‖ ≤ K) :
    LipschitzWith K (spectralField V μ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, dist_eq_norm]
  have h : spectralField V μ t z - spectralField V μ t w = spectralField V μ t (z-w) := by
    ext <;> simp [spectralField, mul_sub]
  rw [h]
  let q := z-w
  change max ‖q.2‖ ‖(V t - μ) * q.1‖ ≤ K * ‖q‖
  rw [norm_mul]
  exact max_le ((le_max_right _ _).trans (le_mul_of_one_le_left (norm_nonneg q) hK))
    (mul_le_mul ht (le_max_left _ _) (norm_nonneg _) K.coe_nonneg)

private theorem same_spectral_initial_data {V : ℝ → ℂ} {μ : ℂ} {S : Set ℝ}
    (hc : Convex ℝ S) (hV : ContinuousOn V S) {u v : ℝ → ℂ}
    (hu : SpectralSolution V μ S u) (hv : SpectralSolution V μ S v)
    {s : ℝ} (hs : s ∈ S) (h₁ : u s = v s) (h₂ : deriv u s = deriv v s) : EqOn u v S := by
  let f := fun t => (u t, deriv u t)
  let g := fun t => (v t, deriv v t)
  have hf (t : ℝ) (ht : t ∈ S) : HasDerivAt f (spectralField V μ t (f t)) t := by
    simpa [spectralField, f] using ((hu.diff t ht).hasDerivAt.prodMk (hu.second t ht))
  have hg (t : ℝ) (ht : t ∈ S) : HasDerivAt g (spectralField V μ t (g t)) t := by
    simpa [spectralField, g] using ((hv.diff t ht).hasDerivAt.prodMk (hv.second t ht))
  have he : f s = g s := Prod.ext h₁ h₂
  intro x hx
  have hI := hc.ordConnected.uIcc_subset hs hx
  have hcont : ContinuousOn (fun t => ‖V t - μ‖) (uIcc s x) :=
    ((hV.mono hI).sub continuousOn_const).norm
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image hcont
  let K : ℝ≥0 := ⟨max 1 M, zero_le_one.trans (le_max_left _ _)⟩
  have hKl (t : ℝ) (ht : t ∈ uIcc s x) : LipschitzOnWith K (spectralField V μ t) univ :=
    (spectralField_lipschitz V μ (show 1 ≤ (K : ℝ) from le_max_left _ _)
      ((hM (mem_image_of_mem _ ht)).trans (le_max_right _ _))).lipschitzOnWith
  have heq : f x = g x := by
    rcases le_total s x with h | h
    · rw [uIcc_of_le h] at hI hKl
      exact ODE_solution_unique_of_mem_Icc_right
        (fun t ht => hKl t ⟨ht.1, ht.2.le⟩)
        (fun t ht => (hf t (hI ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (hI ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (fun t ht => (hg t (hI ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hg t (hI ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _) he
        (right_mem_Icc.mpr h)
    · rw [uIcc_of_ge h] at hI hKl
      exact ODE_solution_unique_of_mem_Icc_left
        (fun t ht => hKl t ⟨ht.1.le, ht.2⟩)
        (fun t ht => (hf t (hI ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (hI ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (fun t ht => (hg t (hI ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hg t (hI ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _) he
        (left_mem_Icc.mpr h)
  exact congrArg Prod.fst heq

/-- A zero Wronskian makes v a scalar multiple of u whenever u is nonzero at
the comparison point. This turns the endpoint result into at most one direction. -/
theorem scalar_multiple_of_wronskian_zero {V : ℝ → ℂ} {μ : ℂ} {S : Set ℝ}
    (ho : IsOpen S) (hc : Convex ℝ S) (hV : ContinuousOn V S)
    {u v : ℝ → ℂ} (hu : SpectralSolution V μ S u) (hv : SpectralSolution V μ S v)
    {s : ℝ} (hs : s ∈ S) (hu₀ : u s ≠ 0) (hW : spectralWronskian u v s = 0) :
    EqOn v (fun t => (v s / u s) * u t) S := by
  let c := v s / u s
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun x => c*u x) (c*deriv u t) t :=
    (hu.diff t ht).hasDerivAt.const_mul c
  have hcu : SpectralSolution V μ S (fun t => c*u t) := by
    refine ⟨fun t ht => (hd t ht).differentiableAt, ?_⟩
    intro t ht
    have hh := (hu.second t ht).const_mul c
    have he : deriv (fun t => c*u t) =ᶠ[𝓝 t] (fun t => c*deriv u t) := by
      filter_upwards [ho.mem_nhds ht] with x hx
      exact (hd x hx).deriv
    convert hh.congr_of_eventuallyEq he using 1
    ring
  apply same_spectral_initial_data hc hV hv hcu hs
  · dsimp only [c]
    rw [div_mul_cancel₀ _ hu₀]
  · rw [(hd s hs).deriv]
    unfold spectralWronskian at hW
    dsimp only [c]
    field_simp [hu₀]
    linear_combination hW

private theorem complex_sector_continuous (R ℓ : ℝ) :
    ContinuousOn (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) (Ioi 0) := by
  have hv : ContinuousOn (schrodingerPotential R (ℓ*(ℓ+1)-2)) (Ioi 0) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun z hz => pow_ne_zero _ (mem_Ioi.mp hz).ne')).sub
      (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
  exact Complex.ofRealCLM.continuous.comp_continuousOn hv

/-- Weyl's at-most-one statement at zero, for real or nonreal energy. -/
theorem sector_left_at_most_one_L2 (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {c : ℝ} (hc : 0 < c)
    {μ : ℂ} {u v : ℝ → ℂ}
    (hu : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioo 0 c) u)
    (hv : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioo 0 c) v)
    (hu₂ : IntegrableOn (fun t => ‖u t‖^2) (Ioo 0 c))
    (hv₂ : IntegrableOn (fun t => ‖v t‖^2) (Ioo 0 c))
    {s : ℝ} (hs : s ∈ Ioo 0 c) (hu₀ : u s ≠ 0) : EqOn v (fun t => (v s / u s) * u t) (Ioo 0 c) :=
  scalar_multiple_of_wronskian_zero isOpen_Ioo (convex_Ioo 0 c)
    ((complex_sector_continuous R ℓ).mono Ioo_subset_Ioi_self) hu hv hs hu₀
    (sector_left_wronskian_any_energy R ℓ hℓ hc hu hv hu₂ hv₂ hs)

/-- Weyl's at-most-one statement at infinity, for real or nonreal energy. -/
theorem sector_right_at_most_one_L2 (R ℓ : ℝ) (hℓ : 2 ≤ ℓ) {a : ℝ} (ha : 0 < a)
    {μ : ℂ} {u v : ℝ → ℂ}
    (hu : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioi a) u)
    (hv : SpectralSolution (fun t => (schrodingerPotential R (ℓ*(ℓ+1)-2) t : ℂ)) μ (Ioi a) v)
    (hu₂ : IntegrableOn (fun t => ‖u t‖^2) (Ioi a))
    (hv₂ : IntegrableOn (fun t => ‖v t‖^2) (Ioi a))
    {s : ℝ} (hs : s ∈ Ioi a) (hu₀ : u s ≠ 0) : EqOn v (fun t => (v s / u s) * u t) (Ioi a) :=
  scalar_multiple_of_wronskian_zero isOpen_Ioi (convex_Ioi a)
    ((complex_sector_continuous R ℓ).mono (Ioi_subset_Ioi ha.le)) hu hv hs hu₀
    (sector_right_wronskian_any_energy R ℓ hℓ ha hu hv hu₂ hv₂ hs)

#print axioms spectralWronskian_constant
#print axioms integrable_of_square_integrable_pair
#print axioms sector_left_wronskian_any_energy
#print axioms sector_right_wronskian_any_energy
#print axioms scalar_multiple_of_wronskian_zero
#print axioms sector_left_at_most_one_L2
#print axioms sector_right_at_most_one_L2

end Graviton.Radial
