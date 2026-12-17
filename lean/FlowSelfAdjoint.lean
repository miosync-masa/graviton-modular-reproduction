import FlowShortcut

/-! The invariant flow alone makes the closure of its generator self-adjoint.
No self-adjoint extension is assumed, and Stone's theorem is not used. -/

noncomputable section
open Set Filter LinearPMap Complex
open scoped Topology ComplexConjugate

namespace Graviton.FlowSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conservation of inner products along the flow gives symmetry of the generator. -/
theorem symmetric_of_flow (S : H →ₗ.[ℂ] H) (U : ℝ → S.domain → S.domain)
    (hU0 : ∀ v, U 0 v = v)
    (hUi : ∀ s u v, inner ℂ (U s u : H) (U s v : H) = inner ℂ (u : H) (v : H))
    (hU : ∀ v, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S v) 0) :
    S.IsFormalAdjoint S := by
  intro u v
  have h := (hU u).inner ℂ (hU v)
  have hc : HasDerivAt (fun t : ℝ => inner ℂ (U t u : H) (U t v : H)) 0 0 := by
    simpa only [hUi] using hasDerivAt_const (0 : ℝ) (inner ℂ (u : H) (v : H))
  have e := h.unique hc
  simp only [hU0, inner_smul_left, inner_smul_right, conj_I] at e
  have : I * (inner ℂ (u : H) (S v) - inner ℂ (S u) (v : H)) = 0 := by linear_combination e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left I_ne_zero)).symm

private theorem shifted_norm {B : H →ₗ.[ℂ] H} (hs : B.IsFormalAdjoint B) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (x : B.domain) : ‖B x - ((σ : ℂ) * I) • (x : H)‖ ^ 2 = ‖B x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have h := hs x x
  have hc := inner_conj_symm (𝕜 := ℂ) (x : H) (B x)
  rw [← h] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  have hz : (inner ℂ (B x) (x : H)).im = 0 := by linarith
  have hn : ‖((σ : ℂ) * I) • (x : H)‖ ^ 2 = ‖(x : H)‖ ^ 2 := by
    rw [norm_smul, norm_mul, norm_I, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hσ,
      one_mul]
  rw [norm_sub_sq (𝕜 := ℂ), hn, inner_smul_right]
  change _ - 2 * ((σ : ℂ) * I * inner ℂ (B x) (x : H)).re + _ = _
  simp [Complex.mul_re, hz]

variable [CompleteSpace H]

/-- A closed symmetric operator with dense shifted range has full shifted range. -/
private theorem shift_surjective {B : H →ₗ.[ℂ] H} (hc : B.IsClosed) (hs : B.IsFormalAdjoint B)
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hd : Dense (range (fun x : B.domain => B x - ((σ : ℂ) * I) • (x : H)))) (y : H) :
    ∃ x : B.domain, B x - ((σ : ℂ) * I) • (x : H) = y := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp (hd y)
  choose u hu using ha
  have hb (m n : ℕ) : ‖a m - a n‖ ^ 2 = ‖B (u m) - B (u n)‖ ^ 2 + ‖(u m : H) - (u n : H)‖ ^ 2 := by
    have h := shifted_norm hs hσ (u m - u n)
    rw [LinearPMap.map_sub] at h
    rw [← hu m, ← hu n]
    simpa only [AddSubgroupClass.coe_sub, smul_sub, sub_sub_sub_comm] using h
  have hca := ht.cauchySeq
  have h1 : CauchySeq (fun n => (u n : H)) := by
    rw [Metric.cauchySeq_iff] at hca ⊢
    intro ε he
    obtain ⟨N, hN⟩ := hca ε he
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq (by rw [hb]; nlinarith [sq_nonneg ‖B (u m) - B (u n)‖]) (norm_nonneg _)
  have h2 : CauchySeq (fun n => B (u n)) := by
    rw [Metric.cauchySeq_iff] at hca ⊢
    intro ε he
    obtain ⟨N, hN⟩ := hca ε he
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq (by rw [hb]; nlinarith [sq_nonneg ‖(u m : H) - (u n : H)‖]) (norm_nonneg _)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h2
  have hm : (x, z) ∈ (B.graph : Set (H × H)) :=
    IsClosed.mem_of_tendsto hc (hx.prodMk_nhds hz)
      (Eventually.of_forall fun n => (LinearPMap.mem_graph_iff B).2 ⟨u n, rfl, rfl⟩)
  obtain ⟨x', hx', hz'⟩ := (LinearPMap.mem_graph_iff B).1 hm
  refine ⟨x', ?_⟩
  have hl : Tendsto a atTop (𝓝 (z - ((σ : ℂ) * I) • x)) := by
    have := hz.sub (hx.const_smul ((σ : ℂ) * I))
    exact this.congr hu
  have hx'' : (x' : H) = x := hx'
  have hz'' : B x' = z := hz'
  rw [hx'', hz'']
  exact tendsto_nhds_unique hl ht

/-- A symmetric, densely defined operator with both shifted ranges dense has a
self-adjoint closure. -/
theorem closure_selfAdjoint (S : H →ₗ.[ℂ] H) (hD : Dense (S.domain : Set H))
    (hs : S.IsFormalAdjoint S)
    (hr : ∀ σ : ℝ, σ ^ 2 = 1 → Dense (range (Graviton.FlowShortcut.shiftMap S σ))) :
    IsSelfAdjoint S.closure := by
  have ha : S ≤ S.adjoint := hs.le_adjoint hD
  have hSc : S.IsClosable := (adjoint_isClosed hD).isClosable.leIsClosable ha
  have hcl : S.closure.IsClosed := hSc.closure_isClosed
  have hle : S ≤ S.closure := S.le_closure
  have hDc : Dense (S.closure.domain : Set H) := hD.mono hle.1
  -- symmetry passes to the closure
  have hgr : (S.closure.graph : Set (H × H)) = closure (S.graph : Set (H × H)) :=
    (congrArg (fun G : Submodule ℂ (H × H) => (G : Set (H × H))) hSc.graph_closure_eq_closure_graph).symm
  have step1 : ∀ p ∈ (S.closure.graph : Set (H × H)), ∀ q ∈ (S.graph : Set (H × H)),
      inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
    intro p hp q hq
    rw [hgr] at hp
    have hZ : IsClosed {p : H × H | inner ℂ p.2 q.1 = inner ℂ p.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hZ hp
    intro r hr'
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' S).1 hr'
    obtain ⟨y, rfl⟩ := (LinearPMap.mem_graph_iff' S).1 hq
    exact hs x y
  have step2 : ∀ p ∈ (S.closure.graph : Set (H × H)), ∀ q ∈ (S.closure.graph : Set (H × H)),
      inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
    intro p hp q hq
    rw [hgr] at hq
    have hZ : IsClosed {q : H × H | inner ℂ p.2 q.1 = inner ℂ p.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun r hr' => step1 p hp r hr') hZ hq
  have hsc : S.closure.IsFormalAdjoint S.closure := fun x y =>
    step2 _ ((LinearPMap.mem_graph_iff' _).2 ⟨x, rfl⟩) _ ((LinearPMap.mem_graph_iff' _).2 ⟨y, rfl⟩)
  have hrc (σ : ℝ) (hσ : σ ^ 2 = 1) :
      Dense (range (fun x : S.closure.domain => S.closure x - ((σ : ℂ) * I) • (x : H))) := by
    refine (hr σ hσ).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨x, hle.1 x.property⟩, ?_⟩
    have : S.closure ⟨x, hle.1 x.property⟩ = S x := (hle.2 rfl).symm
    simp only [this]
    rfl
  rw [isSelfAdjoint_def]
  refine le_antisymm ?_ (hsc.le_adjoint hDc)
  -- the adjoint has no larger domain
  apply le_of_le_graph
  intro p hp
  obtain ⟨y, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hp
  obtain ⟨x, hx⟩ := shift_surjective hcl hsc (σ := 1) (by norm_num) (hrc 1 (by norm_num))
    (S.closure.adjoint y - (((1 : ℝ) : ℂ) * I) • (y : H))
  have hperp : ∀ v : S.closure.domain, inner ℂ ((y : H) - x) (S.closure v - (((-1 : ℝ) : ℂ) * I) • (v : H)) = 0 := by
    intro v
    have h1 := adjoint_isFormalAdjoint hDc y v
    have h2 := hsc x v
    have h3 := congrArg (fun z => inner ℂ z (v : H)) hx
    simp only [inner_sub_left, inner_smul_left, map_mul, conj_I, conj_ofReal] at h3
    simp only [inner_sub_left, inner_sub_right, inner_smul_right]
    rw [← h1, ← h2]
    push_cast at h3 ⊢
    linear_combination -h3
  have hyx : (y : H) - x = 0 := by
    obtain ⟨v, hv⟩ := shift_surjective hcl hsc (σ := -1) (by norm_num) (hrc (-1) (by norm_num)) ((y : H) - x)
    have := hperp v
    rw [hv] at this
    exact inner_self_eq_zero.mp this
  have hyx' : (y : H) = x := sub_eq_zero.mp hyx
  have he : S.closure x = S.closure.adjoint y := by
    rw [hyx'] at hx
    exact sub_left_injective hx
  exact (LinearPMap.mem_graph_iff _).2 ⟨x, hyx'.symm, he⟩

/-- An isometric flow on a dense domain generates a self-adjoint closure. -/
theorem flow_closure_selfAdjoint (S : H →ₗ.[ℂ] H) (hD : Dense (S.domain : Set H))
    (U : ℝ → S.domain → S.domain) (hU0 : ∀ v, U 0 v = v)
    (hUi : ∀ s u v, inner ℂ (U s u : H) (U s v : H) = inner ℂ (u : H) (v : H))
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S (U s v)) s) :
    IsSelfAdjoint S.closure := by
  have hn (s : ℝ) (v : S.domain) : ‖(U s v : H)‖ ≤ ‖(v : H)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := congrArg Complex.re (hUi s v v)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    exact h.le
  refine closure_selfAdjoint S hD (symmetric_of_flow S U hU0 hUi fun v => ?_) ?_
  · simpa only [hU0] using hU v 0
  · intro σ hσ
    exact Graviton.FlowShortcut.dense_shift_range S hD U hU0 hn hU (by rintro rfl; norm_num at hσ)

#print axioms flow_closure_selfAdjoint

/-- The invariant-flow shortcut with no separately supplied
self-adjoint extension. The dense local core, inner-product-preserving
flow, and local pairing are still inputs. -/
theorem shortcut_closure_without_generator
    {A S : H →ₗ.[ℂ] H} (hD : Dense (S.domain : Set H))
    (U : ℝ → S.domain → S.domain) (hU0 : ∀ v, U 0 v = v)
    (hinner : ∀ s u v, inner ℂ (U s u : H) (U s v : H) = inner ℂ (u : H) (v : H))
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S (U s v)) s)
    (hpair : S.IsFormalAdjoint A)
    (hcut : ∀ x : S.domain, ∃ (v : ℕ → A.domain) (y : H),
      Tendsto (fun n => (v n : H)) atTop (𝓝 (x : H)) ∧
        Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    A.closure = S.closure ∧ IsSelfAdjoint A.closure := by
  have hB := flow_closure_selfAdjoint S hD U hU0 hinner hU
  have hn (s : ℝ) (u : S.domain) : ‖(U s u : H)‖ ≤ ‖(u : H)‖ := by
    have h := congrArg (RCLike.re (K := ℂ)) (hinner s u u)
    simp only [inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (U s u : H), norm_nonneg (u : H)]
  have h := Graviton.FlowShortcut.shortcut_closure hB S.le_closure hD U hU0 hn hU hpair hcut
  exact ⟨h,h.symm ▸ hB⟩

#print axioms shortcut_closure_without_generator

end Graviton.FlowSelfAdjoint
