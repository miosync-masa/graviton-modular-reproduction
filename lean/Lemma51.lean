import Section5

/-!
# Lemma 5.1 from commutation relations

Tensor components live in an arbitrary additive group `V` on which the partial
derivatives `d i`, multiplication by the lapse `n`, by its gradient `a i`, and by
the constant `c = 1/R` act. Only additivity and the commutation relations are used:
`∂ᵢ N = aᵢ + N ∂ᵢ`, `∂ᵢ aⱼ = -c δᵢⱼ + aⱼ ∂ᵢ`, and commuting derivatives.
No Fourier transform and no pointwise jets enter. The TT projector is an abstract map `P`
that fixes TT tensors, kills symmetrized gradients, and commutes with the Laplacian.
-/

namespace Graviton51

open Lean.Grind

abbrev Axis := Graviton.Axis
open Graviton.Axis

/-- The operators and their relations. -/
structure Ops (V : Type) [IntModule V] where
  d : Axis → V → V
  a : Axis → V → V
  n : V → V
  c : V → V
  d_add : ∀ i u v, d i (u + v) = d i u + d i v
  d_neg : ∀ i u, d i (-u) = -(d i u)
  a_add : ∀ i u v, a i (u + v) = a i u + a i v
  a_neg : ∀ i u, a i (-u) = -(a i u)
  n_add : ∀ u v, n (u + v) = n u + n v
  n_neg : ∀ u, n (-u) = -(n u)
  c_add : ∀ u v, c (u + v) = c u + c v
  c_neg : ∀ u, c (-u) = -(c u)
  d_comm : ∀ i j v, d i (d j v) = d j (d i v)
  d_n : ∀ i v, d i (n v) = a i v + n (d i v)
  d_a_same : ∀ i v, d i (a i v) = -(c v) + a i (d i v)
  d_a_ne : ∀ i j v, i ≠ j → d i (a j v) = a j (d i v)
  d_c : ∀ i v, d i (c v) = c (d i v)

variable {V : Type} [IntModule V]

abbrev Tensor (V : Type) := Axis → Axis → V

def sum3 (f : Axis → V) : V := f x + f y + f z

/-- Symmetric, trace-free and divergence-free. -/
structure IsTT (O : Ops V) (T : Tensor V) : Prop where
  symm : ∀ i j, T i j = T j i
  trace : sum3 (fun i => T i i) = 0
  div : ∀ j, sum3 (fun i => O.d i (T i j)) = 0

namespace Ops
variable (O : Ops V)

def lap (v : V) : V := sum3 (fun m => O.d m (O.d m v))

/-- `L_N v = -∂ₘ (N ∂ₘ v)`. -/
def LN (v : V) : V := -(sum3 (fun m => O.d m (O.n (O.d m v))))

/-- `wⱼ = aₖ Tⱼₖ`. -/
def w (T : Tensor V) (j : Axis) : V := sum3 (fun k => O.a k (T j k))

def symGrad (u : Axis → V) : Tensor V := fun i j => O.d i (u j) + O.d j (u i)

/-- The local operator `𝓜` of Eq. (5.1). -/
def M (T : Tensor V) : Tensor V := fun i j =>
  -(O.n (O.lap (T i j))) - sum3 (fun k => O.a k (O.d k (T i j)))
    - sum3 (fun k => O.a k (O.d k (T i j)))
    + sum3 (fun k => O.a k (O.d i (T j k))) + sum3 (fun k => O.a k (O.d j (T i k)))

/-- `(curl T)ᵢⱼ = εᵢₐᵦ ∂ₐ Tᵦⱼ`. -/
def curl (T : Tensor V) : Tensor V := fun i j => match i with
  | x => O.d y (T z j) - O.d z (T y j)
  | y => O.d z (T x j) - O.d x (T z j)
  | z => O.d x (T y j) - O.d y (T x j)

/-- `εᵢₐᵦ aₐ Tᵦⱼ`, not symmetrized. -/
def across (T : Tensor V) : Tensor V := fun i j => match i with
  | x => O.a y (T z j) - O.a z (T y j)
  | y => O.a z (T x j) - O.a x (T z j)
  | z => O.a x (T y j) - O.a y (T x j)

end Ops

section
variable (O : Ops V)

theorem sub_def' (u v : V) : u - v = u + -v := by grind
theorem d_sub (i) (u v : V) : O.d i (u - v) = O.d i u - O.d i v := by
  rw [sub_def', O.d_add, O.d_neg, ← sub_def']
theorem a_sub (i) (u v : V) : O.a i (u - v) = O.a i u - O.a i v := by
  rw [sub_def', O.a_add, O.a_neg, ← sub_def']
theorem n_sub (u v : V) : O.n (u - v) = O.n u - O.n v := by
  rw [sub_def', O.n_add, O.n_neg, ← sub_def']
theorem c_sub (u v : V) : O.c (u - v) = O.c u - O.c v := by
  rw [sub_def', O.c_add, O.c_neg, ← sub_def']

theorem dyx (v : V) : O.d y (O.d x v) = O.d x (O.d y v) := O.d_comm ..
theorem dzx (v : V) : O.d z (O.d x v) = O.d x (O.d z v) := O.d_comm ..
theorem dzy (v : V) : O.d z (O.d y v) = O.d y (O.d z v) := O.d_comm ..
theorem daxy (v : V) : O.d x (O.a y v) = O.a y (O.d x v) := O.d_a_ne _ _ _ (by decide)
theorem daxz (v : V) : O.d x (O.a z v) = O.a z (O.d x v) := O.d_a_ne _ _ _ (by decide)
theorem dayx (v : V) : O.d y (O.a x v) = O.a x (O.d y v) := O.d_a_ne _ _ _ (by decide)
theorem dayz (v : V) : O.d y (O.a z v) = O.a z (O.d y v) := O.d_a_ne _ _ _ (by decide)
theorem dazx (v : V) : O.d z (O.a x v) = O.a x (O.d z v) := O.d_a_ne _ _ _ (by decide)
theorem dazy (v : V) : O.d z (O.a y v) = O.a y (O.d z v) := O.d_a_ne _ _ _ (by decide)

/-- TT tensors written in five components, with the constraints solved for `∂_z`. -/
theorem tt_solve {T : Tensor V} (h : IsTT O T) :
    T y x = T x y ∧ T z x = T x z ∧ T z y = T y z ∧ T z z = -(T x x) - T y y ∧
    O.d z (T x z) = -(O.d x (T x x)) - O.d y (T x y) ∧
    O.d z (T y z) = -(O.d x (T x y)) - O.d y (T y y) ∧
    O.d z (T x x) = O.d x (T x z) + O.d y (T y z) - O.d z (T y y) := by
  have s1 := h.symm y x
  have s2 := h.symm z x
  have s3 := h.symm z y
  have tr := h.trace
  have dx := h.div x
  have dy := h.div y
  have dz := h.div z
  simp only [sum3] at tr dx dy dz
  have e : T z z = -(T x x) - T y y := by grind
  rw [s1, s2] at dx
  rw [s3] at dy
  rw [e, d_sub, O.d_neg] at dz
  refine ⟨s1, s2, s3, e, ?_, ?_, ?_⟩ <;> grind
end

/-- Normalize every component, then close the linear goal. -/
macro "weyl" O:term "using" h:term : tactic => `(tactic| (
  obtain ⟨s1, s2, s3, s4, e1, e2, e3⟩ := tt_solve $O $h
  simp only [Ops.lap, Ops.LN, Ops.w, Ops.symGrad, Ops.M, Ops.curl, Ops.across, sum3,
    s1, s2, s3, s4, e1, e2, e3,
    ($O).d_add, ($O).d_neg, ($O).a_add, ($O).a_neg, ($O).n_add, ($O).n_neg, ($O).c_add, ($O).c_neg,
    d_sub, a_sub, n_sub, c_sub, ($O).d_n, ($O).d_a_same, ($O).d_c,
    daxy, daxz, dayx, dayz, dazx, dazy, dyx, dzx, dzy]
  try grind))

/-- Lemma 3.2: the curl of a TT tensor is TT. -/
theorem curl_tt (O : Ops V) {T : Tensor V} (h : IsTT O T) : IsTT O (O.curl T) where
  symm := by intro i j; cases i <;> cases j <;> weyl O using h
  trace := by weyl O using h
  div := by intro j; cases j <;> weyl O using h

/-- Lemma 3.2: `curl² = -Δ` on TT tensors. -/
theorem curl_curl (O : Ops V) {T : Tensor V} (h : IsTT O T) (i j : Axis) :
    O.curl (O.curl T) i j = -(O.lap (T i j)) := by
  cases i <;> cases j <;> weyl O using h

/-- The tensor on the right of Eq. (5.2) is TT. -/
theorem corrected_tt (O : Ops V) {T : Tensor V} (h : IsTT O T) :
    IsTT O (fun i j => O.LN (T i j) + O.symGrad (O.w T) i j) where
  symm := by intro i j; cases i <;> cases j <;> weyl O using h
  trace := by weyl O using h
  div := by intro j; cases j <;> weyl O using h

/-- `𝓜 T + c T` is TT. -/
theorem M_add_tt (O : Ops V) {T : Tensor V} (h : IsTT O T) :
    IsTT O (fun i j => O.M T i j + O.c (T i j)) where
  symm := by intro i j; cases i <;> cases j <;> weyl O using h
  trace := by weyl O using h
  div := by intro j; cases j <;> weyl O using h

/-- `-Δ(N T) + symmetrized gradient = 𝓜 T + c T`: the term `T/R` survives. -/
theorem electric_local (O : Ops V) {T : Tensor V} (h : IsTT O T) (i j : Axis) :
    -(O.lap (O.n (T i j))) + O.symGrad (O.w T) i j = O.M T i j + O.c (T i j) := by
  cases i <;> cases j <;> weyl O using h

/-- Eq. (5.4), with `2 a × H` written as the symmetrized sum. -/
theorem curl_form (O : Ops V) {T : Tensor V} (h : IsTT O T) (i j : Axis) :
    O.n (O.curl (O.curl T) i j) + (O.across (O.curl T) i j + O.across (O.curl T) j i)
      = O.M T i j := by
  cases i <;> cases j <;> weyl O using h

/-- The local form of Eq. (5.5): here every undifferentiated term cancels. -/
theorem magnetic_local (O : Ops V) {T : Tensor V} (h : IsTT O T) (i j : Axis) :
    O.curl (fun p q => O.LN (T p q) + O.symGrad (O.w T) p q) i j = O.M (O.curl T) i j := by
  cases i <;> cases j <;> weyl O using h

/-- What Lemma 5.1 uses about the TT projector. -/
structure IsProjector (O : Ops V) (P : Tensor V → Tensor V) : Prop where
  add : ∀ S T, P (fun i j => S i j + T i j) = fun i j => P S i j + P T i j
  fixes : ∀ T, IsTT O T → P T = T
  kills : ∀ u, P (O.symGrad u) = fun _ _ => 0
  lap : ∀ T, P (fun i j => -(O.lap (T i j))) = fun i j => -(O.lap (P T i j))

theorem proj_of_add_symGrad {O : Ops V} {P : Tensor V → Tensor V} (hP : IsProjector O P)
    (S : Tensor V) (u : Axis → V) (h : IsTT O (fun i j => S i j + O.symGrad u i j)) :
    P S = fun i j => S i j + O.symGrad u i j := by
  have e := hP.fixes _ h
  rw [hP.add, hP.kills] at e
  rw [← e]
  funext i j
  have e' := congrFun (congrFun e i) j
  grind

/-- **Lemma 5.1**, Eqs. (5.2)-(5.5). -/
theorem lemma_5_1 (O : Ops V) {P : Tensor V → Tensor V} (hP : IsProjector O P)
    {T : Tensor V} (h : IsTT O T) :
    (P (fun i j => O.LN (T i j)) = fun i j => O.LN (T i j) + O.symGrad (O.w T) i j) ∧
    ((fun i j => -(O.lap (P (fun p q => O.n (T p q)) i j))) =
      fun i j => O.M T i j + O.c (T i j)) ∧
    ((fun i j => O.n (O.curl (O.curl T) i j)
        + (O.across (O.curl T) i j + O.across (O.curl T) j i)) = O.M T) ∧
    (O.curl (P (fun i j => O.LN (T i j))) = O.M (O.curl T)) := by
  have h2 := proj_of_add_symGrad hP (fun i j => O.LN (T i j)) (O.w T) (corrected_tt O h)
  refine ⟨h2, ?_, ?_, ?_⟩
  · have hl : (fun i j => -(O.lap (O.n (T i j))) + O.symGrad (O.w T) i j)
        = fun i j => O.M T i j + O.c (T i j) := by
      funext i j; exact electric_local O h i j
    have ht : IsTT O (fun i j => -(O.lap (O.n (T i j))) + O.symGrad (O.w T) i j) := by
      rw [hl]; exact M_add_tt O h
    rw [← hP.lap, proj_of_add_symGrad hP (fun i j => -(O.lap (O.n (T i j)))) (O.w T) ht, hl]
  · funext i j; exact curl_form O h i j
  · rw [h2]; funext i j; exact magnetic_local O h i j

#print axioms lemma_5_1
#print axioms curl_tt
#print axioms curl_curl

end Graviton51
