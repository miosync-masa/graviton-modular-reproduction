import Lean

/-!
# Algebraic seed for Section 5 of the graviton modular-generator paper

The Fourier projector is defined explicitly in a unit direction. The pointwise
product rule is modeled separately with algebraic jets over a characteristic-zero field. This file does not identify
the two models via a Fourier transform, or prove an analytic operator identity.
-/

namespace Graviton

inductive Axis where
  | x | y | z
  deriving DecidableEq, Repr

open Axis

abbrev Vec (K : Type) := Axis → K
abbrev Tensor (K : Type) := Axis → Axis → K

variable {K : Type} [Lean.Grind.Field K]

def sum3 (f : Axis → K) : K := f x + f y + f z

def dot (v w : Vec K) : K := sum3 (fun j => v j * w j)

def delta (i j : Axis) : K := if i = j then 1 else 0

def eps : Axis → Axis → Axis → K
  | x, y, z | y, z, x | z, x, y => 1
  | x, z, y | z, y, x | y, x, z => -1
  | _, _, _ => 0

def tr (S : Tensor K) : K := sum3 (fun i => S i i)

def row (S : Tensor K) (n : Vec K) (i : Axis) : K := dot (S i) n

def col (S : Tensor K) (n : Vec K) (j : Axis) : K := dot (fun i => S i j) n

def scalar (S : Tensor K) (n : Vec K) : K := dot n (row S n)

/-- Expansion of qSq - q tr(qS)/2, where q = I - n nᵀ and n is a unit direction. -/
def project (n : Vec K) (S : Tensor K) (i j : Axis) : K :=
  S i j - n i * col S n j - row S n i * n j + n i * n j * scalar S n
    - (delta i j - n i * n j) * (tr S - scalar S n) / 2

/-- A tensor already transverse and trace-free is fixed by the explicit formula. -/
theorem project_fixes (n : Vec K) (S : Tensor K)
    (hr : ∀ i, row S n i = 0) (hc : ∀ j, col S n j = 0)
    (ht : tr S = 0) (i j : Axis) :
    project n S i j = S i j := by
  have hs : scalar S n = 0 := by
    simp [scalar, dot, sum3, hr] <;> grind
  simp [project, hr, hc, ht, hs] <;> grind

def longitudinal (n w : Vec K) (i j : Axis) : K := n i * w j + w i * n j

/-- At a nonzero Fourier momentum, a symmetric gradient is killed by the
projector. Here w absorbs the momentum magnitude and Fourier factor. -/
theorem project_kills_longitudinal (n w : Vec K) (hn : dot n n = 1)
    (i j : Axis) : project n (longitudinal n w) i j = 0 := by
  have hrow : ∀ a, row (longitudinal n w) n a = n a * dot w n + w a := by
    intro a
    have he : row (longitudinal n w) n a =
        n a * dot w n + w a * dot n n := by
      unfold row dot sum3 longitudinal
      grind
    rw [he, hn]
    grind
  have hcol : ∀ a, col (longitudinal n w) n a = n a * dot w n + w a := by
    intro a
    have he : col (longitudinal n w) n a = row (longitudinal n w) n a := by
      unfold col row dot sum3 longitudinal
      grind
    rw [he, hrow]
  have hs : scalar (longitudinal n w) n = 2 * dot w n := by
    have he : scalar (longitudinal n w) n =
        dot n n * dot w n + dot w n := by
      change n x * row (longitudinal n w) n x + n y * row (longitudinal n w) n y +
        n z * row (longitudinal n w) n z = dot n n * dot w n + dot w n
      simp only [hrow, dot, sum3]
      grind
    rw [he, hn]
    grind
  have ht : tr (longitudinal n w) = 2 * dot w n := by
    unfold tr dot sum3 longitudinal
    grind
  unfold project
  rw [hrow, hcol, hs, ht]
  unfold longitudinal
  grind

/-- Symmetric input is preserved as symmetric. -/
theorem project_symmetric [Lean.Grind.IsCharP K 0] (n : Vec K) (S : Tensor K)
    (h : ∀ i j, S i j = S j i) (i j : Axis) :
    project n S i j = project n S j i := by
  have hr : ∀ a, col S n a = row S n a := by
    intro a
    unfold col row dot sum3
    change S x a * n x + S y a * n y + S z a * n z =
      S a x * n x + S a y * n y + S a z * n z
    rw [h x a, h y a, h z a]
  have hd : delta (K := K) i j = delta j i := by
    cases i <;> cases j <;> rfl
  simp only [project, hr]
  rw [hd]
  have hij := h i j
  grind

/-- The image is transverse in the second index. -/
theorem project_transverse (n : Vec K) (S : Tensor K) (hn : dot n n = 1)
    (i : Axis) : row (project n S) n i = 0 := by
  have hcontract : dot (col S n) n = scalar S n := by
    unfold col scalar dot sum3 row
    simp only [dot, sum3]
    grind
  have hdelta : dot (delta i) n = n i := by
    cases i <;> simp [dot, sum3, delta] <;> grind
  have hfactor : row (project n S) n i =
      row S n i - n i * dot (col S n) n - row S n i * dot n n
      + n i * dot n n * scalar S n
      - (dot (delta i) n - n i * dot n n) * (tr S - scalar S n) / 2 := by
    unfold row dot sum3
    simp only [project, row, dot, sum3]
    grind
  rw [hfactor, hcontract, hdelta, hn]
  grind

/-- The image has zero trace in three dimensions. -/
theorem project_trace [Lean.Grind.IsCharP K 0] (n : Vec K) (S : Tensor K) (hn : dot n n = 1) :
    tr (project n S) = 0 := by
  have hf : tr (project n S) =
      tr S - 2 * scalar S n + dot n n * scalar S n
        - (3 - dot n n) * (tr S - scalar S n) / 2 := by
    simp [tr, scalar, project, sum3, dot, row, col, delta]
    grind
  rw [hf, hn]
  grind

/-- Idempotence of the projector on symmetric tensors in a unit direction. -/
theorem project_idempotent [Lean.Grind.IsCharP K 0] (n : Vec K) (S : Tensor K) (hn : dot n n = 1)
    (h : ∀ i j, S i j = S j i) (i j : Axis) :
    project n (project n S) i j = project n S i j := by
  apply project_fixes
  · exact project_transverse n S hn
  · intro a
    have hc : col (project n S) n a = row (project n S) n a := by
      unfold col row dot sum3
      change project n S x a * n x + project n S y a * n y + project n S z a * n z =
        project n S a x * n x + project n S a y * n y + project n S a z * n z
      rw [project_symmetric n S h x a, project_symmetric n S h y a,
        project_symmetric n S h z a]
    rw [hc, project_transverse n S hn]
  · exact project_trace n S hn

/-- Linearity in the tensor argument, in coordinates. -/
theorem project_add (n : Vec K) (S T : Tensor K) (i j : Axis) :
    project n (fun a b => S a b + T a b) i j = project n S i j + project n T i j := by
  simp [project, col, row, tr, scalar, dot, sum3]
  grind

/-- If a Fourier-mode difference is longitudinal, it disappears. Combined
with the jet identity, this identifies exactly which TT and Fourier
compatibility lemmas the analytic theorem still needs. -/
theorem project_of_tt_plus_longitudinal (n w : Vec K) (T : Tensor K)
    (hn : dot n n = 1) (hr : ∀ i, row T n i = 0) (hc : ∀ j, col T n j = 0)
    (ht : tr T = 0) (i j : Axis) :
    project n (fun a b => T a b + longitudinal n w a b) i j = T i j := by
  rw [project_add, project_fixes n T hr hc ht, project_kills_longitudinal n w hn]
  grind

/-- The Levi-Civita contraction used for the curl term in Lemma 5.1. -/
theorem eps_contract (i a c d : Axis) :
    sum3 (fun b => eps (K := K) i a b * eps b c d) =
      delta i c * delta a d - delta i d * delta a c := by
  cases i <;> cases a <;> cases c <;> cases d <;>
    simp [sum3, eps, delta] <;> grind

/-- A scalar jet at one point: its value, gradient and Laplacian.
Keeping the Laplacian rather than the whole Hessian suffices for the product rule. -/
structure Jet (K : Type) where
  value : K
  grad : Vec K
  lap : K

def Jet.mul (f g : Jet K) : Jet K where
  value := f.value * g.value
  grad := fun k => f.grad k * g.value + f.value * g.grad k
  lap := f.lap * g.value + 2 * dot f.grad g.grad + f.value * g.lap

abbrev TensorJet (K : Type) := Axis → Axis → Jet K
abbrev Hessian (K : Type) := Axis → Axis → K

/-- ∂ᵢ(aₖ Tⱼₖ) + ∂ⱼ(aₖ Tᵢₖ) evaluated by the first-order product rule. -/
def gradientContraction (a : Vec K) (H : Hessian K) (T : TensorJet K) (i j : Axis) : K :=
  sum3 (fun k => H i k * (T j k).value + a k * (T j k).grad i
               + H j k * (T i k).value + a k * (T i k).grad j)

def localElectric (N : Jet K) (T : TensorJet K) (i j : Axis) : K :=
  -(N.value * (T i j).lap) - 2 * dot N.grad (T i j).grad
    + sum3 (fun k => N.grad k * (T j k).grad i + N.grad k * (T i k).grad j)

/-- Product-rule part of the electric identity in Lemma 5.1. In the ball,
c = 1/R, Hess N = -c I and ΔN = -3c. The gradient adds -2c T to the +3c T
coming from -Δ(NT). Showing that the combination is TT is a separate step. -/
theorem electricJet_remainder [Lean.Grind.IsCharP K 0] (N : Jet K) (H : Hessian K) (T : TensorJet K)
    (c : K) (hLap : N.lap = -(3 * c))
    (hHess : ∀ i j, H i j = -(c * delta i j))
    (hSym : ∀ i j, (T i j).value = (T j i).value) (i j : Axis) :
    -((N.mul (T i j)).lap) + gradientContraction N.grad H T i j =
      localElectric N T i j + c * (T i j).value := by
  have hs := hSym j i
  cases i <;> cases j <;>
    simp only [Jet.mul, gradientContraction, localElectric, hLap, hHess, delta,
      sum3, reduceCtorEq] at * <;>
    grind

#print axioms project_idempotent
#print axioms project_of_tt_plus_longitudinal
#print axioms project_fixes
#print axioms project_kills_longitudinal
#print axioms eps_contract
#print axioms electricJet_remainder

end Graviton
