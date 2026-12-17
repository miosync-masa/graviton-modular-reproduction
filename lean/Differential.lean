import Section5

/-!
Differential-algebra stage of Lemma 5.1. The scalar carrier is a commutative
ring (not a field), so the interface does not exclude smooth functions with
zeros. Analytic realization on the paper's Schwartz core is a separate step.
-/

namespace Graviton.Differential
open Axis

variable {K : Type} [Lean.Grind.CommRing K]

def sum (f : Axis → K) : K := f x + f y + f z
def δ (i j : Axis) : K := if i = j then 1 else 0

structure Derivatives (K : Type) [Lean.Grind.CommRing K] where
  d : Axis → K → K
  add : ∀ i u v, d i (u + v) = d i u + d i v
  mul : ∀ i u v, d i (u * v) = d i u * v + u * d i v
  commute : ∀ i j u, d i (d j u) = d j (d i u)

variable (D : Derivatives K)

private theorem sum_congr {f g : Axis → K} (h : ∀ i, f i = g i) :
    sum f = sum g := congrArg sum (funext h)

private theorem sum_zero : sum (fun _ => (0 : K)) = 0 := by
  unfold sum
  grind

private theorem sum_add (f g : Axis → K) :
    sum (fun i => f i + g i) = sum f + sum g := by
  unfold sum
  grind

private theorem sum_neg (f : Axis → K) : sum (fun i => -f i) = -sum f := by
  unfold sum
  grind

private theorem sum_smul (f : Axis → K) (c : K) :
    sum (fun i => c * f i) = c * sum f := by
  unfold sum
  grind

private theorem sum_comm (F : Axis → Axis → K) :
    sum (fun i => sum (F i)) = sum (fun j => sum (fun i => F i j)) := by
  unfold sum
  grind

private theorem sum_eq_delta (f : Axis → K) (j : Axis) :
    sum (fun i => δ i j * f i) = f j := by
  cases j <;> simp [sum, δ] <;> grind

private theorem d_zero (i : Axis) : D.d i 0 = 0 := by
  have h := D.add i 0 0
  have hz : (0 : K) + 0 = 0 := by grind
  rw [hz] at h
  grind

private theorem d_one (i : Axis) : D.d i 1 = 0 := by
  have h := D.mul i 1 1
  have h1 : (1 : K) * 1 = 1 := by grind
  rw [h1] at h
  grind

private theorem d_neg (i : Axis) (u : K) : D.d i (-u) = -D.d i u := by
  have h := D.add i u (-u)
  have hz : u + -u = (0 : K) := by grind
  rw [hz, d_zero] at h
  grind

private theorem d_sum (i : Axis) (f : Axis → K) :
    D.d i (sum f) = sum (fun j => D.d i (f j)) := by simp only [sum, D.add]

def lap (u : K) : K := sum (fun i => D.d i (D.d i u))
def div (T : Tensor K) (j : Axis) : K := sum (fun i => D.d i (T i j))
def divVec (v : Vec K) : K := sum (fun i => D.d i (v i))
def trace (T : Tensor K) : K := sum (fun i => T i i)
def Symmetric (T : Tensor K) : Prop := ∀ i j, T i j = T j i

/-- Transversality here means divergence-free, not a pointwise matrix condition. -/
def TT (T : Tensor K) : Prop :=
  Symmetric T ∧ (∀ j, div D T j = 0) ∧ trace T = 0

def applyTensor (f : K → K) (T : Tensor K) : Tensor K := fun i j => f (T i j)

def tAdd (T U : Tensor K) : Tensor K := fun i j => T i j + U i j
def scale (c : K) (T : Tensor K) : Tensor K := fun i j => c * T i j
def contract (a : Vec K) (T : Tensor K) (j : Axis) : K :=
  sum (fun k => a k * T j k)
def gradSym (v : Vec K) (i j : Axis) : K := D.d i (v j) + D.d j (v i)
def advect (a : Vec K) (T : Tensor K) : Tensor K :=
  fun i j => sum (fun k => a k * D.d k (T i j))
def weightedL (N : K) (T : Tensor K) : Tensor K :=
  fun i j => -sum (fun m => D.d m (N * D.d m (T i j)))

private theorem div_add (T U : Tensor K) (j : Axis) :
    div D (tAdd T U) j = div D T j + div D U j := by
  simp only [div, tAdd, D.add, sum_add]

private theorem div_scale (N : K) (T : Tensor K) (j : Axis) :
    div D (scale N T) j =
      sum (fun i => D.d i N * T i j) + N * div D T j := by
  simp only [div, scale, D.mul, sum_add, sum_smul]

private theorem div_derivative (k : Axis) (T : Tensor K) (j : Axis) :
    div D (applyTensor (D.d k) T) j = D.d k (div D T j) := by
  simp only [div, applyTensor, d_sum]
  exact sum_congr (fun i => D.commute i k (T i j))

private theorem trace_derivative (k : Axis) (T : Tensor K) :
    trace (applyTensor (D.d k) T) = D.d k (trace T) := by
  simp only [trace, applyTensor, d_sum]

private theorem lap_mul (a b : K) :
    lap D (a * b) = lap D a * b + 2 * sum (fun i => D.d i a * D.d i b)
      + a * lap D b := by
  simp only [lap, D.mul, D.add, sum]
  grind

private theorem lap_const_grad (a c : K) (k : Axis)
    (h : ∀ i, D.d i a = -(c * δ i k))
    (hc : ∀ i, D.d i c = 0) : lap D a = 0 := by
  cases k <;> simp [lap, sum, h, δ, d_neg, hc, D.mul, d_zero, d_one] <;> grind

/-- The Hessian hypothesis is the quadratic ball lapse condition with c=1/R. -/
def Hessian (a : Vec K) (c : K) : Prop := ∀ i k, D.d i (a k) = -(c * δ i k)

private theorem div_contract (a : Vec K) (c : K) (T : Tensor K)
    (hH : Hessian D a c) (hT : TT D T) : divVec D (contract a T) = 0 := by
  have hpart : ∀ k, sum (fun i => D.d i (a k) * T i k) = -(c * T k k) := by
    intro k
    have hf : (fun i => D.d i (a k) * T i k) =
        (fun i => (-c) * (δ i k * T i k)) := by
      funext i
      rw [hH i k]
      grind
    rw [hf, sum_smul, sum_eq_delta]
    grind
  have hn : ∀ k, sum (fun i => a k * D.d i (T i k)) = 0 := by
    intro k
    rw [sum_smul]
    change a k * div D T k = 0
    rw [hT.2.1 k]
    grind
  calc
    divVec D (contract a T) =
        sum (fun i => sum (fun k => D.d i (a k) * T i k + a k * D.d i (T i k))) := by
      unfold divVec contract
      simp only [d_sum, D.mul]
    _ = sum (fun k => sum (fun i => D.d i (a k) * T i k + a k * D.d i (T i k))) :=
      sum_comm _
    _ = sum (fun k => -(c * T k k)) := by
      apply sum_congr
      intro k
      rw [sum_add, hpart, hn]
      grind
    _ = -(c * trace T) := by simp only [sum_neg, sum_smul, trace]
    _ = 0 := by rw [hT.2.2]; grind

private theorem lap_contract (a : Vec K) (c : K) (T : Tensor K) (j : Axis)
    (hH : Hessian D a c) (hc : ∀ i, D.d i c = 0) (hT : TT D T) :
    lap D (contract a T j) = sum (fun k => a k * lap D (T k j)) := by
  have hm : ∀ k, sum (fun i => D.d i (a k) * D.d i (T j k)) =
      -(c * D.d k (T j k)) := by
    intro k
    have hf : (fun i => D.d i (a k) * D.d i (T j k)) =
        (fun i => (-c) * (δ i k * D.d i (T j k))) := by
      funext i
      rw [hH i k]
      grind
    rw [hf, sum_smul, sum_eq_delta]
    grind
  calc
    lap D (contract a T j) = sum (fun k => lap D (a k * T j k)) := by
      unfold lap contract
      simp only [d_sum]
      exact sum_comm _
    _ = sum (fun k => (- (2 * c)) * D.d k (T k j) + a k * lap D (T k j)) := by
      apply sum_congr
      intro k
      rw [lap_mul, lap_const_grad D (a k) c k (fun i => hH i k) hc, hm]
      rw [hT.1 j k]
      grind
    _ = sum (fun k => a k * lap D (T k j)) := by
      rw [sum_add, sum_smul]
      change (-(2 * c)) * div D T j + _ = _
      rw [hT.2.1 j]
      grind

private theorem div_symGrad (v : Vec K) (j : Axis) :
    div D (gradSym D v) j = lap D (v j) + D.d j (divVec D v) := by
  simp only [div, gradSym, D.add, sum_add, lap, divVec, d_sum]
  apply congrArg (fun u => sum (fun i => D.d i (D.d i (v j))) + u)
  exact sum_congr (fun i => D.commute i j (v i))

private theorem trace_symGrad (v : Vec K) :
    trace (gradSym D v) = divVec D v + divVec D v := by
  simp only [trace, gradSym, divVec, sum_add]

private theorem div_weightedL (N : K) (a : Vec K) (c : K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) (hT : TT D T) (j : Axis) :
    div D (weightedL D N T) j = -sum (fun i => a i * lap D (T i j)) := by
  have hv : ∀ m, sum (fun i => D.d i (N * D.d m (T i j))) =
      sum (fun i => a i * D.d m (T i j)) := by
    intro m
    have hh := div_scale D N (applyTensor (D.d m) T) j
    rw [div_derivative, hT.2.1 j, d_zero] at hh
    simp only [div, scale, applyTensor, hN] at hh
    grind
  have hdelta : ∀ i, sum (fun m => D.d m (a i) * D.d m (T i j)) =
      -(c * D.d i (T i j)) := by
    intro i
    have he : (fun m => D.d m (a i) * D.d m (T i j)) =
        (fun m => (-c) * (δ m i * D.d m (T i j))) := by
      funext m
      rw [hH m i]
      grind
    rw [he, sum_smul, sum_eq_delta]
    grind
  calc
    div D (weightedL D N T) j =
        -sum (fun i => sum (fun m => D.d m (D.d i (N * D.d m (T i j))))) := by
      simp only [div, weightedL, d_neg, d_sum, sum_neg]
      apply congrArg Neg.neg
      apply sum_congr
      intro i
      exact sum_congr (fun m => D.commute i m _)
    _ = -sum (fun m => D.d m (sum (fun i => D.d i (N * D.d m (T i j))))) := by
      simp only [d_sum]
      rw [sum_comm]
    _ = -sum (fun m => D.d m (sum (fun i => a i * D.d m (T i j)))) := by
      simp only [hv]
    _ = -sum (fun i => sum (fun m =>
        D.d m (a i) * D.d m (T i j) + a i * D.d m (D.d m (T i j)))) := by
      simp only [d_sum, D.mul]
      rw [sum_comm]
    _ = -sum (fun i => (-c) * D.d i (T i j) + a i * lap D (T i j)) := by
      apply congrArg Neg.neg
      apply sum_congr
      intro i
      rw [sum_add, hdelta, sum_smul]
      unfold lap
      grind
    _ = _ := by
      rw [sum_add, sum_smul]
      change -((-c) * div D T j + _) = _
      rw [hT.2.1 j]
      grind

private theorem trace_weightedL (N : K) (T : Tensor K) (hT : TT D T) :
    trace (weightedL D N T) = 0 := by
  unfold trace weightedL
  rw [sum_neg, sum_comm]
  have hz : ∀ m, sum (fun i => D.d m (N * D.d m (T i i))) = 0 := by
    intro m
    rw [← d_sum, sum_smul, ← d_sum]
    change D.d m (N * D.d m (trace T)) = 0
    rw [hT.2.2, d_zero]
    have hm : N * (0 : K) = 0 := by grind
    rw [hm, d_zero]
  simp only [hz, sum_zero]
  grind

/-- The position-space representative for Π L_N T in Lemma 5.1 is TT.
No projection or transversality of the output is assumed. -/
theorem correctedL_TT (N : K) (a : Vec K) (c : K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) (hc : ∀ i, D.d i c = 0)
    (hT : TT D T) :
    TT D (tAdd (weightedL D N T) (gradSym D (contract a T))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [tAdd, weightedL, gradSym, hT.1 i j]
    grind
  · intro j
    rw [div_add, div_weightedL D N a c T hN hH hT, div_symGrad,
      div_contract D a c T hH hT, d_zero, lap_contract D a c T j hH hc hT]
    grind
  · simp only [trace, tAdd, sum_add]
    change trace (weightedL D N T) + trace (gradSym D (contract a T)) = 0
    rw [trace_weightedL D N T hT, trace_symGrad, div_contract D a c T hH hT]
    grind


private theorem tt_add (T U : Tensor K) (hT : TT D T) (hU : TT D U) :
    TT D (tAdd T U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [tAdd, hT.1 i j, hU.1 i j]
  · intro j
    rw [div_add, hT.2.1 j, hU.2.1 j]
    grind
  · simp only [trace, tAdd, sum_add]
    change trace T + trace U = 0
    rw [hT.2.2, hU.2.2]
    grind

private theorem tt_scale (c : K) (T : Tensor K) (hc : ∀ i, D.d i c = 0)
    (hT : TT D T) : TT D (scale c T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [scale, hT.1 i j]
  · intro j
    rw [div_scale, hT.2.1 j]
    have hz : (fun i => D.d i c * T i j) = (fun _ => (0 : K)) := by
      funext i
      rw [hc i]
      grind
    rw [hz, sum_zero]
    grind
  · simp only [trace, scale, sum_smul]
    change c * trace T = 0
    rw [hT.2.2]
    grind

private theorem tt_advect (a : Vec K) (c : K) (T : Tensor K)
    (hH : Hessian D a c) (hT : TT D T) :
    TT D (advect D a T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [advect, hT.1 i j]
  · intro j
    have hd : ∀ k, div D (scale (a k) (applyTensor (D.d k) T)) j =
        (-c) * D.d k (T k j) := by
      intro k
      rw [div_scale, div_derivative, hT.2.1 j, d_zero]
      have hδ : (fun i => D.d i (a k) * D.d k (T i j)) =
          (fun i => (-c) * (δ i k * D.d k (T i j))) := by
        funext i
        rw [hH i k]
        grind
      simp only [applyTensor]
      rw [hδ, sum_smul, sum_eq_delta]
      grind
    calc
      div D (advect D a T) j =
          sum (fun k => div D (scale (a k) (applyTensor (D.d k) T)) j) := by
        unfold div advect scale applyTensor
        simp only [d_sum]
        exact sum_comm _
      _ = (-c) * div D T j := by
        rw [show (fun k => div D (scale (a k) (applyTensor (D.d k) T)) j) =
          (fun k => (-c) * D.d k (T k j)) from funext hd, sum_smul]
        rfl
      _ = 0 := by rw [hT.2.1 j]; grind
  · unfold trace advect
    rw [sum_comm]
    have hh : ∀ k, sum (fun j => a k * D.d k (T j j)) = 0 := by
      intro k
      rw [sum_smul, ← d_sum]
      change a k * D.d k (trace T) = 0
      rw [hT.2.2, d_zero]
      grind
    simp only [hh, sum_zero]

def localElectric (N : K) (a : Vec K) (T : Tensor K) (i j : Axis) : K :=
  -(N * lap D (T i j)) - 2 * advect D a T i j
    + sum (fun k => a k * D.d i (T j k) + a k * D.d j (T i k))

def negativeLapProduct (N : K) (T : Tensor K) (i j : Axis) : K :=
  -lap D (N * T i j)

private theorem lap_lapse (N : K) (a : Vec K) (c : K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) :
    lap D N = -(3 * c) := by
  simp only [lap, sum, hN]
  rw [hH x x, hH y y, hH z z]
  simp only [δ]
  grind

private theorem weightedL_form (N : K) (a : Vec K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (i j : Axis) :
    weightedL D N T i j = -(N * lap D (T i j)) - advect D a T i j := by
  simp only [weightedL, D.mul, hN, sum_add, sum_smul, lap, advect]
  grind

private theorem lapProduct_form (N : K) (a : Vec K) (c : K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) (i j : Axis) :
    negativeLapProduct D N T i j =
      -(N * lap D (T i j)) - 2 * advect D a T i j + (3 * c) * T i j := by
  simp only [negativeLapProduct, lap_mul, lap_lapse D N a c hN hH, hN, advect]
  grind

private theorem grad_contract_form (a : Vec K) (c : K) (T : Tensor K)
    (hH : Hessian D a c) (hT : Symmetric T) (i j : Axis) :
    gradSym D (contract a T) i j =
      -(2 * c) * T i j + sum (fun k => a k * D.d i (T j k) + a k * D.d j (T i k)) := by
  have hpart : ∀ u v, sum (fun k => D.d u (a k) * T v k) = (-c) * T v u := by
    intro u v
    have hf : (fun k => D.d u (a k) * T v k) =
        (fun k => (-c) * (δ k u * T v k)) := by
      funext k
      have he : δ (K := K) u k = δ k u := by cases u <;> cases k <;> rfl
      rw [hH u k, he]
      grind
    rw [hf, sum_smul, sum_eq_delta]
  simp only [gradSym, contract, d_sum, D.mul, sum_add, hpart]
  have hs := hT j i
  grind

/-- The full product identity in the differential ring. Unlike the jet version,
the gradient, Laplacian and cross terms are built from the same derivatives. -/
theorem electric_remainder (N : K) (a : Vec K) (c : K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) (hT : Symmetric T) :
    tAdd (negativeLapProduct D N T) (gradSym D (contract a T)) =
      tAdd (localElectric D N a T) (scale c T) := by
  funext i j
  simp only [tAdd, lapProduct_form D N a c T hN hH, grad_contract_form D a c T hH hT,
    localElectric, scale]
  grind

/-- The entire right-hand side of the electric identity is TT, not just the
corrected weighted Laplacian. -/
theorem electric_remainder_TT (N : K) (a : Vec K) (c : K) (T : Tensor K)
    (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c) (hc : ∀ i, D.d i c = 0)
    (hT : TT D T) : TT D (tAdd (localElectric D N a T) (scale c T)) := by
  have he : tAdd (negativeLapProduct D N T) (gradSym D (contract a T)) =
      tAdd (tAdd (weightedL D N T) (gradSym D (contract a T)))
        (tAdd (scale (-1) (advect D a T)) (scale (3 * c) T)) := by
    funext i j
    simp only [tAdd, lapProduct_form D N a c T hN hH, weightedL_form D N a T hN, scale]
    grind
  rw [← electric_remainder D N a c T hN hH hT.1, he]
  apply tt_add D _ _ (correctedL_TT D N a c T hN hH hc hT)
  apply tt_add D
  · apply tt_scale D _ _ _ (tt_advect D a c T hH hT)
    intro i
    rw [d_neg, d_one]
    grind
  · apply tt_scale D _ _ _ hT
    intro i
    have h3 : (3 : K) = 1 + (1 + 1) := by grind
    rw [h3, D.mul, D.add, D.add, d_one, hc i]
    grind

/-- Algebraic interface to the Fourier projector. Its implementation on the
Schwartz core is not assumed to have been constructed here. -/
structure Projection (D : Derivatives K) where
  apply : Tensor K → Tensor K
  add : ∀ T U, apply (tAdd T U) = tAdd (apply T) (apply U)
  fixesTT : ∀ T, TT D T → apply T = T
  killsGrad : ∀ w, apply (gradSym D w) = fun _ _ => 0

/-- The electric identity given the structural properties of Π, not given the
identity as a hypothesis. The Fourier construction must discharge Projection. -/
theorem projected_electric (P : Projection D) (N : K) (a : Vec K) (c : K)
    (T : Tensor K) (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c)
    (hc : ∀ i, D.d i c = 0) (hT : TT D T) :
    P.apply (negativeLapProduct D N T) = tAdd (localElectric D N a T) (scale c T) := by
  have he := congrArg P.apply (electric_remainder D N a c T hN hH hT.1)
  rw [P.add, P.killsGrad, P.fixesTT _ (electric_remainder_TT D N a c T hN hH hc hT)] at he
  calc
    P.apply (negativeLapProduct D N T) =
        tAdd (P.apply (negativeLapProduct D N T)) (fun _ _ => 0) := by
      funext i j
      unfold tAdd
      grind
    _ = _ := he

#print axioms correctedL_TT
#print axioms electric_remainder
#print axioms electric_remainder_TT
#print axioms projected_electric



/-- The corrected weighted Laplacian from the first identity of Lemma 5.1. -/
theorem projected_weightedL (P : Projection D) (N : K) (a : Vec K) (c : K)
    (T : Tensor K) (hN : ∀ i, D.d i N = a i) (hH : Hessian D a c)
    (hc : ∀ i, D.d i c = 0) (hT : TT D T) :
    P.apply (weightedL D N T) =
      tAdd (weightedL D N T) (gradSym D (contract a T)) := by
  let S := tAdd (weightedL D N T) (gradSym D (contract a T))
  have he : P.apply S = S := P.fixesTT S (correctedL_TT D N a c T hN hH hc hT)
  change P.apply (tAdd (weightedL D N T) (gradSym D (contract a T))) = S at he
  rw [P.add, P.killsGrad] at he
  calc
    P.apply (weightedL D N T) =
        tAdd (P.apply (weightedL D N T)) (fun _ _ => 0) := by
      funext i j
      unfold tAdd
      grind
    _ = S := he

/-- One nonzero Fourier mode. The hypotheses are exactly the transform laws
needed here: additivity; TT maps to transverse, trace-free data; the symmetric
gradient maps to a longitudinal mode. The frequency magnitude and Fourier
factor are absorbed in the longitudinal vector. This interface has not yet
been instantiated with the analytic Fourier transform. -/
structure Mode (D : Derivatives K) (F : Type) [Lean.Grind.Field F] where
  direction : Vec F
  unit : Graviton.dot direction direction = 1
  transform : Tensor K → Tensor F
  add : ∀ T U i j, transform (tAdd T U) i j = transform T i j + transform U i j
  rowTT : ∀ T, TT D T → ∀ i, Graviton.row (transform T) direction i = 0
  colTT : ∀ T, TT D T → ∀ i, Graviton.col (transform T) direction i = 0
  traceTT : ∀ T, TT D T → Graviton.tr (transform T) = 0
  grad : ∀ w, ∃ v : Vec F, transform (gradSym D w) = Graviton.longitudinal direction v

/-- Assemble the differential proof and the explicit matrix projector.
No laws of a projected operator are assumed in this formulation. -/
theorem mode_projected_electric {F : Type} [Lean.Grind.Field F] (M : Mode D F)
    (N : K) (a : Vec K) (c : K) (T : Tensor K) (hN : ∀ i, D.d i N = a i)
    (hH : Hessian D a c) (hc : ∀ i, D.d i c = 0) (hT : TT D T) (i j : Axis) :
    Graviton.project M.direction (M.transform (negativeLapProduct D N T)) i j =
      M.transform (tAdd (localElectric D N a T) (scale c T)) i j := by
  let X := negativeLapProduct D N T
  let W := gradSym D (contract a T)
  let Y := tAdd (localElectric D N a T) (scale c T)
  have hXY : tAdd X W = Y := electric_remainder D N a c T hN hH hT.1
  have hY : TT D Y := electric_remainder_TT D N a c T hN hH hc hT
  obtain ⟨v, hv⟩ := M.grad (contract a T)
  change M.transform W = Graviton.longitudinal M.direction v at hv
  have hsum : M.transform Y = fun u w => M.transform X u w + M.transform W u w := by
    rw [← hXY]
    funext u w
    exact M.add X W u w
  have hp := congrArg (fun S => Graviton.project M.direction S i j) hsum
  simp only [Graviton.project_add, hv, Graviton.project_kills_longitudinal _ _ M.unit,
    Graviton.project_fixes _ _ (M.rowTT Y hY) (M.colTT Y hY) (M.traceTT Y hY)] at hp
  change Graviton.project M.direction (M.transform X) i j = M.transform Y i j
  grind

#print axioms projected_weightedL
#print axioms mode_projected_electric

end Graviton.Differential
