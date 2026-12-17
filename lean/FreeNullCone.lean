import CurvatureInput

/-! Algebraic cancellation of the projected equation-transpose symbol
on the negative-time-frequency massless cone. -/

noncomputable section

open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

/-- Real angular cross product, without the Fourier factor i. -/
def angularRotation (n : Vec ℂ) : Tensor ℂ →ₗ[ℂ] Tensor ℂ :=
  (-I) • unitCurl n

theorem angularRotation_apply (n : Vec ℂ) (S : Tensor ℂ) (i j : Axis) :
    angularRotation n S i j = sum3 (fun a => sum3 (fun b => eps i a b * n a * S b j)) := by
  let u := sum3 (fun a => sum3 (fun b => eps i a b * n a * S b j))
  change -I * (I * u) = u
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- The repeated rotation is the negative identity on the transverse
fiber. No angular basis or helicity choice is required. -/
theorem angularRotation_sq (n : Vec ℂ) (hn : dot n n = 1)
    (S : Tensor ℂ) (hS : FiberTT n S) : angularRotation n (angularRotation n S) = -S := by
  have hcol (j : Axis) : col S n j = 0 := by
    simpa only [col, row, dot, sum3, hS.symm x j, hS.symm y j, hS.symm z j] using hS.transv j
  funext i j
  have hh : angularRotation n (angularRotation n S) i j =
      n i * col S n j - dot n n * S i j := by
    cases i <;> simp only [angularRotation_apply, col, dot, sum3, eps] <;> ring
  rw [hh, hcol, hn]
  simp

/-- At a nonzero Fourier mode the magnetic map is minus the angular
rotation after TT projection. -/
theorem angularB_eq_neg_rotation (n : Vec ℂ) (S : Tensor ℂ) :
    angularB n S = -angularRotation n (angularE n S) := by
  funext i j
  change I * unitCurl n (angularE n S) i j = -((-I) * unitCurl n (angularE n S) i j)
  ring

/-- Algebraic free null test for the already projected scalar Fourier
derivative symbols. With negative temporal frequency the transpose
contributes ik(p+Jq, q−Jp); the magnetic map is −J. The complete
unprojected test identity additionally needs projection-curl
compatibility and Fourier differentiation of the test action. -/
theorem projected_null_cone_symbol (n : Vec ℂ) (hn : dot n n = 1)
    (p q : Tensor ℂ) (hp : FiberTT n p) (k : ℝ) :
    (((k : ℂ) * I) • (p + angularRotation n q)) -
      angularRotation n (((k : ℂ) * I) • (q - angularRotation n p)) = 0 := by
  rw [map_smul, map_sub, angularRotation_sq n hn p hp, sub_neg_eq_add, add_comm (angularRotation n q) p, sub_self]

#print axioms angularRotation_sq
#print axioms projected_null_cone_symbol

def symTensor (S : Tensor ℂ) : Tensor ℂ :=
  fun i j => (S i j + S j i) / 2

set_option maxHeartbeats 1800000 in
/-- Apply the symmetric curl before projecting, or the ordinary curl
after projecting. The projected input carries the same spin-two curl. -/
theorem project_sym_rotation (n : Vec ℂ) (hn : dot n n = 1)
    (S : Tensor ℂ) (hS : ∀ i j, S i j = S j i) :
    project n (symTensor (angularRotation n S)) =
      angularRotation n (project n S) := by
  have hJ (T : Tensor ℂ) (i j : Axis) : angularRotation n T i j =
      sum3 (fun a => sum3 (fun b => eps i a b * n a * T b j)) := by
    let u := sum3 (fun a => sum3 (fun b => eps i a b * n a * T b j))
    change -I * (I * u) = u
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  funext i j
  have hx := (show S z x = S x z from hS z x)
  have hy := (show S y x = S x y from hS y x)
  have hz := (show S z y = S y z from hS z y)
  simp only [dot, sum3] at hn
  cases i <;> cases j <;>
    simp only [project, hJ, symTensor, row, col, scalar, dot, tr, sum3, eps, delta,
      hx, hy, hz, if_pos, if_neg, reduceCtorEq, not_false_eq_true,
      zero_mul, one_mul, neg_mul, add_zero, zero_add]
  · ring
  · linear_combination ((S x z * n x + S y z * n y + S z z * n z) / 2) * hn
  · linear_combination -((S x y * n x + S y y * n y + S y z * n z) / 2) * hn
  · linear_combination -((S x z * n x + S y z * n y + S z z * n z) / 2) * hn
  · ring
  · linear_combination ((S x x * n x + S x y * n y + S x z * n z) / 2) * hn
  · linear_combination ((S x y * n x + S y y * n y + S y z * n z) / 2) * hn
  · linear_combination -((S x x * n x + S x y * n y + S x z * n z) / 2) * hn
  · ring

#print axioms project_sym_rotation

end Graviton.SchwartzFourier
