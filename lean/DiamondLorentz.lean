import DiamondFiniteMixing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Cartesian boost blocks and their action on two-forms. -/
noncomputable section
open Matrix Complex Graviton.Axis

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 1800000

def boostNorm (a x y z : ℝ) : ℝ := a^2 - (x^2+y^2+z^2)

def boostMatrixNum (a x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := boostNorm a x y z
  !![a^2+x^2+y^2+z^2, -2*a*x, -2*a*y, -2*a*z;
     -2*a*x, d+2*x^2, 2*x*y, 2*x*z;
     -2*a*y, 2*y*x, d+2*y^2, 2*y*z;
     -2*a*z, 2*z*x, 2*z*y, d+2*z^2]

def boostMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0;0,-1,0,0;0,0,-1,0;0,0,0,-1]

theorem boostMatrixNum_preserves_metric (a x y z : ℝ) :
    (boostMatrixNum a x y z)ᵀ * boostMetric * boostMatrixNum a x y z =
      boostNorm a x y z ^ 2 • boostMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, boostMatrixNum, boostMetric, boostNorm] <;> ring

def boostMatrix (a x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (boostNorm a x y z)⁻¹ • boostMatrixNum a x y z

theorem boostMatrix_preserves_metric (a x y z : ℝ) (hd : boostNorm a x y z ≠ 0) :
    (boostMatrix a x y z)ᵀ * boostMetric * boostMatrix a x y z = boostMetric := by
  unfold boostMatrix
  rw [Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    boostMatrixNum_preserves_metric, smul_smul, smul_smul]
  have h : (boostNorm a x y z)⁻¹ * (boostNorm a x y z)⁻¹ * boostNorm a x y z ^ 2 = 1 := by
    field_simp
  rw [h, one_smul]

theorem boostMatrix_abs_det (a x y z : ℝ) (hd : boostNorm a x y z ≠ 0) :
    |(boostMatrix a x y z).det| = 1 := by
  have hη : boostMetric.det ≠ 0 := by
    have e : boostMetric = Matrix.diagonal (![1,-1,-1,-1] : Fin 4 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [boostMetric]
    rw [e, Matrix.det_diagonal, Fin.prod_univ_four]
    change (1 * (-1) * (-1) * (-1) : ℝ) ≠ 0
    norm_num
  have h := congrArg Matrix.det (boostMatrix_preserves_metric a x y z hd)
  simp only [Matrix.det_mul, Matrix.det_transpose] at h
  have he : (boostMatrix a x y z).det ^ 2 = 1 := by
    apply (mul_left_inj' hη).mp
    linear_combination h
  rw [← sq_abs] at he
  nlinarith [abs_nonneg (boostMatrix a x y z).det]

end Graviton.SchwartzFourier
