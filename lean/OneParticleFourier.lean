import DualMomentum

/-! The Fourier calculation of Lemma 6.1, with Mathlib's 2π convention.
In these coordinates the paper's physical momentum is k = 2πξ. -/

noncomputable section

open scoped SchwartzMap RealInnerProductSpace
open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

def scaleK : ℂ := 2 * (Real.pi : ℂ)

theorem scaleK_ne_zero : scaleK ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem coord_basis (i j : Axis) :
    coordCLM i (basis j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [coordCLM_apply, basis, index, EuclideanSpace.single_apply]

private theorem symbol_eq_coord (i : Axis) (ξ : Space) :
    symbol (basis i) ξ = (scaleK * I) * coordCLM i ξ := by
  simp [symbol, scaleK, coordCLM_apply, basis, EuclideanSpace.inner_single_left]

private theorem coordMul_partial (i : Axis) (F : SMap) :
    partialD i (coordMul i F) = coordMul i (partialD i F) + F := by
  ext ξ
  change fderiv ℝ (fun η => F η * coordCLM i η) ξ (basis i) =
    partialD i F ξ * coordCLM i ξ + F ξ
  rw [fderiv_fun_mul (F.differentiable ξ) ((coordCLM i).differentiable ξ),
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    coord_basis, if_true, mul_one]
  change F ξ + coordCLM i ξ * partialD i F ξ = _
  ring

private theorem ft_coord (i : Axis) (f : SMap) :
    ft (coordMul i f) = gradientFactor⁻¹ • partialD i (ft f) := by
  ext ξ
  rw [SchwartzMap.smul_apply, smul_eq_mul, partial_ft, ← mul_assoc,
    inv_mul_cancel₀ gradientFactor_ne_zero, one_mul]

private theorem ft_partial (i : Axis) (f : SMap) :
    ft (partialD i f) = (scaleK * I) • coordMul i (ft f) := by
  ext ξ
  rw [partialD, ft_directional, symbol_eq_coord,
    SchwartzMap.smul_apply, smul_eq_mul, coordMul_apply]
  ring

/-- The Laplacian in Mathlib's ξ coordinates (without its Fourier sign). -/
def frequencyLap (F : SMap) : SMap :=
  partialD x (partialD x F) + partialD y (partialD y F) + partialD z (partialD z F)

/-- ξ⋅∇ξ. This is also k⋅∇k. -/
def frequencyEuler (F : SMap) : SMap :=
  coordMul x (partialD x F) + coordMul y (partialD y F) + coordMul z (partialD z F)

/-- Fourier transform of the quadratic lapse, with Δₖ = (2π)⁻² Δξ. -/
theorem ft_lapse (R : ℝ) (f : SMap) :
    ft (lapseMul R f) = ((R : ℂ) / 2) • ft f +
      ((1 / (2 * (R : ℂ))) / scaleK^2) • frequencyLap (ft f) := by
  have hsq : (-(1 / (2 * (R : ℂ)))) * (gradientFactor⁻¹ * gradientFactor⁻¹) =
      (1 / (2 * (R : ℂ))) / scaleK^2 := by
    have hg : gradientFactor = -(scaleK * I) := rfl
    rw [hg]
    by_cases hR : (R : ℂ) = 0
    · simp [hR]
    · field_simp [scaleK_ne_zero, I_ne_zero, hR]
      rw [I_sq]
  simp only [lapseMul, quadSum, frequencyLap, map_add, map_smul, ft_coord,
    smul_add, smul_smul, hsq]

private theorem ft_coord_partial (i : Axis) (f : SMap) :
    ft (coordMul i (partialD i f)) = -(coordMul i (partialD i (ft f)) + ft f) := by
  rw [ft_coord, ft_partial, map_smul, coordMul_partial, smul_smul]
  have h : gradientFactor⁻¹ * (scaleK * I) = -1 := by
    change (-(scaleK * I))⁻¹ * (scaleK * I) = -1
    rw [inv_neg, neg_mul, inv_mul_cancel₀ (mul_ne_zero scaleK_ne_zero I_ne_zero)]
  rw [h, neg_one_smul]

/-- One weighted derivative, transformed without expanding Δξ(kᵢ F).
Summing these and using the coordinate product rules gives the radial expression. -/
theorem ft_weighted_direction (R : ℝ) (i : Axis) (f : SMap) :
    ft (-(partialD i (lapseMul R (partialD i f)))) =
      scaleK^2 • coordMul i
        (((R : ℂ) / 2) • coordMul i (ft f) +
          ((1 / (2 * (R : ℂ))) / scaleK^2) • frequencyLap (coordMul i (ft f))) := by
  have hs : -(scaleK * I * (scaleK * I)) = scaleK^2 := by
    calc
      _ = -(scaleK^2 * I^2) := by ring
      _ = _ := by rw [I_sq]; ring
  have hl (c : ℂ) (F : SMap) : frequencyLap (c • F) = c • frequencyLap F := by
    simp only [frequencyLap, map_smul, smul_add]
  rw [map_neg, ft_partial, ft_lapse, ft_partial, hl]
  rw [smul_comm ((R : ℂ) / 2) (scaleK * I)]
  rw [smul_comm ((1 / (2 * (R : ℂ))) / scaleK^2) (scaleK * I)]
  rw [← smul_add, map_smul, smul_smul, ← neg_smul, hs]

private theorem partial_coordMul (i j : Axis) (F : SMap) :
    partialD i (coordMul j F) = coordMul j (partialD i F) +
      (if j = i then F else 0) := by
  by_cases h : j = i
  · subst j
    simpa only [if_pos rfl] using coordMul_partial i F
  · rw [if_neg h, add_zero]
    ext ξ
    change fderiv ℝ (fun η => F η * coordCLM j η) ξ (basis i) =
      partialD i F ξ * coordCLM j ξ
    rw [fderiv_fun_mul (F.differentiable ξ) ((coordCLM j).differentiable ξ),
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      coord_basis, if_neg h, mul_zero, zero_add]
    change coordCLM j ξ * partialD i F ξ = _
    ring

private theorem frequencyLap_coord (i : Axis) (F : SMap) :
    frequencyLap (coordMul i F) = coordMul i (frequencyLap F) + 2 • partialD i F := by
  cases i <;> simp [frequencyLap, partial_coordMul, map_add, two_nsmul] <;> abel

theorem coordSq_sum (ξ : Space) :
    coordCLM x ξ ^ 2 + coordCLM y ξ ^ 2 + coordCLM z ξ ^ 2 = (‖ξ‖ : ℂ)^2 := by
  have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
  have h := congrArg Complex.ofReal hnorm
  push_cast at h
  simpa only [coordCLM_apply, index] using h.symm

/-- Eq. (6.2)'s weighted Laplacian formula, with its explicit scale conversion:
the terms are R²|k|² F, |ξ|²Δξ F and 2ξ⋅∇ξ F. -/
theorem ft_metricLin (R : ℝ) (hR : R ≠ 0) (f : V) (ξ : Space) :
    ft (metricLin R hR f).val ξ =
      (1 / (2 * (R : ℂ))) *
        ((R : ℂ)^2 * (scaleK * (‖ξ‖ : ℂ))^2 * ft f.val ξ +
          (‖ξ‖ : ℂ)^2 * frequencyLap (ft f.val) ξ + 2 * frequencyEuler (ft f.val) ξ) := by
  let F := ft f.val
  have hs (i : Axis) :
      ft (-(partialD i (lapseMul R (partialD i f.val)))) ξ =
        scaleK ^ 2 * (((R : ℂ) / 2) * (F ξ * coordCLM i ξ) +
          ((1 / (2 * (R : ℂ))) / scaleK ^ 2) *
            (frequencyLap F ξ * coordCLM i ξ + 2 * partialD i F ξ)) * coordCLM i ξ := by
    rw [ft_weighted_direction, frequencyLap_coord]
    simp only [SchwartzMap.smul_apply, smul_eq_mul, SchwartzMap.add_apply, coordMul_apply,
      two_nsmul, SchwartzMap.add_apply]
    dsimp only [F]
    ring
  change ft (-(partialD x (lapseMul R (partialD x f.val)) +
    partialD y (lapseMul R (partialD y f.val)) +
    partialD z (lapseMul R (partialD z f.val)))) ξ = _
  rw [neg_add, neg_add]
  simp only [map_add, SchwartzMap.add_apply, hs]
  change _ = (1 / (2 * (R : ℂ))) * ((R : ℂ)^2 * (scaleK * (‖ξ‖ : ℂ))^2 * F ξ +
    (‖ξ‖ : ℂ)^2 * frequencyLap F ξ + 2 * frequencyEuler F ξ)
  simp only [mul_pow, ← coordSq_sum ξ]
  simp only [frequencyEuler, SchwartzMap.add_apply, coordMul_apply]
  field_simp [scaleK_ne_zero, Complex.ofReal_ne_zero.mpr hR]
  ring

#print axioms ft_lapse
#print axioms ft_metricLin

end Graviton.SchwartzFourier
