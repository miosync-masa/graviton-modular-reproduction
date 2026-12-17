import ReducedHamiltonian

/-! Lemma 5.3: the dual momentum block on the Schwartz TT core.
All pairings are actual real spatial integrals. -/

noncomputable section

open scoped SchwartzMap
open Graviton.Axis

namespace Graviton.SchwartzFourier

private theorem vp_add_r (f g h : V) : vpair f (g + h) = vpair f g + vpair f h :=
  pairing_add_right _ _ _
private theorem vp_sub_r (f g h : V) : vpair f (g - h) = vpair f g - vpair f h := by
  simp only [sub_eq_add_neg, pairing_add_right, pairing_neg_right, Submodule.coe_add,
    Submodule.coe_neg, vpair]
private theorem vp_sub_l (f g h : V) : vpair (f - g) h = vpair f h - vpair g h := by
  simp only [sub_eq_add_neg, pairing_add_left, pairing_neg_left, Submodule.coe_add,
    Submodule.coe_neg, vpair]
private theorem vp_zero_r (f : V) : vpair f 0 = 0 := by
  simp [vpair, pairing]

private theorem vp_c (R : ℝ) (f g : V) : vpair f (cV R g) = (1 / R) * vpair f g := by
  rw [← vpair_real_smul]
  congr 2
  push_cast
  rfl

private theorem vp_a (R : ℝ) (i : Axis) (f g : V) :
    vpair f (aV R i g) = vpair (aV R i f) g := by
  change pairing f.val ((-(1 / (R : ℂ))) • coordMul i g.val) =
    pairing ((-(1 / (R : ℂ))) • coordMul i f.val) g.val
  apply real_multiplier_symmetric _ _ _ _ (fun u => -(1 / R) * u (index i))
  all_goals
    intro u
    simp only [SchwartzMap.smul_apply, coordMul_apply, coordCLM_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring

variable (R : ℝ) (hR : R ≠ 0)

local notation "O" => ballOps R hR
local notation "C" => Graviton51.Ops.curl (ballOps R hR)

private theorem expand_curl (T : CoreTensor) (j : Axis) :
    Graviton51.sum3 (fun a => Graviton51.sum3 (fun b => vpair (dV b (T a j)) (nV R (dV b (T a j))))) -
      Graviton51.sum3 (fun a => vpair (C T a j) (nV R (C T a j))) =
    Graviton51.sum3 (fun a => Graviton51.sum3 (fun b => vpair (dV b (T a j)) (nV R (dV a (T b j))))) := by
  have hn (f g : V) : nV R (f - g) = nV R f - nV R g := Graviton51.n_sub O f g
  have hd (i : Axis) (f : V) : (O).d i f = dV i f := rfl
  simp only [Graviton51.sum3, Graviton51.Ops.curl, hd]
  simp only [hn, vp_sub_r, vp_sub_l]
  ring

private theorem ibp_first (T : CoreTensor) (hT : Graviton51.IsTT O T) (a j : Axis) :
    Graviton51.sum3 (fun b => vpair (dV b (T a j)) (nV R (dV a (T b j)))) =
      -(Graviton51.sum3 (fun b => vpair (aV R b (T a j)) (dV a (T b j)))) := by
  have hi (b : Axis) : vpair (dV b (T a j)) (nV R (dV a (T b j))) =
      -(vpair (aV R b (T a j)) (dV a (T b j))) -
        vpair (T a j) (nV R (dV a (dV b (T b j)))) := by
    have h := vpair_partial (T a j) (nV R (dV a (T b j))) b
    have hn (f : V) : dV b (nV R f) = aV R b f + nV R (dV b f) := (O).d_n b f
    have hd (f : V) : dV b (dV a f) = dV a (dV b f) := (O).d_comm b a f
    rw [hn, hd, vp_add_r, vp_a] at h
    linarith
  have hz : Graviton51.sum3 (fun b => vpair (T a j) (nV R (dV a (dV b (T b j))))) = 0 := by
    have hd (f g : V) : dV a (f + g) = dV a f + dV a g := (O).d_add a f g
    have hn (f g : V) : nV R (f + g) = nV R f + nV R g := (O).n_add f g
    have ht : Graviton51.sum3 (fun b => dV b (T b j)) = 0 := hT.div j
    have hf : nV R (dV a (Graviton51.sum3 (fun b => dV b (T b j)))) = 0 := by
      rw [ht]
      have hd0 := hd 0 0
      simp only [add_zero, left_eq_add] at hd0
      have hn0 := hn 0 0
      simp only [add_zero, left_eq_add] at hn0
      rw [hd0, hn0]
    simpa only [Graviton51.sum3, hd, hn, vp_add_r, vp_zero_r] using congrArg (vpair (T a j)) hf
  simp only [Graviton51.sum3, hi] at *
  linarith

private theorem ibp_second (T : CoreTensor) (hT : Graviton51.IsTT O T) (b j : Axis) :
    -(Graviton51.sum3 (fun a => vpair (aV R b (T a j)) (dV a (T b j)))) =
      -(1 / R) * vpair (T b j) (T b j) := by
  have hi (a : Axis) :
      -(vpair (aV R b (T a j)) (dV a (T b j))) =
        vpair (T b j) (dV a (aV R b (T a j))) := by
    rw [vpair_partial]
    rw [neg_neg]
    exact pairing_comm _ _
  have hh (a : Axis) : dV a (aV R b (T a j)) =
      (if a = b then -(cV R (T b j)) else 0) + aV R b (dV a (T a j)) := by
    by_cases h : a = b
    · subst a
      simpa only [if_pos rfl] using (O).d_a_same b (T b j)
    · simpa only [if_neg h, zero_add] using (O).d_a_ne a b (T a j) h
  have hz : Graviton51.sum3 (fun a => vpair (T b j) (aV R b (dV a (T a j)))) = 0 := by
    have ha (f g : V) : aV R b (f + g) = aV R b f + aV R b g := (O).a_add b f g
    have ht : Graviton51.sum3 (fun a => dV a (T a j)) = 0 := hT.div j
    have hf : aV R b (Graviton51.sum3 (fun a => dV a (T a j))) = 0 := by
      rw [ht]
      have ha0 := ha 0 0
      simpa only [add_zero, left_eq_add] using ha0
    simpa only [Graviton51.sum3, ha, vp_add_r, vp_zero_r] using congrArg (vpair (T b j)) hf
  have hc : Graviton51.sum3 (fun a => vpair (T b j) (if a = b then -(cV R (T b j)) else 0)) =
      -(1 / R) * vpair (T b j) (T b j) := by
    have hneg (f g : V) : vpair f (-g) = -vpair f g := pairing_neg_right _ _
    cases b <;> simp [Graviton51.sum3, vp_zero_r, hneg, vp_c, neg_mul]
  simp only [Graviton51.sum3, neg_add_rev, hi, hh, vp_add_r]
  simp only [Graviton51.sum3] at hz hc
  linarith

/-- The weighted gradient-minus-curl identity in Lemma 5.3. -/
theorem weighted_grad_sub_curl (T : CoreTensor) (hT : Graviton51.IsTT O T) :
    metricDensityIntegral R T - momentumDensityIntegral R (C T) =
      -(1 / R) * tensorPair T T := by
  have hj (j : Axis) :
      Graviton51.sum3 (fun a => Graviton51.sum3 (fun b => vpair (dV b (T a j)) (nV R (dV b (T a j))))) -
        Graviton51.sum3 (fun a => vpair (C T a j) (nV R (C T a j))) =
      -(1 / R) * Graviton51.sum3 (fun a => vpair (T a j) (T a j)) := by
    rw [expand_curl R hR T j]
    have hs := fun a => ibp_first R hR T hT a j
    have ht := fun b => ibp_second R hR T hT b j
    rw [show (fun a => Graviton51.sum3 (fun b => vpair (dV b (T a j))
      (nV R (dV a (T b j))))) = _ from funext hs]
    simp only [Graviton51.sum3] at ht ⊢
    linear_combination ht x + ht y + ht z
  simp only [metricDensityIntegral, momentumDensityIntegral, tensorPair, Graviton51.sum3]
  simp only [Graviton51.sum3] at hj
  linear_combination hj x + hj y + hj z

/-- The middle expression in Lemma 5.3, with the actual ball Hessian
acting by multiplication by −δₐᵦ/R. -/
def lapseHessianIntegral (T : CoreTensor) : ℝ :=
  Graviton51.sum3 (fun j => Graviton51.sum3 (fun a => Graviton51.sum3 (fun b =>
    vpair (T a j) (if a = b then -(cV R (T b j)) else 0))))

theorem lapseHessianIntegral_eq (T : CoreTensor) :
    lapseHessianIntegral R T = -(1 / R) * tensorPair T T := by
  have hneg (f g : V) : vpair f (-g) = -vpair f g := pairing_neg_right _ _
  simp [lapseHessianIntegral, tensorPair, Graviton51.sum3, vp_zero_r, hneg, vp_c]
  ring

theorem weighted_grad_sub_curl_hessian (T : CoreTensor) (hT : Graviton51.IsTT O T) :
    metricDensityIntegral R T - momentumDensityIntegral R (C T) =
      lapseHessianIntegral R T := by
  rw [weighted_grad_sub_curl R hR T hT, lapseHessianIntegral_eq]

private theorem curl_symmetric (T U : CoreTensor) : tensorPair T (C U) = tensorPair (C T) U := by
  have hd (i : Axis) (f : V) : (O).d i f = dV i f := rfl
  simp only [tensorPair, Graviton51.sum3, Graviton51.Ops.curl, hd]
  simp only [vp_sub_r, vp_sub_l]
  simp only [show ∀ f g i, vpair f (dV i g) = -vpair (dV i f) g from vpair_partial]
  ring

/-- Inverse curl on TT data: curl composed with the inverse of −Δ. -/
def dualPotential (P : CoreTensor) : CoreTensor :=
  C (fun i j => inverseNegativeLap (P i j))

theorem dualPotential_TT (P : CoreTensor) (hP : Graviton51.IsTT O P) :
    Graviton51.IsTT O (dualPotential R hR P) :=
  Graviton51.curl_tt O (inverseNegativeLap_TT R hR P hP)

theorem curl_dualPotential (P : CoreTensor) (hP : Graviton51.IsTT O P) :
    C (dualPotential R hR P) = P := by
  funext i j
  unfold dualPotential
  rw [Graviton51.curl_curl O (inverseNegativeLap_TT R hR P hP)]
  exact negativeLapV_inverse (P i j)

theorem dualPotential_curl (T : CoreTensor) (hT : Graviton51.IsTT O T) :
    dualPotential R hR (C T) = T := by
  have hc := Graviton51.curl_tt O hT
  have he := curl_dualPotential R hR (C T) hc
  have hd := dualPotential_TT R hR (C T) hc
  funext i j
  apply negativeLapV_injective
  change -(Graviton51.Ops.lap O (dualPotential R hR (C T) i j)) = -(Graviton51.Ops.lap O (T i j))
  rw [← Graviton51.curl_curl O hd, ← Graviton51.curl_curl O hT, he]

theorem dualPotential_L2 (P : CoreTensor) (hP : Graviton51.IsTT O P) :
    tensorPair (dualPotential R hR P) (dualPotential R hR P) =
      tensorPair P (fun i j => inverseNegativeLap (P i j)) := by
  conv_lhs => arg 2; unfold dualPotential
  rw [curl_symmetric, curl_dualPotential R hR P hP]

/-- With Z = curl⁻¹ P the correction is absorbed into the weighted gradient. -/
theorem dual_momentum (P : CoreTensor) (hP : Graviton51.IsTT O P) :
    metricDensityIntegral R (dualPotential R hR P) =
      momentumDensityIntegral R P - inverseDensityIntegral R P := by
  have h := weighted_grad_sub_curl R hR _ (dualPotential_TT R hR P hP)
  rw [curl_dualPotential R hR P hP, dualPotential_L2 R hR P hP] at h
  simp only [inverseDensityIntegral, tensorPair, Graviton51.sum3, vp_c] at *
  linarith

/-- The corrected Hamiltonian is precisely the dual gradient form in the paper. -/
theorem quadraticEnergy_dual (κ : ℝ) (h P : CoreTensor) (hP : Graviton51.IsTT O P) :
    quadraticEnergy R hR κ h P =
      κ * ((1 / 4) * metricDensityIntegral R h +
        metricDensityIntegral R (dualPotential R hR P)) := by
  rw [quadraticEnergy_integrated, dual_momentum R hR P hP]
  ring

#print axioms weighted_grad_sub_curl_hessian
#print axioms dualPotential_curl
#print axioms dualPotential_L2
#print axioms quadraticEnergy_dual

end Graviton.SchwartzFourier
