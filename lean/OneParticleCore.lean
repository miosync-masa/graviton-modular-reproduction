import RadialMultiplier

/-! The projected one-particle differential operator on the same TT core.
Symmetry here is a core pairing identity, not essential self-adjointness. -/

noncomputable section

open scoped SchwartzMap RealInnerProductSpace
open Graviton.Axis

namespace Graviton.SchwartzFourier

def tensorPower (a : ℝ) (T : CoreTensor) : CoreTensor :=
  fun i j => dPower a (T i j)

def weightedTensor (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) : CoreTensor :=
  fun i j => metricLin R hR (T i j)

def kCore (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) : CoreTensor :=
  tensorPower (-1 / 2) (ballProjector
    (weightedTensor R hR (ballProjector (tensorPower (-1 / 2) T))))

private theorem modeProject_scale (n : Vec ℂ) (T : Tensor ℂ) (c : ℂ) (i j : Axis) :
    project n (fun a b => c * T a b) i j = c * project n T i j := by
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

private theorem modeProject_core (T : CoreTensor) (ξ : Space) (i j : Axis) :
    ft (ballProjector T i j).val ξ =
      project (unitDirection ξ) (fun a b => ft (T a b).val ξ) i j := by
  change ftTensor (pack (ballProjector T)).val ξ i j = _
  unfold ballProjector
  rw [pack_unpack, projectPosition_symbol]
  rfl

theorem power_project_comm (a : ℝ) (T : CoreTensor) :
    tensorPower a (ballProjector T) = ballProjector (tensorPower a T) := by
  funext i j
  apply ftV_injective
  ext ξ
  change ft (dPower a (ballProjector T i j)).val ξ = _
  rw [ft_dPower, modeProject_core, modeProject_core]
  simp only [tensorPower, ft_dPower, modeProject_scale]

private theorem fixes_iff_tt (T : CoreTensor) (hs : ∀ i j, T i j = T j i) :
    ballProjector T = T ↔ TT (pack T).val := by
  constructor
  · intro h
    have ht : TT (pack (ballProjector T)).val := by
      unfold ballProjector
      rw [pack_unpack]
      exact projectPosition_range_TT _ (fun i j => congrArg Subtype.val (hs i j))
    simpa only [h] using ht
  · intro h
    unfold ballProjector
    rw [projectPosition_fixes _ h, unpack_pack]

theorem tensorPower_TT (a : ℝ) (T : CoreTensor) (hT : TT (pack T).val) :
    TT (pack (tensorPower a T)).val := by
  have hs (i j : Axis) : T i j = T j i := Subtype.ext (hT.1 i j)
  apply (fixes_iff_tt _ (fun i j => congrArg (dPower a) (hs i j))).mp
  change ballProjector (tensorPower a T) = tensorPower a T
  rw [← power_project_comm, (fixes_iff_tt T hs).mpr hT]

private theorem power_symmetric (a : ℝ) (f g : V) :
    vpair f (dPower a g) = vpair (dPower a f) g := by
  unfold vpair
  rw [← pairing_ft f.val, ← pairing_ft (dPower a f).val]
  apply real_multiplier_symmetric _ _ _ _ (fun ξ => kNorm ξ ^ a)
  all_goals intro ξ; rw [ft_dPower]; rfl

theorem tensorPower_symmetric (a : ℝ) (T U : CoreTensor) :
    tensorPair T (tensorPower a U) = tensorPair (tensorPower a T) U := by
  simp only [tensorPair, tensorPower, power_symmetric]

theorem kCore_TT (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) (hT : TT (pack T).val) :
    TT (pack (kCore R hR T)).val := by
  apply tensorPower_TT
  have ht := tensorPower_TT (-1 / 2) T hT
  have hp := (fixes_iff_tt _ (fun i j => Subtype.ext (ht.1 i j))).mpr ht
  change TT (pack (ballProjector (weightedTensor R hR
    (ballProjector (tensorPower (-1 / 2) T))))).val
  rw [hp]
  unfold ballProjector
  rw [pack_unpack]
  exact projectPosition_range_TT _ (fun i j => congrArg
    (fun f : V => (metricLin R hR f).val) (Subtype.ext (ht.1 i j)))

private theorem weightedTensor_symmetric (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor) :
    tensorPair T (weightedTensor R hR U) = tensorPair (weightedTensor R hR T) U := by
  have h (f g : V) : vpair f (metricLin R hR g) = vpair (metricLin R hR f) g :=
    (metricLin_symmetric R hR f g).trans (pairing_comm _ _)
  simp only [tensorPair, weightedTensor, h]

private theorem projector_fixes_tt (T : CoreTensor) (hT : TT (pack T).val) :
    ballProjector T = T :=
  (fixes_iff_tt T (fun i j => Subtype.ext (hT.1 i j))).mpr hT

/-- Symmetry for the spatial L² pairing, on the TT core. -/
theorem kCore_symmetric (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor)
    (hT : TT (pack T).val) (hU : TT (pack U).val) :
    tensorPair T (kCore R hR U) = tensorPair (kCore R hR T) U := by
  have ht := tensorPower_TT (-1 / 2) T hT
  have hu := tensorPower_TT (-1 / 2) U hU
  unfold kCore
  rw [projector_fixes_tt _ ht, projector_fixes_tt _ hu, tensorPower_symmetric,
    ← tensorPower_symmetric (-1 / 2) (ballProjector (weightedTensor R hR
      (tensorPower (-1 / 2) T))) U, tensorPair_projector _ _ ht,
    tensorPair_projector_left _ _ hu, weightedTensor_symmetric]

/-- Complex linearity of the radial powers, established on their common domain. -/
def dPowerLinear (a : ℝ) : V →ₗ[ℂ] V where
  toFun := dPower a
  map_add' f g := by
    apply ftV_injective
    ext ξ
    change ft (dPower a (f + g)).val ξ = ft ((dPower a f).val + (dPower a g).val) ξ
    rw [ft_dPower]
    change powerSymbol a ξ * ft (f.val + g.val) ξ = _
    simp only [map_add, SchwartzMap.add_apply, ft_dPower, mul_add]
  map_smul' c f := by
    apply ftV_injective
    ext ξ
    change ft (dPower a (c • f)).val ξ = ft (c • (dPower a f).val) ξ
    rw [ft_dPower]
    change powerSymbol a ξ * ft (c • f.val) ξ = _
    simp only [map_smul, SchwartzMap.smul_apply, smul_eq_mul, ft_dPower]
    ring

def tensorPowerLinear (a : ℝ) : CoreTensor →ₗ[ℂ] CoreTensor where
  toFun := tensorPower a
  map_add' T U := funext fun i => funext fun j => map_add (dPowerLinear a) (T i j) (U i j)
  map_smul' c T := funext fun i => funext fun j => map_smul (dPowerLinear a) c (T i j)

theorem tensorPower_composition (a b : ℝ) (T : CoreTensor) :
    tensorPower a (tensorPower b T) = tensorPower (a + b) T :=
  funext fun i => funext fun j => dPower_add_exponent a b (T i j)

theorem tensorPower_zero (T : CoreTensor) : tensorPower 0 T = T :=
  funext fun i => funext fun j => dPower_zero (T i j)

private theorem dPower_inverseLap (f : V) : dPower (-2) f = inverseNegativeLap f := by
  apply negativeLapV_injective
  rw [negativeLapV_inverse, ← dPower_two, dPower_add_exponent]
  norm_num
  exact dPower_zero f

private def radiusCorrection (R : ℝ) (T : CoreTensor) : CoreTensor :=
  fun i j => cV R (T i j)

private def lapseOnTensor (R : ℝ) (T : CoreTensor) : CoreTensor :=
  fun i j => nV R (T i j)

private theorem dnd_tensor (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) :
    tensorPower 1 (lapseOnTensor R (tensorPower 1 T)) =
      weightedTensor R hR T + radiusCorrection R T :=
  funext fun i => funext fun j => dPower_lapse_dPower R hR (T i j)

private theorem correction_eq_smul (R : ℝ) (T : CoreTensor) :
    radiusCorrection R T = (1 / (R : ℂ)) • T := rfl

private theorem projector_smul (c : ℂ) (T : CoreTensor) :
    ballProjector (c • T) = c • ballProjector T := by
  funext i j
  apply ftV_injective
  ext ξ
  have hs (f : V) : ft ((c • f : V).val) ξ = c * ft f.val ξ := by
    change ft (c • f.val) ξ = _
    rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  change ft (ballProjector (c • T) i j).val ξ = ft ((c • ballProjector T i j : V).val) ξ
  rw [modeProject_core, hs, modeProject_core]
  simp only [Pi.smul_apply, hs, modeProject_scale]

private theorem projector_sub (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor) :
    ballProjector (T - U) = ballProjector T - ballProjector U := by
  have h := (ballProjector_laws R hR).add T (-U)
  change ballProjector (T + -U) = _ at h
  rw [sub_eq_add_neg, h, ← neg_one_smul ℂ U, projector_smul, neg_one_smul]
  rfl

theorem momentum_block (R : ℝ) (hR : R ≠ 0) (P : CoreTensor)
    (hP : TT (pack P).val) :
    ballProjector (lapseOnTensor R P) -
      radiusCorrection R (fun i j => inverseNegativeLap (P i j)) =
      tensorPower (-1) (ballProjector (weightedTensor R hR (tensorPower (-1) P))) := by
  have h := dnd_tensor R hR (tensorPower (-1) P)
  rw [tensorPower_composition, show (1 : ℝ) + -1 = 0 by norm_num, tensorPower_zero] at h
  have h' := congrArg (tensorPowerLinear (-1)) h
  rw [map_add] at h'
  change tensorPower (-1) (tensorPower 1 (lapseOnTensor R P)) =
    tensorPower (-1) (weightedTensor R hR (tensorPower (-1) P)) +
    tensorPower (-1) (radiusCorrection R (tensorPower (-1) P)) at h'
  rw [tensorPower_composition, show (-1 : ℝ) + 1 = 0 by norm_num, tensorPower_zero,
    correction_eq_smul] at h'
  have hs : tensorPower (-1) ((1 / (R : ℂ)) • tensorPower (-1) P) =
      radiusCorrection R (fun i j => inverseNegativeLap (P i j)) := by
    change tensorPowerLinear (-1) ((1 / (R : ℂ)) • tensorPower (-1) P) = _
    rw [map_smul]
    change (1 / (R : ℂ)) • tensorPower (-1) (tensorPower (-1) P) = _
    rw [tensorPower_composition, show (-1 : ℝ) + -1 = -2 by norm_num]
    funext i j
    change (1 / (R : ℂ)) • dPower (-2) (P i j) = (1 / (R : ℂ)) • inverseNegativeLap (P i j)
    rw [dPower_inverseLap]
  rw [hs] at h'
  rw [power_project_comm, eq_sub_of_add_eq h'.symm]
  rw [projector_sub R hR, correction_eq_smul, projector_smul]
  congr 2
  symm
  apply projector_fixes_tt
  exact (pack_TT R hR _).mp (inverseNegativeLap_TT R hR _ ((pack_TT R hR _).mpr hP))

private def projectorLinear (R : ℝ) (hR : R ≠ 0) : CoreTensor →ₗ[ℂ] CoreTensor where
  toFun := ballProjector
  map_add' T U := (ballProjector_laws R hR).add T U
  map_smul' := projector_smul

private def weightedTensorLinear (R : ℝ) (hR : R ≠ 0) : CoreTensor →ₗ[ℂ] CoreTensor where
  toFun := weightedTensor R hR
  map_add' T U := funext fun i => funext fun j => map_add (metricLin R hR) (T i j) (U i j)
  map_smul' c T := funext fun i => funext fun j => map_smul (metricLin R hR) c (T i j)

def kCoreLinear (R : ℝ) (hR : R ≠ 0) : CoreTensor →ₗ[ℂ] CoreTensor :=
  (tensorPowerLinear (-1 / 2)).comp ((projectorLinear R hR).comp
    ((weightedTensorLinear R hR).comp ((projectorLinear R hR).comp (tensorPowerLinear (-1 / 2)))))

/-- The paper's complex coordinate u = ½ D^(1/2) h + i D^(-1/2) P. -/
def oneParticleCoordinate (h P : CoreTensor) : CoreTensor :=
  (1 / 2 : ℂ) • tensorPower (1 / 2) h + Complex.I • tensorPower (-1 / 2) P

private theorem kCore_metric_coord (R : ℝ) (hR : R ≠ 0) (h : CoreTensor) (hh : TT (pack h).val) :
    kCore R hR (tensorPower (1 / 2) h) =
      tensorPower (-1 / 2) (ballProjector (weightedTensor R hR h)) := by
  unfold kCore
  rw [tensorPower_composition, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    tensorPower_zero, projector_fixes_tt h hh]

private theorem kCore_momentum_coord (R : ℝ) (hR : R ≠ 0) (P : CoreTensor)
    (hP : TT (pack P).val) :
    kCore R hR (tensorPower (-1 / 2) P) =
      tensorPower (1 / 2) (ballProjector (lapseOnTensor R P) -
        radiusCorrection R (fun i j => inverseNegativeLap (P i j))) := by
  unfold kCore
  rw [tensorPower_composition, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
    projector_fixes_tt _ (tensorPower_TT (-1) P hP), momentum_block R hR P hP,
    tensorPower_composition, show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num]

/-- The velocity in the coordinate u is −i k_R u, without domain assumptions
beyond the concrete Schwartz TT core and nonzero radius. -/
theorem oneParticle_velocity (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) :
    oneParticleCoordinate (correctedHdot R P) (momentumDot R hR h) =
      (-Complex.I) • kCore R hR (oneParticleCoordinate h P) := by
  let A := ballProjector (lapseOnTensor R P)
  let B := radiusCorrection R (fun i j => inverseNegativeLap (P i j))
  let M := ballProjector (weightedTensor R hR h)
  have hm : kCoreLinear R hR (tensorPower (1 / 2) h) = tensorPower (-1 / 2) M :=
    kCore_metric_coord R hR h hh
  have hp : kCoreLinear R hR (tensorPower (-1 / 2) P) = tensorPower (1 / 2) (A - B) :=
    kCore_momentum_coord R hR P hP
  change (1 / 2 : ℂ) • tensorPowerLinear (1 / 2) ((2 : ℂ) • A - (2 : ℂ) • B) +
    Complex.I • tensorPowerLinear (-1 / 2) ((-(1 / 2) : ℂ) • M) =
      (-Complex.I) • kCoreLinear R hR
        ((1 / 2 : ℂ) • tensorPower (1 / 2) h + Complex.I • tensorPower (-1 / 2) P)
  simp only [map_add, map_smul, map_sub, hm, hp]
  change _ = (-Complex.I) • ((1 / 2 : ℂ) • tensorPowerLinear (-1 / 2) M +
    Complex.I • tensorPowerLinear (1 / 2) (A - B))
  simp only [map_sub, smul_sub, smul_add, smul_smul]
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← pow_two, Complex.I_sq, neg_neg]
  rw [hI, one_smul, one_smul]
  module

private theorem tensorPair_sub_right (T U W : CoreTensor) :
    tensorPair T (U - W) = tensorPair T U - tensorPair T W := by
  have hs (f g h : V) : vpair f (g - h) = vpair f g - vpair f h := by
    change pairing f.val (g.val - h.val) = _
    simp only [sub_eq_add_neg, pairing_add_right, pairing_neg_right, vpair]
  simp only [tensorPair, Graviton51.sum3, Pi.sub_apply, hs]
  ring

/-- The diagonal metric and momentum contributions have the exact normalization
of the dual energy. The real-slice complex-coordinate cross term is separate. -/
theorem oneParticle_diagonal_energy (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) :
    κ * ((1 / 4) * tensorPair (tensorPower (1 / 2) h)
      (kCore R hR (tensorPower (1 / 2) h)) +
      tensorPair (tensorPower (-1 / 2) P) (kCore R hR (tensorPower (-1 / 2) P))) =
      quadraticEnergy R hR κ h P := by
  have hm : tensorPair (tensorPower (1 / 2) h)
      (kCore R hR (tensorPower (1 / 2) h)) = metricDensityIntegral R h := by
    rw [kCore_metric_coord R hR h hh, ← tensorPower_symmetric, tensorPower_composition,
      show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, tensorPower_zero, tensorPair_projector _ _ hh]
    have hi (f : V) := (vpair_weighted R f f).symm
    change tensorPair h (weightedTensor R hR h) = _
    simp only [tensorPair, weightedTensor, metricDensityIntegral, Graviton51.sum3]
    have hj (i j : Axis) := hi (h i j)
    change ∀ i j, vpair (h i j) (metricLin R hR (h i j)) = _ at hj
    simp only [hj]
  have hp : tensorPair (tensorPower (-1 / 2) P) (kCore R hR (tensorPower (-1 / 2) P)) =
      momentumDensityIntegral R P - inverseDensityIntegral R P := by
    rw [kCore_momentum_coord R hR P hP, ← tensorPower_symmetric, tensorPower_composition,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, tensorPower_zero, tensorPair_sub_right,
      tensorPair_projector _ _ hP]
    rfl
  rw [hm, hp, quadraticEnergy_integrated]
  ring

#print axioms kCore_TT
#print axioms kCore_symmetric
#print axioms momentum_block
#print axioms oneParticle_velocity
#print axioms oneParticle_diagonal_energy

end Graviton.SchwartzFourier
