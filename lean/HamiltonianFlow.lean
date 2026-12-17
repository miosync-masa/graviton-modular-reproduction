import InverseLap

/-! Proposition 5.2, induced-flow part. This file starts with the explicit
Hamilton equations, and proves their action on the electric and magnetic
curvatures. It does not yet take the first variation of the quadratic energy. -/

noncomputable section

open Graviton.Axis

namespace Graviton.SchwartzFourier

abbrev CoreTensor := Graviton51.Tensor V

def electric (h : CoreTensor) : CoreTensor :=
  fun i j => (1 / 2 : ℂ) • negativeLapLin (h i j)

def magnetic (R : ℝ) (hR : R ≠ 0) (p : CoreTensor) : CoreTensor :=
  (ballOps R hR).curl p

/-- The momentum-to-metric block before adding the nonlocal correction. -/
def einsteinHdot (R : ℝ) (p : CoreTensor) : CoreTensor :=
  (2 : ℂ) • ballProjector (fun i j => nV R (p i j))

/-- The explicit metric velocity in Proposition 5.2. -/
def correctedHdot (R : ℝ) (p : CoreTensor) : CoreTensor :=
  einsteinHdot R p - (2 : ℂ) • (fun i j => cV R (inverseNegativeLap (p i j)))

/-- The explicit momentum velocity, shared by the corrected and Einstein blocks. -/
def momentumDot (R : ℝ) (hR : R ≠ 0) (h : CoreTensor) : CoreTensor :=
  (-(1 / 2) : ℂ) • ballProjector (fun i j => (ballOps R hR).LN (h i j))

/-- N curl B + 2 a × B, with symmetrization expanded. -/
def curvatureRhs (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) : CoreTensor :=
  fun i j => nV R ((ballOps R hR).curl T i j) +
    ((ballOps R hR).across T i j + (ballOps R hR).across T j i)

private theorem half_double (f : V) : (1 / 2 : ℂ) • ((2 : ℂ) • f) = f := by
  rw [smul_smul]
  norm_num

private theorem negativeLap_c (R : ℝ) (f : V) :
    negativeLapLin (cV R f) = cV R (negativeLapLin f) := by
  exact map_smul negativeLapLin (1 / (R : ℂ)) f

private theorem lapInv_c (R : ℝ) (f : V) :
    negativeLapLin (cV R (inverseNegativeLap f)) = cV R f := by
  rw [negativeLap_c]
  change cV R (negativeLapV (inverseNegativeLap f)) = cV R f
  rw [negativeLapV_inverse]

private theorem curvatureRhs_smul (R : ℝ) (hR : R ≠ 0) (c : ℂ) (T : CoreTensor) :
    curvatureRhs R hR (c • T) = c • curvatureRhs R hR T := by
  have hd (i : Axis) (f : V) : (ballOps R hR).d i (c • f) = c • (ballOps R hR).d i f :=
    Subtype.ext (map_smul (partialD i) c f.val)
  have ha (i : Axis) (f : V) : (ballOps R hR).a i (c • f) = c • (ballOps R hR).a i f := by
    apply Subtype.ext
    change (-(1 / (R : ℂ))) • coordMul i (c • f.val) =
      c • ((-(1 / (R : ℂ))) • coordMul i f.val)
    rw [map_smul, smul_comm]
  have hn (f : V) : nV R (c • f) = c • nV R f := by
    apply Subtype.ext
    change lapseMul R (c • f.val) = c • lapseMul R f.val
    simp only [lapseMul, quadSum, map_smul, ← smul_add]
    rw [smul_comm (-(1 / (2 * (R : ℂ)))) c, smul_comm ((R : ℂ) / 2) c,
      ← smul_add]
  funext i j
  cases i <;> cases j <;>
    simp only [curvatureRhs, Graviton51.Ops.curl, Graviton51.Ops.across, Pi.smul_apply,
      hd, ha, ← smul_sub, hn, ← smul_add]

private theorem curl_smul (R : ℝ) (hR : R ≠ 0) (c : ℂ) (T : CoreTensor) :
    (ballOps R hR).curl (c • T) = c • (ballOps R hR).curl T := by
  have hd (i : Axis) (f : V) : (ballOps R hR).d i (c • f) = c • (ballOps R hR).d i f :=
    Subtype.ext (map_smul (partialD i) c f.val)
  funext i j
  cases i <;> simp only [Graviton51.Ops.curl, Pi.smul_apply, hd, ← smul_sub]

theorem electric_einstein (R : ℝ) (hR : R ≠ 0) (p : CoreTensor)
    (hp : TT (pack p).val) :
    electric (einsteinHdot R p) =
      fun i j => curvatureRhs R hR (magnetic R hR p) i j + cV R (p i j) := by
  have hlemma := ball_lemma_5_1 R hR p hp
  funext i j
  have hE := congrFun (congrFun hlemma.2.1 i) j
  have hM := congrFun (congrFun hlemma.2.2.1 i) j
  change negativeLapLin (ballProjector (fun a b => nV R (p a b)) i j) =
    (ballOps R hR).M p i j + cV R (p i j) at hE
  change curvatureRhs R hR (magnetic R hR p) i j = (ballOps R hR).M p i j at hM
  simp only [electric, einsteinHdot, Pi.smul_apply, map_smul, half_double]
  rw [hE, hM]

/-- After the nonlocal correction the electric equation has no residual P/R. -/
theorem electric_corrected (R : ℝ) (hR : R ≠ 0) (p : CoreTensor)
    (hp : TT (pack p).val) :
    electric (correctedHdot R p) = curvatureRhs R hR (magnetic R hR p) := by
  have he := electric_einstein R hR p hp
  funext i j
  have hei := congrFun (congrFun he i) j
  simp only [electric, correctedHdot, Pi.sub_apply, Pi.smul_apply,
    map_sub, map_smul, smul_sub, half_double, lapInv_c]
  change electric (einsteinHdot R p) i j - cV R (p i j) = _
  rw [hei, add_sub_cancel_right]

/-- Both charges give the same magnetic equation, with the same local Weyl flow. -/
theorem magnetic_velocity (R : ℝ) (hR : R ≠ 0) (h : CoreTensor)
    (hh : TT (pack h).val) :
    magnetic R hR (momentumDot R hR h) = -curvatureRhs R hR (electric h) := by
  let O := ballOps R hR
  have hTT := (pack_TT R hR h).mpr hh
  have hcTT := Graviton51.curl_tt O hTT
  have hcc : O.curl (O.curl h) = fun i j => negativeLapLin (h i j) := by
    funext i j
    exact Graviton51.curl_curl O hTT i j
  have h5 := (ball_lemma_5_1 R hR h hh).2.2.2
  have hM : O.M (O.curl h) = curvatureRhs R hR (O.curl (O.curl h)) := by
    funext i j
    exact (Graviton51.curl_form O hcTT i j).symm
  have he : electric h = (1 / 2 : ℂ) • O.curl (O.curl h) := by
    rw [hcc]
    rfl
  calc
    magnetic R hR (momentumDot R hR h) =
        (-(1 / 2) : ℂ) • O.curl (ballProjector (fun i j => O.LN (h i j))) :=
      curl_smul R hR _ _
    _ = (-(1 / 2) : ℂ) • curvatureRhs R hR (O.curl (O.curl h)) := by
      rw [show O.curl (ballProjector (fun i j => O.LN (h i j))) = O.M (O.curl h) from h5, hM]
    _ = -curvatureRhs R hR (electric h) := by
      rw [he, curvatureRhs_smul, neg_smul]

/-- The concrete corrected Hamilton equations induce both Weyl equations. -/
theorem corrected_hamiltonian_weyl_flow (R : ℝ) (hR : R ≠ 0) (h p : CoreTensor)
    (hh : TT (pack h).val) (hp : TT (pack p).val) :
    electric (correctedHdot R p) = curvatureRhs R hR (magnetic R hR p) ∧
      magnetic R hR (momentumDot R hR h) = -curvatureRhs R hR (electric h) :=
  ⟨electric_corrected R hR p hp, magnetic_velocity R hR h hh⟩

#print axioms electric_einstein
#print axioms corrected_hamiltonian_weyl_flow


/-- The electric data determine the metric data on the compact-frequency core. -/
theorem electric_injective : Function.Injective electric := by
  intro h k he
  funext i j
  apply negativeLapV_injective
  have hx := congrFun (congrFun he i) j
  change (1 / 2 : ℂ) • negativeLapLin (h i j) =
    (1 / 2 : ℂ) • negativeLapLin (k i j) at hx
  have hy := congrArg (fun u : V => (2 : ℂ) • u) hx
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at hy
  exact hy

/-- The magnetic data determine TT momentum data: apply curl a second
time and cancel the invertible negative Laplacian. -/
theorem magnetic_injective_on_tt (R : ℝ) (hR : R ≠ 0) (p q : CoreTensor)
    (hp : TT (pack p).val) (hq : TT (pack q).val)
    (he : magnetic R hR p = magnetic R hR q) : p = q := by
  let O := ballOps R hR
  have hz := congrArg O.curl he
  funext i j
  apply negativeLapV_injective
  have hz' := congrFun (congrFun hz i) j
  change O.curl (O.curl p) i j = O.curl (O.curl q) i j at hz'
  rw [Graviton51.curl_curl O ((pack_TT R hR p).mpr hp),
    Graviton51.curl_curl O ((pack_TT R hR q).mpr hq)] at hz'
  exact hz'

#print axioms electric_injective
#print axioms magnetic_injective_on_tt


private theorem tt_smul (R : ℝ) (hR : R ≠ 0) (T : CoreTensor)
    (hT : Graviton51.IsTT (ballOps R hR) T) (c : ℂ) :
    Graviton51.IsTT (ballOps R hR) (c • T) := by
  have hd (i : Axis) (f : V) : (ballOps R hR).d i (c • f) = c • (ballOps R hR).d i f :=
    Subtype.ext (map_smul (partialD i) c f.val)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Pi.smul_apply, hT.symm i j]
  · simp only [Graviton51.sum3, Pi.smul_apply, ← smul_add]
    change c • Graviton51.sum3 (fun i => T i i) = 0
    rw [hT.trace, smul_zero]
  · intro j
    simp only [Graviton51.sum3, Pi.smul_apply, hd, ← smul_add]
    change c • Graviton51.sum3 (fun i => (ballOps R hR).d i (T i j)) = 0
    rw [hT.div, smul_zero]

private theorem tt_sub (R : ℝ) (hR : R ≠ 0) (S T : CoreTensor)
    (hS : Graviton51.IsTT (ballOps R hR) S) (hT : Graviton51.IsTT (ballOps R hR) T) :
    Graviton51.IsTT (ballOps R hR) (S - T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Pi.sub_apply, hS.symm i j, hT.symm i j]
  · have hs := hS.trace
    have ht := hT.trace
    simp only [Graviton51.sum3, Pi.sub_apply] at hs ht ⊢
    have he : (S .x .x - T .x .x) + (S .y .y - T .y .y) + (S .z .z - T .z .z) =
        (S .x .x + S .y .y + S .z .z) - (T .x .x + T .y .y + T .z .z) := by abel
    rw [he, hs, ht, sub_zero]
  · intro j
    let O := ballOps R hR
    have hs := hS.div j
    have ht := hT.div j
    simp only [Graviton51.sum3, Pi.sub_apply, Graviton51.d_sub] at hs ht ⊢
    have he :
      (O.d .x (S .x j) - O.d .x (T .x j)) +
          (O.d .y (S .y j) - O.d .y (T .y j)) +
          (O.d .z (S .z j) - O.d .z (T .z j)) =
        (O.d .x (S .x j) + O.d .y (S .y j) + O.d .z (S .z j)) -
          (O.d .x (T .x j) + O.d .y (T .y j) + O.d .z (T .z j)) := by abel
    rw [he, hs, ht, sub_zero]

private theorem ballProjector_TT (R : ℝ) (hR : R ≠ 0) (T : CoreTensor)
    (hs : ∀ i j, T i j = T j i) : Graviton51.IsTT (ballOps R hR) (ballProjector T) := by
  apply (pack_TT R hR _).mpr
  unfold ballProjector
  rw [pack_unpack]
  exact projectPosition_range_TT _ (fun i j => congrArg Subtype.val (hs i j))

/-- Both explicit velocities take values in the TT phase space. -/
theorem corrected_velocity_tt (R : ℝ) (hR : R ≠ 0) (h p : CoreTensor)
    (hh : TT (pack h).val) (hp : TT (pack p).val) :
    TT (pack (correctedHdot R p)).val ∧ TT (pack (momentumDot R hR h)).val := by
  have hHt := (pack_TT R hR h).mpr hh
  have hPt := (pack_TT R hR p).mpr hp
  constructor
  · apply (pack_TT R hR _).mp
    apply tt_sub R hR
    · apply tt_smul
      exact ballProjector_TT R hR _ (fun i j => congrArg (nV R) (hPt.symm i j))
    · apply tt_smul
      exact tt_smul R hR _ (inverseNegativeLap_TT R hR p hPt) (1 / (R : ℂ))
  · apply (pack_TT R hR _).mp
    apply tt_smul
    exact ballProjector_TT R hR _ (fun i j => congrArg ((ballOps R hR).LN) (hHt.symm i j))

#print axioms corrected_velocity_tt

end Graviton.SchwartzFourier
