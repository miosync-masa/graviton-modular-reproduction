import CoreParseval

/-! Restricted real symplectic pairing and the Hamilton equation associated
with the first variation. The projector may be inserted only because of the
proved spatial L² orthogonality against TT test tensors. -/

noncomputable section

open Graviton.Axis MeasureTheory

namespace Graviton.SchwartzFourier

private theorem tpair_comm (T U : CoreTensor) : tensorPair T U = tensorPair U T := by
  have he (i j : Axis) : vpair (T i j) (U i j) = vpair (U i j) (T i j) :=
    pairing_comm _ _
  simp only [tensorPair, he]

private theorem tpair_smul_right (T U : CoreTensor) (c : ℝ) :
    tensorPair T ((c : ℂ) • U) = c * tensorPair T U := by
  simp only [tensorPair, Pi.smul_apply, vpair_real_smul, Graviton51.sum3]
  ring

private theorem tpair_smul_left (T U : CoreTensor) (c : ℝ) :
    tensorPair ((c : ℂ) • T) U = c * tensorPair T U := by
  rw [tpair_comm, tpair_smul_right, tpair_comm U T]

private theorem tpair_sub_right (T U W : CoreTensor) :
    tensorPair T (U - W) = tensorPair T U - tensorPair T W := by
  have h (i j : Axis) : vpair (T i j) (U i j - W i j) =
      vpair (T i j) (U i j) - vpair (T i j) (W i j) := by
    change pairing (T i j).val ((U i j).val - (W i j).val) = _
    simp only [sub_eq_add_neg, pairing_add_right, pairing_neg_right, vpair]
  simp only [tensorPair, Pi.sub_apply, h, Graviton51.sum3]
  ring

private theorem tpair_sub_left (T U W : CoreTensor) :
    tensorPair (T - U) W = tensorPair T W - tensorPair U W := by
  rw [tpair_comm, tpair_sub_right, tpair_comm W T, tpair_comm W U]

abbrev PhasePoint := CoreTensor × CoreTensor

/-- Convention: Ω(X_Q, δ) = dQ[δ], so the metric velocity pairs with δp. -/
def reducedSymplectic (κ : ℝ) (v δ : PhasePoint) : ℝ :=
  κ * (tensorPair v.1 δ.2 - tensorPair v.2 δ.1)

def correctedVelocity (R : ℝ) (hR : R ≠ 0) (x : PhasePoint) : PhasePoint :=
  (correctedHdot R x.2, momentumDot R hR x.1)

theorem reducedSymplectic_velocity (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (x δ : PhasePoint) (hdh : TT (pack δ.1).val) (hdp : TT (pack δ.2).val) :
    reducedSymplectic κ (correctedVelocity R hR x) δ =
      κ * ((1 / 2) * tensorPair δ.1 (fun i j => metricLin R hR (x.1 i j)) +
        2 * tensorPair δ.2 (fun i j => momentumLin R hR (x.2 i j))) := by
  have hP : tensorPair (momentumDot R hR x.1) δ.1 =
      -(1 / 2) * tensorPair δ.1 (fun i j => metricLin R hR (x.1 i j)) := by
    unfold momentumDot
    have hc : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
    rw [hc, tpair_smul_left, tensorPair_projector_left δ.1 _ hdh]
    congr 1
    exact tpair_comm _ _
  have hH : tensorPair (correctedHdot R x.2) δ.2 =
      2 * tensorPair δ.2 (fun i j => momentumLin R hR (x.2 i j)) := by
    unfold correctedHdot einsteinHdot
    have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hc, tpair_sub_left, tpair_smul_left, tpair_smul_left,
      tensorPair_projector_left δ.2 _ hdp, tpair_comm _ δ.2, tpair_comm _ δ.2]
    have he : (fun i j => momentumLin R hR (x.2 i j)) =
        (fun i j => nV R (x.2 i j)) - (fun i j => cV R (inverseNegativeLap (x.2 i j))) := rfl
    rw [he, tpair_sub_right]
    ring
  simp only [reducedSymplectic, correctedVelocity, hH, hP]
  ring

/-- The explicit corrected velocity is Hamiltonian for the quadratic form,
tested against every reduced TT variation. -/
theorem integratedEnergy_hamilton_equation (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (x δ : PhasePoint) (hdh : TT (pack δ.1).val) (hdp : TT (pack δ.2).val) :
    HasDerivAt
      (fun t : ℝ => quadraticEnergy R hR κ
        (tensorShift x.1 δ.1 t) (tensorShift x.2 δ.2 t))
      (reducedSymplectic κ (correctedVelocity R hR x) δ) 0 := by
  rw [reducedSymplectic_velocity R hR κ x δ hdh hdp]
  exact quadraticEnergy_firstVariation R hR κ x.1 x.2 δ.1 δ.2

#print axioms integratedEnergy_hamilton_equation


private theorem vpair_self_nonneg (f : V) : 0 ≤ vpair f f := real_inner_self_nonneg

private theorem vpair_self_zero (f : V) (hf : vpair f f = 0) : f = 0 := by
  have hL : intoL2 f.val = 0 := inner_self_eq_zero.mp hf
  apply Subtype.ext
  apply SchwartzMap.injective_toLp 2 volume
  change intoL2 f.val = intoL2 0
  rw [hL, map_zero]

theorem tensorPair_self_zero (T : CoreTensor) (h : tensorPair T T = 0) : T = 0 := by
  have hn (i j : Axis) : 0 ≤ vpair (T i j) (T i j) := vpair_self_nonneg _
  simp only [tensorPair, Graviton51.sum3] at h
  funext i j
  apply vpair_self_zero (T i j)
  cases i <;> cases j <;>
    linarith [hn .x .x, hn .x .y, hn .x .z, hn .y .x, hn .y .y, hn .y .z,
      hn .z .x, hn .z .y, hn .z .z]

private theorem tpair_zero_right (T : CoreTensor) : tensorPair T 0 = 0 := by
  have hh (i j : Axis) : vpair (T i j) 0 = 0 := by
    change pairing (T i j).val 0 = 0
    simp [pairing, inner_zero_right]
  simp only [tensorPair, Pi.zero_apply, hh, Graviton51.sum3, add_zero]

private theorem tpair_zero_left (T : CoreTensor) : tensorPair 0 T = 0 := by
  rw [tpair_comm, tpair_zero_right]

private theorem zero_tensor_tt : TT (pack (0 : CoreTensor)).val := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rfl
  · intro j
    change partialD .x 0 + partialD .y 0 + partialD .z 0 = 0
    simp
  · change (0 : SMap) + 0 + 0 = 0
    simp

private theorem tt_subtract (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor)
    (hT : TT (pack T).val) (hU : TT (pack U).val) : TT (pack (T - U)).val :=
  (pack_TT R hR _).mp (tt_sub R hR T U ((pack_TT R hR T).mpr hT) ((pack_TT R hR U).mpr hU))

/-- The reduced symplectic pairing is nondegenerate on the TT phase space.
The two test variations are the metric and momentum differences, inserted in
the opposite slots of the symplectic pairing. -/
theorem reducedSymplectic_velocity_unique (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (hκ : κ ≠ 0)
    (u v : PhasePoint)
    (hu₁ : TT (pack u.1).val) (hu₂ : TT (pack u.2).val)
    (hv₁ : TT (pack v.1).val) (hv₂ : TT (pack v.2).val)
    (h : ∀ δ : PhasePoint, TT (pack δ.1).val → TT (pack δ.2).val →
      reducedSymplectic κ u δ = reducedSymplectic κ v δ) : u = v := by
  apply Prod.ext
  · have he := h (0, u.1 - v.1) zero_tensor_tt (tt_subtract R hR _ _ hu₁ hv₁)
    simp only [reducedSymplectic, tpair_zero_right, sub_zero] at he
    have hE : tensorPair u.1 (u.1 - v.1) = tensorPair v.1 (u.1 - v.1) :=
      mul_left_cancel₀ hκ he
    apply sub_eq_zero.mp
    apply tensorPair_self_zero
    rw [tpair_sub_left, hE, sub_self]
  · have he := h (u.2 - v.2, 0) (tt_subtract R hR _ _ hu₂ hv₂) zero_tensor_tt
    simp only [reducedSymplectic, tpair_zero_right, zero_sub] at he
    have hE : tensorPair u.2 (u.2 - v.2) = tensorPair v.2 (u.2 - v.2) :=
      neg_injective (mul_left_cancel₀ hκ he)
    apply sub_eq_zero.mp
    apply tensorPair_self_zero
    rw [tpair_sub_left, hE, sub_self]

/-- The Hamiltonian tangent determined by the quadratic form is unique among
TT velocities. -/
theorem integratedEnergy_hamilton_velocity_unique (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (hκ : κ ≠ 0) (x v : PhasePoint)
    (hh : TT (pack x.1).val) (hp : TT (pack x.2).val)
    (hv₁ : TT (pack v.1).val) (hv₂ : TT (pack v.2).val)
    (h : ∀ δ : PhasePoint, TT (pack δ.1).val → TT (pack δ.2).val →
      HasDerivAt (fun t : ℝ => quadraticEnergy R hR κ
        (tensorShift x.1 δ.1 t) (tensorShift x.2 δ.2 t))
        (reducedSymplectic κ v δ) 0) :
    v = correctedVelocity R hR x := by
  rcases corrected_velocity_tt R hR x.1 x.2 hh hp with ⟨hu₁, hu₂⟩
  apply reducedSymplectic_velocity_unique R hR κ hκ _ _ hv₁ hv₂ hu₁ hu₂
  intro δ hδ₁ hδ₂
  exact (h δ hδ₁ hδ₂).unique (integratedEnergy_hamilton_equation R hR κ x δ hδ₁ hδ₂)

#print axioms integratedEnergy_hamilton_velocity_unique


def phaseScale (t : ℝ) (x : PhasePoint) : PhasePoint :=
  ((t : ℂ) • x.1, (t : ℂ) • x.2)

private theorem tensorQuadratic_scale (A : V →ₗ[ℂ] V) (t : ℝ) (T : CoreTensor) :
    tensorQuadratic A ((t : ℂ) • T) = t^2 * tensorQuadratic A T := by
  have he : (fun i j => A (((t : ℂ) • T) i j)) = (t : ℂ) • (fun i j => A (T i j)) := by
    funext i j
    exact map_smul A (t : ℂ) (T i j)
  unfold tensorQuadratic
  rw [he, tpair_smul_left, tpair_smul_right]
  ring

theorem quadraticEnergy_scale (R : ℝ) (hR : R ≠ 0) (κ t : ℝ) (x : PhasePoint) :
    quadraticEnergy R hR κ (phaseScale t x).1 (phaseScale t x).2 =
      t^2 * quadraticEnergy R hR κ x.1 x.2 := by
  simp only [phaseScale, quadraticEnergy, tensorQuadratic_scale]
  ring

private theorem ray_derivative (F : PhasePoint → ℝ) (x : PhasePoint)
    (hscale : ∀ t : ℝ, F (phaseScale t x) = t^2 * F x) :
    HasDerivAt (fun t : ℝ => F (tensorShift x.1 x.1 t, tensorShift x.2 x.2 t))
      (2 * F x) 0 := by
  have he : (fun t : ℝ => F (tensorShift x.1 x.1 t, tensorShift x.2 x.2 t)) =
      (fun t : ℝ => (1 + t)^2 * F x) := by
    funext t
    rw [← hscale]
    congr 1
    have ht (T : CoreTensor) : tensorShift T T t = ((1 + t : ℝ) : ℂ) • T := by
      funext i j
      simp only [tensorShift, shift, Pi.smul_apply, Complex.ofReal_add, Complex.ofReal_one,
        add_smul, one_smul]
    exact Prod.ext (ht x.1) (ht x.2)
  rw [he]
  simpa [id_def] using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (F x)

/-- A normalized quadratic form is determined by its Hamiltonian velocity.
Homogeneity rules out an additive constant, and the radial first variation
is enough to recover its value at each phase point. -/
theorem quadraticEnergy_unique_of_velocity (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (F : PhasePoint → ℝ) (x : PhasePoint) (hh : TT (pack x.1).val) (hp : TT (pack x.2).val)
    (hscale : ∀ t : ℝ, F (phaseScale t x) = t^2 * F x)
    (hHam : HasDerivAt (fun t : ℝ => F (tensorShift x.1 x.1 t, tensorShift x.2 x.2 t))
      (reducedSymplectic κ (correctedVelocity R hR x) x) 0) :
    F x = quadraticEnergy R hR κ x.1 x.2 := by
  have hf := (ray_derivative F x hscale).unique hHam
  let Q : PhasePoint → ℝ := fun y => quadraticEnergy R hR κ y.1 y.2
  have hq := (ray_derivative Q x (fun t => quadraticEnergy_scale R hR κ t x)).unique
    (integratedEnergy_hamilton_equation R hR κ x x hh hp)
  change 2 * quadraticEnergy R hR κ x.1 x.2 = _ at hq
  linarith

/-- If a quadratic form induces the same curvature velocities via any TT
Hamiltonian velocity at x, it agrees at x with the form of Proposition 5.2. -/
theorem quadraticEnergy_unique_of_weyl_flow (R : ℝ) (hR : R ≠ 0) (κ : ℝ)
    (F : PhasePoint → ℝ) (x v : PhasePoint)
    (hh : TT (pack x.1).val) (hp : TT (pack x.2).val)
    (hv₂ : TT (pack v.2).val)
    (hscale : ∀ t : ℝ, F (phaseScale t x) = t^2 * F x)
    (hE : electric v.1 = curvatureRhs R hR (magnetic R hR x.2))
    (hB : magnetic R hR v.2 = -curvatureRhs R hR (electric x.1))
    (hHam : HasDerivAt (fun t : ℝ => F (tensorShift x.1 x.1 t, tensorShift x.2 x.2 t))
      (reducedSymplectic κ v x) 0) :
    F x = quadraticEnergy R hR κ x.1 x.2 := by
  rcases corrected_velocity_tt R hR x.1 x.2 hh hp with ⟨_, hu₂⟩
  have hve : v.1 = (correctedVelocity R hR x).1 :=
    electric_injective (hE.trans (electric_corrected R hR x.2 hp).symm)
  have hvb : v.2 = (correctedVelocity R hR x).2 :=
    magnetic_injective_on_tt R hR _ _ hv₂ hu₂ (hB.trans (magnetic_velocity R hR x.1 hh).symm)
  have hv : v = correctedVelocity R hR x := Prod.ext hve hvb
  rw [hv] at hHam
  exact quadraticEnergy_unique_of_velocity R hR κ F x hh hp hscale hHam

#print axioms quadraticEnergy_unique_of_weyl_flow

end Graviton.SchwartzFourier
