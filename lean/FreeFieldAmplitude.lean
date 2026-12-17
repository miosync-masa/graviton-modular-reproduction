import FreeNullTest

/-! Real free-field pairing on the annular one-particle Fourier core. -/
noncomputable section

open scoped SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate BigOperators Topology
open Complex MeasureTheory Filter Set Graviton.Axis

namespace Graviton.SchwartzFourier

def tensorInner (P Q : Tensor ℂ) : ℂ := sum3 (fun i => sum3 (fun j => conj (P i j) * Q i j))

private theorem tensorInner_add (P Q U : Tensor ℂ) :
    tensorInner (P + Q) U = tensorInner P U + tensorInner Q U := by
  simp only [tensorInner, sum3, Pi.add_apply, map_add]
  ring

private theorem tensorInner_smul (c : ℂ) (P U : Tensor ℂ) :
    tensorInner (c • P) U = conj c * tensorInner P U := by
  simp only [tensorInner, sum3, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private theorem tensorInner_smul_right (c : ℂ) (P U : Tensor ℂ) :
    tensorInner P (c • U) = c * tensorInner P U := by
  simp only [tensorInner, sum3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem tensorInner_neg (P U : Tensor ℂ) :
    tensorInner (-P) U = -tensorInner P U := by
  simp only [tensorInner, sum3, Pi.neg_apply, map_neg]
  ring

set_option maxHeartbeats 1600000 in
/-- The TT symbol is self-adjoint for the complex Frobenius
pairing at a real frequency direction. -/
theorem tensorInner_project (n : Vec ℂ) (hn : ∀ a, conj (n a) = n a)
    (P U : Tensor ℂ) : tensorInner (angularE n P) U = tensorInner P (angularE n U) := by
  change tensorInner (project n P) U = tensorInner P (project n U)
  simp only [tensorInner, project, col, row, scalar, dot, sum3, tr, delta,
    if_pos, if_neg, reduceCtorEq, not_false_eq_true, map_add, map_sub, map_mul,
    map_div₀, map_ofNat, map_one, map_zero, hn]
  ring

/-- Angular cross product is skew-adjoint on the first index
with the same frequency convention. -/
theorem tensorInner_rotation (n : Vec ℂ) (hn : ∀ a, conj (n a) = n a)
    (P U : Tensor ℂ) : tensorInner (angularRotation n P) U =
      -tensorInner P (angularRotation n U) := by
  simp only [tensorInner, angularRotation_apply, sum3, eps, map_add, map_mul,
    map_neg, map_one, map_zero, hn]
  ring

private theorem real_direction (ξ : Space) (a : Axis) :
    conj (unitDirection ξ a) = unitDirection ξ a := by
  simp [unitDirection]

private theorem rotation_project_fixes {n : Vec ℂ} {U : Tensor ℂ} (h : FiberTT n U) :
    angularE n (angularRotation n U) = angularRotation n U := by
  change angularE n ((-I) • unitCurl n U) = (-I) • unitCurl n U
  rw [map_smul]
  exact congrArg (fun y : Tensor ℂ => (-I) • y) h.unitCurl.project_eq

/-- Electric amplitude p^(3/2) U, with U the Fourier mode of the
annular one-particle coordinate. -/
def freeElectricAmplitude (u : CoreTensor) (ξ : Space) : Tensor ℂ :=
  powerSymbol (3/2) ξ • (fun i j => ft (u i j).val ξ)

/-- Magnetic amplitude is plus the angular rotation in the field,
the adjoint of the minus sign in the smearing operator. -/
def freeMagneticAmplitude (u : CoreTensor) (ξ : Space) : Tensor ℂ :=
  powerSymbol (3/2) ξ • angularRotation (unitDirection ξ) (fun i j => ft (u i j).val ξ)

private theorem conjugate_power (r : ℝ) (ξ : Space) : conj (powerSymbol r ξ) = powerSymbol r ξ := by
  simp [powerSymbol]

theorem inner_cone_amplitudes (P Q : SpacetimeTensor) (u : CoreTensor) (ξ : Space)
    (h : FiberTT (unitDirection ξ) (fun i j => ft (u i j).val ξ)) :
    tensorInner (timeSmearedCurvature P Q ξ) (fun i j => ft (u i j).val ξ) =
      tensorInner (coneTestTensor P ξ) (freeElectricAmplitude u ξ) +
        tensorInner (coneTestTensor Q ξ) (freeMagneticAmplitude u ξ) := by
  rw [timeSmearing_eq_curvatureConeProfile]
  let n := unitDirection ξ
  let U : Tensor ℂ := fun i j => ft (u i j).val ξ
  let p := coneTestTensor P ξ
  let q := coneTestTensor Q ξ
  change tensorInner (powerSymbol (3/2) ξ • (angularE n p + angularB n q)) U =
    tensorInner p (powerSymbol (3/2) ξ • U) +
      tensorInner q (powerSymbol (3/2) ξ • angularRotation n U)
  have hE : angularE n U = U := h.project_eq
  have hB (q : Tensor ℂ) : tensorInner (angularB n q) U =
      tensorInner q (angularRotation n U) := by
    rw [angularB_eq_neg_rotation, tensorInner_neg, tensorInner_rotation n (real_direction ξ),
      neg_neg, tensorInner_project n (real_direction ξ), rotation_project_fixes h]
  rw [tensorInner_smul, conjugate_power, tensorInner_add,
    tensorInner_project n (real_direction ξ), hE, hB,
    tensorInner_smul_right, tensorInner_smul_right]
  ring

#print axioms tensorInner_project
#print axioms inner_cone_amplitudes


/-- The canonical annular Fourier mode occupies the TT fiber. -/
theorem coreFiberTT (u : CoreTensor) (hu : TT (pack u).val) (ξ : Space) :
    FiberTT (unitDirection ξ) (fun i j => ft (u i j).val ξ) := by
  by_cases hξ : ξ = 0
  · subst ξ
    have hzero (i j : Axis) : ft (u i j).val 0 = 0 := by
      obtain ⟨K,_,h0,hK⟩ := (u i j).property
      exact hK 0 h0
    have hh : (fun i j => ft (u i j).val 0) = (0 : Tensor ℂ) :=
      funext fun i => funext (hzero i)
    rw [hh]
    exact ⟨fun _ _ => rfl, fun i => by simp [row,dot,sum3], by simp [tr,sum3]⟩
  · have h₁ := ft_TT (pack u).val ξ (unitDirection ξ) (frequencyScale ξ)
      (frequencyScale_ne_zero ξ hξ) (fun i => normalized_symbol ξ hξ i) hu
    exact ⟨h₁.1,h₁.2.1,h₁.2.2.2⟩

private theorem freeAmplitude_regular (m : Bool) (u : CoreTensor) (i j : Axis) :
    let F := if m then fun ξ => freeMagneticAmplitude u ξ i j
      else fun ξ => freeElectricAmplitude u ξ i j
    Continuous F ∧ HasCompactSupport F := by
  obtain ⟨K,hK,hK0,hKf⟩ := (pack u).property
  let F := if m then fun ξ => freeMagneticAmplitude u ξ i j
      else fun ξ => freeElectricAmplitude u ξ i j
  have hzero (ξ : Space) (hξ : ξ ∉ K) : F ξ = 0 := by
    have h0 (a b : Axis) : ft (u a b).val ξ = 0 := hKf a b ξ hξ
    cases m <;> simp [F, freeElectricAmplitude, freeMagneticAmplitude,
      angularRotation_apply, sum3, h0]
  have hcont : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      have hnear : ∀ᶠ q in 𝓝 (0 : Space), q ∉ K := hK.isClosed.isOpen_compl.mem_nhds hK0
      have h₀ : F =ᶠ[𝓝 0] fun _ => 0 := hnear.mono (fun q hq => hzero q hq)
      exact continuousAt_const.congr h₀.symm
    · have hp := (powerSymbol_smooth (3/2) ξ hξ).continuousAt
      have hu (a b : Axis) := (ft (u a b).val).continuous.continuousAt (x := ξ)
      have hn (a : Axis) := (unitDirection_smoothAt ξ hξ a).continuousAt
      cases m
      · exact hp.mul (hu i j)
      · have hterm (a b : Axis) : ContinuousAt (fun w => eps i a b * unitDirection w a *
            ft (u b j).val w) ξ := (continuousAt_const.mul (hn a)).mul (hu b j)
        have hrow (a : Axis) : ContinuousAt (fun w => sum3 (fun b =>
            eps i a b * unitDirection w a * ft (u b j).val w)) ξ :=
          ((hterm a x).add (hterm a y)).add (hterm a z)
        simpa only [F, if_true, freeMagneticAmplitude, Pi.smul_apply, smul_eq_mul,
          angularRotation_apply] using hp.mul (((hrow x).add (hrow y)).add (hrow z))
  have hcompact : HasCompactSupport F :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal
      (fun ξ hξ => by by_contra hn; exact hξ (hzero ξ hn)) hK.isClosed)
  exact ⟨hcont, hcompact⟩

theorem freeElectricAmplitude_regular (u : CoreTensor) (i j : Axis) :
    Continuous (fun ξ => freeElectricAmplitude u ξ i j) ∧
      HasCompactSupport (fun ξ => freeElectricAmplitude u ξ i j) :=
  freeAmplitude_regular false u i j

theorem freeMagneticAmplitude_regular (u : CoreTensor) (i j : Axis) :
    Continuous (fun ξ => freeMagneticAmplitude u ξ i j) ∧
      HasCompactSupport (fun ξ => freeMagneticAmplitude u ξ i j) :=
  freeAmplitude_regular true u i j

theorem freeElectricAmplitude_integrable (u : CoreTensor) (i j : Axis) :
    Integrable (fun ξ => freeElectricAmplitude u ξ i j) :=
  (freeElectricAmplitude_regular u i j).1.integrable_of_hasCompactSupport
    (freeElectricAmplitude_regular u i j).2

theorem freeMagneticAmplitude_integrable (u : CoreTensor) (i j : Axis) :
    Integrable (fun ξ => freeMagneticAmplitude u ξ i j) :=
  (freeMagneticAmplitude_regular u i j).1.integrable_of_hasCompactSupport
    (freeMagneticAmplitude_regular u i j).2

#print axioms coreFiberTT
#print axioms freeMagneticAmplitude_integrable


/-- The inverse-cone amplitudes satisfy the two on-shell curl equations.
This is the symbol identity prior to differentiating the wave integrals. -/
theorem freeAmplitudes_curl_system (u : CoreTensor) (hu : TT (pack u).val) (ξ : Space) :
    (-conePhase ξ) • freeElectricAmplitude u ξ =
      conePhase ξ • angularRotation (unitDirection ξ) (freeMagneticAmplitude u ξ) ∧
    (-conePhase ξ) • freeMagneticAmplitude u ξ =
      (-conePhase ξ) • angularRotation (unitDirection ξ) (freeElectricAmplitude u ξ) := by
  have hb : angularRotation (unitDirection ξ) (freeElectricAmplitude u ξ) =
      freeMagneticAmplitude u ξ := map_smul _ _ _
  refine ⟨?_, congrArg (fun W : Tensor ℂ => (-conePhase ξ) • W) hb.symm⟩
  by_cases hξ : ξ = 0
  · subst ξ
    simp [conePhase, kNorm]
  · unfold freeElectricAmplitude freeMagneticAmplitude
    rw [map_smul, angularRotation_sq _ (unitDirection_unit ξ hξ) _ (coreFiberTT u hu ξ)]
    simp

#print axioms freeAmplitudes_curl_system

end Graviton.SchwartzFourier
