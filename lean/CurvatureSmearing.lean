import CurvatureCone

/-! Electric and magnetic curvature smearing on the Fourier cone. -/

noncomputable section

open scoped BigOperators SchwartzMap ContDiff Topology RealInnerProductSpace ENNReal
open Set Filter Metric MeasureTheory
open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 400000

abbrev SpacetimeTensor := Axis → Axis → SpacetimeSchwartz

private def dirProject (n : Vec ℂ) : Tensor ℂ →ₗ[ℂ] Tensor ℂ where
  toFun := project n
  map_add' S T := funext fun i => funext (project_add n S T i)
  map_smul' c T := by
    funext i j
    change project n (fun a b => c * T a b) i j = c * project n T i j
    simp only [project, row, col, tr, scalar, dot, sum3]
    ring

/-- Normalized Fourier curl, including the imaginary unit in the Fourier derivative. -/
def unitCurl (n : Vec ℂ) : Tensor ℂ →ₗ[ℂ] Tensor ℂ where
  toFun S i j := I * sum3 (fun a => sum3 (fun b => eps i a b * n a * S b j))
  map_add' S T := by
    funext i j
    change _ = _
    simp only [sum3, Pi.add_apply]
    ring
  map_smul' c S := by
    funext i j
    change _ = _
    simp only [sum3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def angularE (n : Vec ℂ) : Tensor ℂ →ₗ[ℂ] Tensor ℂ := dirProject n
private def angularB (n : Vec ℂ) : Tensor ℂ →ₗ[ℂ] Tensor ℂ :=
  I • ((unitCurl n).comp (dirProject n))

/-- Positive-energy Fourier profile from the paper's E/B smearing formula.
The inputs are Fourier transforms of the two spacetime component tests. -/
def curvatureConeProfile (E B : SpacetimeTensor) (ξ : Space) : Tensor ℂ :=
  let n := unitDirection ξ
  powerSymbol (3 / 2) ξ •
    (angularE n (fun a b => onCone (E a b) ξ) + angularB n (fun a b => onCone (B a b) ξ))

private theorem halfPower_curvaturePower (ξ : Space) :
    powerSymbol (-1 / 2) ξ * powerSymbol (3 / 2) ξ = (kNorm ξ : ℂ) := by
  change ((kNorm ξ ^ (-1/2 : ℝ) : ℝ) : ℂ) * ((kNorm ξ ^ (3/2 : ℝ) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  by_cases hz : ξ = 0
  · subst ξ
    simp [kNorm, Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0), Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [← Real.rpow_add (kNorm_pos hz), show (-1 / 2 : ℝ) + 3 / 2 = 1 by norm_num, Real.rpow_one]

private def tensorBasis (a b : Axis) : Tensor ℂ :=
  fun i j => if a = i then if b = j then 1 else 0 else 0

private theorem axis_univ : (Finset.univ : Finset Axis) = {x,y,z} := by
  ext i
  cases i <;> simp

private theorem tensor_basis_expand (S : Tensor ℂ) :
    (∑ a : Axis, ∑ b : Axis, S a b • tensorBasis a b) = S := by
  funext i j
  simp_rw [axis_univ]
  cases i <;> cases j <;>
    simp [Finset.sum_insert, Pi.smul_apply, smul_eq_mul, tensorBasis]


private theorem apply_tensor_basis (L : Tensor ℂ →ₗ[ℂ] Tensor ℂ) (S : Tensor ℂ) (i j : Axis) :
    L S i j = ∑ a : Axis, ∑ b : Axis, S a b * L (tensorBasis a b) i j := by
  conv_lhs => rw [← tensor_basis_expand S]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem project_smooth_components {S : Space → Tensor ℂ} {ξ : Space} (hξ : ξ ≠ 0)
    (hS : ∀ a b, ContDiffAt ℝ ∞ (fun u => S u a b) ξ) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun u => project (unitDirection u) (S u) i j) ξ := by
  have hn (a : Axis) := unitDirection_smoothAt ξ hξ a
  simp only [project, row, col, scalar, tr, dot, sum3]
  fun_prop

private def angular (magnetic : Bool) (n : Vec ℂ) :=
  if magnetic then angularB n else angularE n

private theorem angular_smoothAt (magnetic : Bool) {S : Space → Tensor ℂ}
    {ξ : Space} (hξ : ξ ≠ 0)
    (hS : ∀ a b, ContDiffAt ℝ ∞ (fun u => S u a b) ξ) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun u => angular magnetic (unitDirection u) (S u) i j) ξ := by
  have hp := project_smooth_components hξ hS
  cases magnetic
  · exact hp i j
  · have hn (a : Axis) := unitDirection_smoothAt ξ hξ a
    change ContDiffAt ℝ ∞ (fun u => I *
      (I * sum3 (fun a => sum3 (fun b => eps i a b * unitDirection u a *
        project (unitDirection u) (S u) b j)))) ξ
    have hl (a b : Axis) : ContDiffAt ℝ ∞ (fun u => eps i a b * unitDirection u a *
        project (unitDirection u) (S u) b j) ξ :=
      (contDiffAt_const.mul (hn a)).mul (hp b j)
    have hrow (a : Axis) : ContDiffAt ℝ ∞ (fun u => sum3 (fun b => eps i a b * unitDirection u a *
        project (unitDirection u) (S u) b j)) ξ :=
      ((hl a x).add (hl a y)).add (hl a z)
    exact contDiffAt_const.mul (contDiffAt_const.mul (((hrow x).add (hrow y)).add (hrow z)))

theorem curvatureConeProfile_smoothAt (E B : SpacetimeTensor) (i j : Axis) {ξ : Space}
    (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ (fun u => curvatureConeProfile E B u i j) ξ := by
  exact (powerSymbol_smooth _ ξ hξ).mul
    ((angular_smoothAt false (S := fun u a b => onCone (E a b) u) hξ (fun a b => onCone_smoothAt (E a b) hξ) i j).add
      (angular_smoothAt true (S := fun u a b => onCone (B a b) u) hξ (fun a b => onCone_smoothAt (B a b) hξ) i j))

private theorem direction_ray (ξ : Space) (t : ℝ) (ht : 0 < t) :
    unitDirection (t • ξ) = unitDirection ξ := by
  funext i
  simp only [unitDirection, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

private def curvatureCoeff (magnetic : Bool) (i j a b : Axis) (ξ : Space) : ℂ :=
  (kNorm ξ : ℂ) * (dirProject (unitDirection ξ)
    (angular magnetic (unitDirection ξ) (tensorBasis a b)) i j)

private theorem curvatureCoeff_ray (magnetic : Bool) (i j a b : Axis) :
    RayDegree 1 (curvatureCoeff magnetic i j a b) := by
  intro t ht ξ
  unfold curvatureCoeff
  have hk : kNorm (t • ξ) = t * kNorm ξ := by
    simp only [kNorm, norm_smul, Real.norm_of_nonneg ht.le]
    ring
  rw [direction_ray ξ t ht, hk, Complex.ofReal_mul, pow_one, Complex.real_smul]
  ring

private theorem curvatureCoeff_smooth (magnetic : Bool) (i j a b : Axis)
    (ξ : Space) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (curvatureCoeff magnetic i j a b) ξ := by
  have hk : ContDiffAt ℝ ∞ kNorm ξ :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hξ)
  have hkc : ContDiffAt ℝ ∞ (fun u => (kNorm u : ℂ)) ξ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hk
  let S : Space → Tensor ℂ := fun u => angular magnetic (unitDirection u) (tensorBasis a b)
  have hS (c d : Axis) : ContDiffAt ℝ ∞ (fun u => S u c d) ξ :=
    angular_smoothAt magnetic (S := fun _ => tensorBasis a b) hξ
      (fun _ _ => contDiffAt_const) c d
  have hs : ContDiffAt ℝ ∞ (fun u => project (unitDirection u) (S u) i j) ξ :=
    project_smooth_components (S := S) hξ hS i j
  change ContDiffAt ℝ ∞ (fun u => (kNorm u : ℂ) * project (unitDirection u) (S u) i j) ξ
  exact hkc.mul hs

private def curvatureTerm (magnetic : Bool) (G : SpacetimeTensor)
    (i j a b : Axis) : MasslessTerm where
  coeff := curvatureCoeff magnetic i j a b
  degree := curvatureCoeff_ray magnetic i j a b
  smooth := curvatureCoeff_smooth magnetic i j a b
  profile := G a b

private def axisList : List Axis := [x,y,z]
private def curvatureTerms (magnetic : Bool) (G : SpacetimeTensor) (i j : Axis) : List MasslessTerm :=
  axisList.flatMap (fun a => axisList.map (fun b => curvatureTerm magnetic G i j a b))

private theorem sumCurvatureTerms (magnetic : Bool) (G : SpacetimeTensor) (i j : Axis) (ξ : Space) :
    sumMasslessTerms (curvatureTerms magnetic G i j) ξ =
      (kNorm ξ : ℂ) * dirProject (unitDirection ξ)
        (angular magnetic (unitDirection ξ) (fun a b => onCone (G a b) ξ)) i j := by
  let L := (dirProject (unitDirection ξ)).comp (angular magnetic (unitDirection ξ))
  change _ = (kNorm ξ : ℂ) * L (fun a b => onCone (G a b) ξ) i j
  have hlist : sumMasslessTerms (curvatureTerms magnetic G i j) ξ =
      ∑ a : Axis, ∑ b : Axis, (kNorm ξ : ℂ) * L (tensorBasis a b) i j * onCone (G a b) ξ := by
    simp_rw [axis_univ]
    simp [sumMasslessTerms, curvatureTerms, axisList, curvatureTerm, curvatureCoeff, L, Finset.sum_insert, add_assoc]
  rw [hlist, apply_tensor_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

/-- Explicit degree-one coefficient expansion for the physical projected
inner half-power from electric and magnetic spacetime test tensors. -/
theorem weightedProfile_curvatureCone (E B : SpacetimeTensor) (i j : Axis) (ξ : Space) :
    weightedProfile (curvatureConeProfile E B) ξ i j =
      sumMasslessTerms (curvatureTerms false E i j ++ curvatureTerms true B i j) ξ := by
  simp only [sumMasslessTerms, List.map_append, List.sum_append]
  change _ = sumMasslessTerms (curvatureTerms false E i j) ξ +
    sumMasslessTerms (curvatureTerms true B i j) ξ
  rw [sumCurvatureTerms, sumCurvatureTerms]
  let n := unitDirection ξ
  let Ee := angularE n (fun a b => onCone (E a b) ξ)
  let Bb := angularB n (fun a b => onCone (B a b) ξ)
  change dirProject n (powerSymbol (-1 / 2) ξ • (powerSymbol (3 / 2) ξ • (Ee + Bb))) i j = _
  rw [smul_smul, halfPower_curvaturePower, map_smul, map_add]
  simp [angular, Ee, Bb, n, mul_add]

theorem curvatureCone_endpoint_jets (E B : SpacetimeTensor) (i j : Axis) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ ξ ≠ 0, ‖ξ‖ ≤ 1 → WeightedJet (fun u => weightedProfile (curvatureConeProfile E B) u i j)
        ξ (A * ‖ξ‖)) ∧
      (∀ ξ : Space, 1 ≤ ‖ξ‖ → WeightedJet (fun u => weightedProfile (curvatureConeProfile E B) u i j)
        ξ (A / ‖ξ‖^2)) := by
  simp only [weightedProfile_curvatureCone]
  exact sumMasslessTerms_endpoint_jets _

/-- The physical E/B cone profile now meets the graph approximation's
analytic endpoint conditions. Its ambient L² and TT membership are explicit
inputs, separate from the endpoint estimates proved here. -/
theorem curvatureCone_graph_approx (R : ℝ) (hR : R ≠ 0) (E B : SpacetimeTensor)
    (hInput : ∀ i j, MemLp (fun ξ => curvatureConeProfile E B ξ i j) 2 volume)
    (hSym : ∀ ξ i j, curvatureConeProfile E B ξ i j = curvatureConeProfile E B ξ j i)
    (hTT : ∀ ξ i j,
      project (unitDirection ξ) (curvatureConeProfile E B ξ) i j = curvatureConeProfile E B ξ i j) :
    ∃ (T : ℕ → CoreTensor)
        (hY : ∀ i j, MemLp (fun ξ => kFourierExpr R (curvatureConeProfile E B) ξ i j) 2 volume),
      (∀ n, TT (pack (T n)).val) ∧
      Tendsto (fun n => (coreFourierL2 (T n), coreFourierL2 (kCore R hR (T n)))) atTop
        (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
          (hInput i j).toLp (fun ξ => curvatureConeProfile E B ξ i j))),
          WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hY i j).toLp (fun ξ =>
            kFourierExpr R (curvatureConeProfile E B) ξ i j))))) :=
  massless_graph_approx R hR (curvatureConeProfile E B)
    (fun i j _ hξ => curvatureConeProfile_smoothAt E B i j hξ) hInput hSym hTT
    (fun i j => curvatureTerms false E i j ++ curvatureTerms true B i j)
    (weightedProfile_curvatureCone E B)

#print axioms curvatureCone_endpoint_jets
#print axioms curvatureCone_graph_approx

end Graviton.SchwartzFourier
