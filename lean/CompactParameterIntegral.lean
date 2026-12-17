import FiniteTestTaylor
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating a spacetime integral on fixed compact support uses
ordinary C¹ control on that compact, not global estimates on the field. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
namespace Graviton.SchwartzFourier

theorem compact_parameter_integral_deriv
    {J : ℝ × SpacetimeFrequency → ℂ} {D K : Set SpacetimeFrequency}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hJ : ContDiffOn ℝ 1 J (Set.univ ×ˢ D)) :
    HasDerivAt (fun s : ℝ => ∫ w in K, J (s,w))
      (∫ w in K, jointPartial parameterDir J (0,w)) 0 := by
  have ho : IsOpen (Set.univ ×ˢ D : Set (ℝ × SpacetimeFrequency)) := isOpen_univ.prod hD
  have hcont : ContinuousOn (jointPartial parameterDir J) (Set.univ ×ˢ D) :=
    (hJ.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hc (s : ℝ) : ContinuousOn (fun w => J (s,w)) K :=
    hJ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw =>
      ⟨Set.mem_univ _,hKD hw⟩)
  have hdc : ContinuousOn (fun w => jointPartial parameterDir J (0,w)) K :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw =>
      ⟨Set.mem_univ _,hKD hw⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ K)).exists_bound_of_continuousOn (hcont.mono (fun _ hw =>
        ⟨Set.mem_univ _,hKD hw.2⟩))
  haveI : IsFiniteMeasure ((volume : Measure SpacetimeFrequency).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hmem : ∀ᵐ w ∂((volume : Measure SpacetimeFrequency).restrict K), w ∈ K :=
    ae_restrict_mem hK.measurableSet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1)
    (F' := fun s w => jointPartial parameterDir J (s,w)) (bound := fun _ => M)
    one_pos (Eventually.of_forall (fun s => ((hc s).integrableOn_compact hK).aestronglyMeasurable))
    ((hc 0).integrableOn_compact hK) (hdc.integrableOn_compact hK).aestronglyMeasurable
    (hmem.mono fun w hw s hs => hM (s,w) ⟨by
      simp only [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
      exact ⟨hs.1.le, hs.2.le⟩,hw⟩)
    (integrable_const M) ?_).2
  filter_upwards [hmem] with w hw s _
  have hm : (s,w) ∈ (Set.univ ×ˢ D : Set (ℝ × SpacetimeFrequency)) := ⟨Set.mem_univ _,hKD hw⟩
  have hd := (hJ.contDiffAt (ho.mem_nhds hm)).differentiableAt le_rfl
  exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))

end Graviton.SchwartzFourier
