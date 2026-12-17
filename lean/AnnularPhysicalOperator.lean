import PhysicalFourierSpace

/-! The actual annular TT restriction as a partial linear operator in
the physical Fourier Hilbert space. -/
noncomputable section
open Set Filter MeasureTheory Graviton.Axis
open scoped Topology
namespace Graviton.SchwartzFourier

theorem coreFourierL2_add (T W : CoreTensor) :
    coreFourierL2 (T+W) = coreFourierL2 T + coreFourierL2 W := by
  apply WithLp.ofLp_injective
  funext i
  apply WithLp.ofLp_injective
  funext j
  change intoL2 (ft ((T i j).val + (W i j).val)) =
    intoL2 (ft ((T i j).val)) + intoL2 (ft ((W i j).val))
  rw [map_add, map_add]

def coreFourierLinear : CoreTensor →ₗ[ℂ] FourierTensorL2 where
  toFun := coreFourierL2
  map_add' := coreFourierL2_add
  map_smul' := coreFourierL2_smul

theorem coreFourierLinear_injective : Function.Injective coreFourierLinear := by
  intro a b h
  funext i j
  apply ftV_injective
  apply SchwartzMap.injective_toLp 2 volume
  change intoL2 (ft (a i j).val) = intoL2 (ft (b i j).val)
  exact congrArg (fun u : FourierTensorL2 => u i j) h

def annularTT : Submodule ℂ CoreTensor where
  carrier := {u | TT (pack u).val}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, fun j => ?_, ?_⟩
    · change partialD x 0 + partialD y 0 + partialD z 0 = 0
      simp
    · change (0 : SMap) + 0 + 0 = 0
      simp
  add_mem' {a b} ha hb := by
    change TT (pack a).val at ha
    change TT (pack b).val at hb
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact congrArg₂ (· + ·) (ha.1 i j) (hb.1 i j)
    · intro j
      change partialD x ((a x j).val + (b x j).val) +
        partialD y ((a y j).val + (b y j).val) +
          partialD z ((a z j).val + (b z j).val) = 0
      simp only [map_add]
      have h : divergence (pack a).val j + divergence (pack b).val j = 0 := by
        rw [ha.2.1, hb.2.1, add_zero]
      change (partialD x (a x j).val + partialD y (a y j).val + partialD z (a z j).val) +
        (partialD x (b x j).val + partialD y (b y j).val + partialD z (b z j).val) = 0 at h
      rw [← h]
      abel
    · change ((a x x).val + (b x x).val) + ((a y y).val + (b y y).val) +
        ((a z z).val + (b z z).val) = 0
      have h : stressTrace (pack a).val + stressTrace (pack b).val = 0 := by
        rw [ha.2.2, hb.2.2, add_zero]
      change ((a x x).val + (a y y).val + (a z z).val) +
        ((b x x).val + (b y y).val + (b z z).val) = 0 at h
      rw [← h]
      abel
  smul_mem' c _ hu := TT_pack_smul c _ hu

def annularVector : annularTT →ₗ[ℂ] PhysicalFourierSpace where
  toFun u := physicalCoreVector u u.2
  map_add' u v := Subtype.ext (coreFourierL2_add u v)
  map_smul' c u := Subtype.ext (coreFourierL2_smul c u)

def annularImage (R : ℝ) (hR : R ≠ 0) : annularTT →ₗ[ℂ] PhysicalFourierSpace :=
  annularVector.comp ((kCoreLinear R hR).restrict (fun u hu => kCore_TT R hR u hu))

def annularGraph (R : ℝ) (hR : R ≠ 0) :
    Submodule ℂ (PhysicalFourierSpace × PhysicalFourierSpace) :=
  LinearMap.range (annularVector.prod (annularImage R hR))

theorem annularGraph_vertical_zero (R : ℝ) (hR : R ≠ 0)
    (p : PhysicalFourierSpace × PhysicalFourierSpace) (hp : p ∈ annularGraph R hR)
    (h0 : p.1 = 0) : p.2 = 0 := by
  obtain ⟨u,rfl⟩ := hp
  have h : annularVector u = 0 := h0
  have hi : Function.Injective annularVector := by
    intro a b hab
    apply Subtype.ext
    exact coreFourierLinear_injective (congrArg Subtype.val hab)
  have hu : u = 0 := hi (by simpa only [map_zero] using h)
  simp [hu]

def annularOperator (R : ℝ) (hR : R ≠ 0) : PhysicalFourierSpace →ₗ.[ℂ] PhysicalFourierSpace :=
  (annularGraph R hR).toLinearPMap

theorem annularOperator_graph (R : ℝ) (hR : R ≠ 0) :
    (annularOperator R hR).graph = annularGraph R hR :=
  Submodule.toLinearPMap_graph_eq _ (annularGraph_vertical_zero R hR)

theorem annularOperator_mem_graph (R : ℝ) (hR : R ≠ 0) (u : CoreTensor) (hu : TT (pack u).val) :
    (physicalCoreVector u hu, physicalCoreVector (kCore R hR u) (kCore_TT R hR u hu)) ∈
      (annularOperator R hR).graph := by
  rw [annularOperator_graph]
  exact ⟨⟨u,hu⟩,rfl⟩

theorem annularOperator_graph_rep (R : ℝ) (hR : R ≠ 0) (x : (annularOperator R hR).domain) :
    ∃ u : CoreTensor, ∃ hu : TT (pack u).val, (x : PhysicalFourierSpace) = physicalCoreVector u hu ∧
      annularOperator R hR x = physicalCoreVector (kCore R hR u) (kCore_TT R hR u hu) := by
  have h := (annularOperator R hR).mem_graph x
  rw [annularOperator_graph] at h
  obtain ⟨u,he⟩ := h
  exact ⟨u,u.2,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩

end Graviton.SchwartzFourier
