import EndoPhysicalTilePullback
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoOutsideRestrict (Ω : Set Plane) : PlaneMass→L[ℝ] Lp ℝ 2 ((volume : Measure Plane).restrict Ωᶜ) :=
  endoLpRestrict Measure.restrict_le_self

def endoSupportGraph (Ω : Set Plane) : Submodule ℝ GradGraph :=
  LinearMap.ker ((endoOutsideRestrict Ω).comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap ⊓
  (⨅ i : Fin 2, LinearMap.ker ((endoOutsideRestrict Ω).comp ((endoGradComponent i).comp (ContinuousLinearMap.snd ℝ _ _))).toLinearMap)

theorem endo_support_graph_closed (Ω : Set Plane) : IsClosed (endoSupportGraph Ω : Set GradGraph) := by
  unfold endoSupportGraph
  rw [Submodule.coe_inf,Submodule.iInf_coe]
  exact (ContinuousLinearMap.isClosed_ker ((endoOutsideRestrict Ω).comp (ContinuousLinearMap.fst ℝ PlaneMass PlaneGrad))).inter (isClosed_iInter fun i=>ContinuousLinearMap.isClosed_ker ((endoOutsideRestrict Ω).comp ((endoGradComponent i).comp (ContinuousLinearMap.snd ℝ PlaneMass PlaneGrad))))

theorem endo_restrict_zero_iff (Ω : Set Plane) (hΩ : MeasurableSet Ω) (f : PlaneMass) :
    endoOutsideRestrict Ω f=0 ↔ ∀ᵐ z ∂(volume : Measure Plane), z∉Ω→ f z=0 := by
  unfold endoOutsideRestrict
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have H := endo_Lp_restrict_coe (μ:=(volume : Measure Plane)) (ν:=volume.restrict Ωᶜ) Measure.restrict_le_self f
  constructor
  · intro h
    exact (ae_restrict_iff' hΩ.compl).mp (H.symm.trans h)
  · intro h
    exact H.trans ((ae_restrict_iff' hΩ.compl).mpr h)

theorem endo_smooth_outside_gradient (f : Plane→ℝ) {z : Plane} (hz : z∉tsupport f) :
    actualGradient f z=0 := by
  have H : f =ᶠ[𝓝 z] (0:Plane→ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with w hw
    exact (Function.notMem_support.mp (fun h=>hw (subset_tsupport _ h)))
  have hD := H.fderiv_eq (𝕜:=ℝ)
  have hD' : fderiv ℝ f z=0 := by simpa using hD
  unfold actualGradient
  rw [hD']
  ext i
  fin_cases i <;> simp

theorem endo_physical_core_support (Ω : Set Plane) (hΩ : MeasurableSet Ω) :
    physicalDirCore Ω⊆endoSupportGraph Ω := by
  intro u hu
  obtain ⟨f,hf,hK,hs,h0,h1⟩:=hu
  change _∧_ 
  constructor
  · apply (endo_restrict_zero_iff Ω hΩ u.1).mpr
    filter_upwards [h0] with z he
    intro hz
    rw [he]
    exact Function.notMem_support.mp (fun h=>hz (hs (subset_tsupport _ h)))
  · apply (Submodule.mem_iInf _).mpr
    intro i
    apply (endo_restrict_zero_iff Ω hΩ (endoGradComponent i u.2)).mpr
    filter_upwards [(EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL u.2,h1] with z h1 h2
    intro hz
    unfold endoGradComponent
    rw [h1,h2,endo_smooth_outside_gradient f (fun h=>hz (hs h)),map_zero]

#print axioms endo_support_graph_closed
#print axioms endo_physical_core_support
end EndoConnected
