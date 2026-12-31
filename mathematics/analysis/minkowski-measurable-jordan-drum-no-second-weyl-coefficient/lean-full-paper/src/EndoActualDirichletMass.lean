import EndoGlobalSmoothCore
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators ContDiff
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoDirichletGraph (Ω : Set Plane) : Submodule ℝ GradGraph := completedGraph (physicalDirCore Ω)
def endoDomainMassSpace (Ω : Set Plane) : Submodule ℝ PlaneMass := LinearMap.ker (endoOutsideRestrict Ω).toLinearMap

instance (Ω : Set Plane) : CompleteSpace (endoDomainMassSpace Ω) :=
  (ContinuousLinearMap.isClosed_ker (endoOutsideRestrict Ω)).completeSpace_coe

theorem endo_dirichlet_graph_closed (Ω : Set Plane) : IsClosed (endoDirichletGraph Ω : Set GradGraph) :=
  Submodule.isClosed_topologicalClosure _
theorem endo_dirichlet_support (Ω : Set Plane) (hΩ : MeasurableSet Ω) :
    endoDirichletGraph Ω≤endoSupportGraph Ω :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (endo_physical_core_support Ω hΩ))
    (endo_support_graph_closed Ω)

def endoDirichletMassMap (Ω : Set Plane) (hΩ : MeasurableSet Ω) :
    endoGlobalHilbertGraph (endoDirichletGraph Ω)→L[ℝ] endoDomainMassSpace Ω :=
  (endoGlobalMass (endoDirichletGraph Ω)).codRestrict (endoDomainMassSpace Ω)
    (fun u=>(endo_dirichlet_support Ω hΩ u.property).1)

theorem endo_dirichlet_mass_dense (Ω : Set Plane) (hΩ : IsOpen Ω) :
    DenseRange (endoDirichletMassMap Ω hΩ.measurableSet) := by
  let L:=endoDirichletMassMap Ω hΩ.measurableSet
  let K := (LinearMap.range L).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hK : Kᗮ=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hInner : ∀ x∈K,⟪x,u⟫_ℝ=0 := (Submodule.mem_orthogonal K u).mp hu
    have hTest (φ : Plane→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ⊆Ω) :
        (∫ z,φ z*u.val z)=0 := by
      let v := endoGlobalSmoothJet φ hφ hφc
      have hv : v∈endoDirichletGraph Ω :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (endo_global_smooth_jet_core φ hφ hφc hφs))
      let w : endoGlobalHilbertGraph (endoDirichletGraph Ω) := ⟨WithLp.toLp 2 v,hv⟩
      have H := hInner (L w) (Submodule.le_topologicalClosure _ ⟨w,rfl⟩)
      change ⟪v.1,u.val⟫_ℝ=0 at H
      rw [MeasureTheory.L2.inner_def] at H
      have HH := (endo_global_smooth_jet_ae φ hφ hφc).1
      have HE : (∫ z,⟪v.1 z,u.val z⟫_ℝ)=∫ z,φ z*u.val z := by
        apply integral_congr_ae
        filter_upwards [HH] with z h
        rw [h]
        change u.val z*φ z=φ z*u.val z
        ring
      exact HE.symm.trans H
    have hloc : LocallyIntegrableOn (fun z=>u.val z) Ω volume :=
      ((Lp.memLp u.val).locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have H := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (fun φ hφ hφc hφs=>by simpa [smul_eq_mul] using hTest φ hφ hφc hφs)
    have hOutside := (endo_restrict_zero_iff Ω hΩ.measurableSet u.val).mp u.property
    apply Subtype.ext
    change u.val=0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [H,hOutside] with z h h'
    by_cases hz:z∈Ω
    · exact h hz
    · exact h' hz
  have HH : K=⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  rw [denseRange_iff_closure_range]
  change (K:Set (endoDomainMassSpace Ω))=univ
  rw [HH];rfl

#print axioms endo_dirichlet_support
#print axioms endo_dirichlet_mass_dense
end EndoConnected
