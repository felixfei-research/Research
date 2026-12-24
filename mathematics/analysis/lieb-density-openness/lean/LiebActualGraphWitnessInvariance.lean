import LiebActualCanonicalSewnJoint

/-! Genuine weak Cartesian jets are determined by the a.e.
physical wave value, independent of which compact smooth
or compact-C1 approximating graph witness was chosen. -/
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_config_graph_value_determines_jet (F G : ActualPhysicalConfigApprox N d H)
    (h : F.value=ᵐ[volume] G.value) (i:I) : F.jet i=ᵐ[volume] G.jet i := by
  let P := F.add (G.mapCLM (-ContinuousLinearMap.id ℝ H))
  have hz := actual_configuration_Hilbert_jet_locality P i
  filter_upwards [h,hz] with x hx hy
  have hv : P.value x=0 := by
    change F.value x+(-ContinuousLinearMap.id ℝ H) (G.value x)=0
    simp [hx]
  have hj := hy hv
  change F.jet i x+(-ContinuousLinearMap.id ℝ H) (G.jet i x)=0 at hj
  simpa only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,←sub_eq_add_neg,sub_eq_zero] using hj

theorem actual_smooth_Dirichlet_graph_witness_jet_eq (Ω : Set X)
    (v v' : X→H) (w w' : I→X→H)
    (h : ActualConfigSmoothDirichletGraph Ω v w) (h' : ActualConfigSmoothDirichletGraph Ω v' w')
    (he : v=ᵐ[volume] v') (i:I) : w i=ᵐ[volume] w' i := by
  obtain ⟨F,hv,hw,_,_,_⟩ := h
  obtain ⟨G,hv',hw',_,_,_⟩ := h'
  rw [←hw,←hw']
  exact actual_config_graph_value_determines_jet F G (by rwa [hv,hv']) i

#print axioms actual_config_graph_value_determines_jet
#print axioms actual_smooth_Dirichlet_graph_witness_jet_eq
end LiebFiniteSpinSewing
