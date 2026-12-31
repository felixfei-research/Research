import GarrigueHilbertColumnMap

noncomputable section
open scoped InnerProductSpace Topology
open Filter Set
namespace GarrigueFull
variable {H V K:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem bounded_graph_limit_mem (J:V→L[ℂ] H) (u:ℕ→V) (v:H) (M:ℝ) (hM:0≤M)
    (hB:∀ n,‖u n‖≤M) (hJ:Tendsto (fun n=>J (u n)) atTop (𝓝 v)) :
    ∃ w:V,J w=v ∧ ‖w‖≤M := by
  apply adjoint_range_of_dual_bound J v M hM
  intro x
  have hI : Tendsto (fun n=>‖⟪J (u n),x⟫_ℂ‖) atTop (𝓝 ‖⟪v,x⟫_ℂ‖) :=
    (hJ.inner tendsto_const_nhds).norm
  apply le_of_tendsto hI
  exact Eventually.of_forall fun n=>by
    rw [←ContinuousLinearMap.adjoint_inner_right]
    exact (norm_inner_le_norm (𝕜:=ℂ) (u n) (J.adjoint x)).trans
      (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))

theorem bounded_graph_limit_weak (J:V→L[ℂ] H) (hI:Function.Injective J)
    (u:ℕ→V) (w:V) (M:ℝ) (hM:0≤M) (hB:∀ n,‖u n‖≤M) (hw:‖w‖≤M)
    (hJ:Tendsto (fun n=>J (u n)) atTop (𝓝 (J w))) (y:V) :
    Tendsto (fun n=>⟪u n,y⟫_ℂ) atTop (𝓝 ⟪w,y⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0<ε/(4*(M+1)) := by positivity
  obtain ⟨x,hx⟩ := (Metric.denseRange_iff.mp (adjoint_dense_of_injective J hI)) y _ hε'
  have hD : ‖y-J.adjoint x‖<ε/(4*(M+1)) := by simpa only [dist_eq_norm,dist_comm] using hx
  have hE : Tendsto (fun n=>⟪J (u n),x⟫_ℂ) atTop (𝓝 ⟪J w,x⟫_ℂ) :=
    hJ.inner tendsto_const_nhds
  have hϕ := (tendsto_iff_norm_sub_tendsto_zero.mp hE).eventually_lt_const (show 0<ε/2 from by positivity)
  filter_upwards [hϕ] with n hn
  have hA : ‖⟪u n,y-J.adjoint x⟫_ℂ‖≤M*‖y-J.adjoint x‖ :=
    (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have hC : ‖⟪w,y-J.adjoint x⟫_ℂ‖≤M*‖y-J.adjoint x‖ :=
    (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hAlg : ⟪u n,y⟫_ℂ-⟪w,y⟫_ℂ =
      ⟪u n,y-J.adjoint x⟫_ℂ+(⟪J (u n),x⟫_ℂ-⟪J w,x⟫_ℂ)-⟪w,y-J.adjoint x⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    ring
  rw [dist_eq_norm,hAlg]
  have hb : M*‖y-J.adjoint x‖≤ε/4 := by
    calc
      _ ≤ (M+1)*‖y-J.adjoint x‖ := by gcongr; linarith
      _ ≤ (M+1)*(ε/(4*(M+1))) := by gcongr
      _ = ε/4 := by field_simp
  calc
    _ ≤ ‖⟪u n,y-J.adjoint x⟫_ℂ+(⟪J (u n),x⟫_ℂ-⟪J w,x⟫_ℂ)‖+‖⟪w,y-J.adjoint x⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖⟪u n,y-J.adjoint x⟫_ℂ‖+‖⟪J (u n),x⟫_ℂ-⟪J w,x⟫_ℂ‖+‖⟪w,y-J.adjoint x⟫_ℂ‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ < ε := by linarith [hA.trans hb,hC.trans hb]

#print axioms bounded_graph_limit_mem
#print axioms bounded_graph_limit_weak
end GarrigueFull
