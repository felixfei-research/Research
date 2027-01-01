import RobinPlanarFullGap
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2200000
theorem fixed_robin_dirichlet_limit (K:CenteredRegion 2) (k:ℕ):
    Tendsto (fun n:ℕ=>robinEigenvalue K n k) atTop (𝓝 (robinDirichletEigenvalue K k)) := by
  obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.mp K.region.open_carrier K.center K.inside
  obtain ⟨R,hR⟩:=K.region.compactClosure.exists_bound_of_continuousOn ((continuous_id.sub (continuous_const (y:=K.center))).continuousOn (s:=closure K.region.carrier))
  have hRad (x:Point 2) (hx:x∈K.region.carrier):‖x-K.center‖≤max R 0:=(hR x (subset_closure hx)).trans (le_max_left _ _)
  have H:=moving_dirichlet_eigenvalue_converges K.region (fun _=>K.region) K.region (by norm_num) (fun _=>subset_rfl) subset_rfl
    (ae_of_all _ (fun _=>tendsto_const_nhds)) (fun C hc hC=>Eventually.of_forall (fun _=>hC))
    hr (le_max_right R 0) (fun _=>hb) hb (fun _=>hRad) hRad
    (by simp) (β:=fun n:ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop (fun n=>Nat.cast_nonneg n) k
  have hK:(⟨K.region,K.center,hb (mem_ball_self hr)⟩:CenteredRegion 2)=K:=centered_region_ext rfl rfl
  simpa only [hK] using H
theorem planar_uniform_gap_all_parameters : ∃ c:ℝ,0<c ∧
    (∀ K:CenteredRegion 2,∀ β≥0,c/(Metric.diam K.region.carrier)^2≤robinEigenvalue K β 1-robinEigenvalue K β 0) ∧
    (∀ K:CenteredRegion 2,c/(Metric.diam K.region.carrier)^2≤robinDirichletEigenvalue K 1-robinDirichletEigenvalue K 0) := by
  obtain ⟨c,hc,H⟩:=planar_uniform_gap_finite
  refine ⟨c,hc,H,?_⟩
  intro K
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ((fixed_robin_dirichlet_limit K 1).sub (fixed_robin_dirichlet_limit K 0))
    (Eventually.of_forall fun n=>H K n (Nat.cast_nonneg n))
#print axioms fixed_robin_dirichlet_limit
#print axioms planar_uniform_gap_all_parameters
end RobinFull
