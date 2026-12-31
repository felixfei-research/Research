import RK10ActualLocalStageEnergy
import RKActualStageLocality
import RKUnifiedPhysicalTableau
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace
namespace RKFullPaper
open RKUniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ten_pointwise_nonautonomous (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t,u))
    (hdiss : ∀ s v, ⟪v,f s v⟫_ℝ ≤ 0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ → ‖step tenTableau t h u f‖ ≤ ‖u‖ := by
  obtain ⟨L,V,hV,hLip⟩ := hf.exists_lipschitzOnWith
  have hEach : ∀ i : Fin 10, ∀ᶠ h : ℝ in 𝓝 0, (t + RK10.c i*h, RK10.Y t h u f i) ∈ V := by
    intro i
    have hc : ContinuousAt (fun h : ℝ => (t+RK10.c i*h, stage tenTableau t h u f i)) 0 :=
      (by fun_prop : ContinuousAt (fun h : ℝ=>t+RK10.c i*h) 0).prodMk
        (generic_stage_continuous_zero tenTableau t u f hf.continuousAt i)
    have hc' : Tendsto (fun h : ℝ => (t+RK10.c i*h, stage tenTableau t h u f i)) (𝓝 0) (𝓝 (t,u)) := by
      simpa [ContinuousAt,generic_stage_zero] using hc
    simpa only [ten_stage_eq] using hc' hV
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hEach)
  let δ := min (r/2) ((1/2048 : ℝ)/(L+1))
  have hL : 0≤(L:ℝ) := L.coe_nonneg
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro h hh hhd
  have hv : h∈ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh]
    have hhr := hhd.trans (min_le_left (r/2) ((1/2048:ℝ)/(L+1)))
    linarith
  have hAll := hR hv
  have hcfl : h*(L:ℝ) ≤ 1/2048 := by
    have hH : h≤(1/2048:ℝ)/(L+1) := hhd.trans (min_le_right _ _)
    have hH' := (le_div_iff₀ (by positivity : 0<(L:ℝ)+1)).mp hH
    nlinarith
  rw [ten_step_eq]
  apply RK10.energy_stable_actual_stages t h L u f hh.le hL hcfl
  · intro i; exact hdiss _ _
  · intro g
    have h1 := hAll (RK10.corr g)
    have h2 := hAll (RK10.seed g)
    rw [RK10.same_time g] at h2
    have hh := hLip.dist_le_mul _ h1 _ h2
    simpa [dist_eq_norm,Prod.norm_def] using hh

end RKFullPaper
#print axioms RKFullPaper.ten_pointwise_nonautonomous
