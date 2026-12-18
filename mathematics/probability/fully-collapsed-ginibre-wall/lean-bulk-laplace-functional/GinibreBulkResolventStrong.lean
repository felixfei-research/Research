import GinibreBulkResolvents

open Filter Set Metric
open scoped Topology SchwartzMap

namespace GinibreWall

theorem bulk_strong_of_dense_contractions
    (T : ℕ → BulkL2 →L[ℂ] BulkL2) (U : BulkL2 →L[ℂ] BulkL2)
    (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (S : Set BulkL2) (hS : Dense S)
    (h : ∀ x ∈ S, Tendsto (fun n => T n x) atTop (𝓝 (U x)))
    (x : BulkL2) : Tendsto (fun n => T n x) atTop (𝓝 (U x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hS x) (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (h y hy) (ε/4) (by positivity)
  refine ⟨M,fun n hn => ?_⟩
  have hh : T n x - U x = T n (x-y) + (T n y - U y) + U (y-x) := by
    rw [map_sub,map_sub]
    abel
  rw [dist_eq_norm, hh]
  have hxy' : ‖x-y‖ < ε/4 := by simpa [dist_eq_norm,dist_comm] using hxy
  have hyx' : ‖y-x‖ < ε/4 := by simpa only [norm_sub_rev] using hxy'
  have hM' : ‖T n y - U y‖ < ε/4 := by simpa [dist_eq_norm] using hM n hn
  have hbound := (norm_add_le (T n (x-y) + (T n y-U y)) (U (y-x))).trans
    (add_le_add_right (norm_add_le _ _) _)
  nlinarith [hT n (x-y), hU (y-x)]

theorem bulk_actual_strong_resolvent_limit (y₀ : ℝ) (v : BulkL2) :
    Tendsto (fun n : ℕ => bulkResolventFinite ((n:ℝ)+1) (by positivity) y₀ v)
      atTop (𝓝 (bulkResolventLimit y₀ v)) := by
  let T := fun n : ℕ => bulkResolventFinite ((n:ℝ)+1) (by positivity) y₀
  let U := bulkResolventLimit y₀
  let E := fun f : 𝓢(ℝ, ℂ) => bulkSchwartzLp (bulkOscillatorSchwartz 0 y₀ f + f)
  apply bulk_strong_of_dense_contractions T U
    (fun n => bulkResolventFinite_contracts _ _ _) (bulkResolventLimit_contracts y₀)
    (range E) (bulkLimitGraph_range_dense y₀) _ v
  rintro x ⟨f,rfl⟩
  let Eₙ := fun n : ℕ => bulkSchwartzLp (bulkOscillatorSchwartz ((n:ℝ)+1) y₀ f + f)
  have he : Tendsto Eₙ atTop (𝓝 (E f)) := bulkOscillator_core_convergence y₀ f
  have hout : U (E f) = bulkSchwartzLp f := bulkResolventLimit_core y₀ f
  rw [hout]
  rw [Metric.tendsto_atTop] at he ⊢
  intro ε hε
  obtain ⟨M,hM⟩ := he ε hε
  refine ⟨M,fun n hn => ?_⟩
  have hh : T n (Eₙ n) = bulkSchwartzLp f := bulkResolventFinite_core _ _ _ _
  rw [← hh, dist_eq_norm, ← map_sub]
  exact (bulkResolventFinite_contracts _ _ _ _).trans_lt (by
    simpa [dist_eq_norm, norm_sub_rev] using hM n hn)

#print axioms bulk_actual_strong_resolvent_limit

end GinibreWall
