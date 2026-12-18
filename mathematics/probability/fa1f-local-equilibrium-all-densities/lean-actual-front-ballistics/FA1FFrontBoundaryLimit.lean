import FA1FFrontBulkBound
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

theorem actualBulkEntropy_monotone {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Monotone (fun m => actualBulkEntropy m q ρ) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := actualBulk_growth m hq hQ ρ hρ
  have hm := (sq_nonneg (actualEndpointImbalance m q ρ)).trans
    (actual_endpoint_imbalance_sq m hq hQ ρ hρ)
  linarith only [h,hm]

theorem actualEndpointImbalance_tendsto {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun m => actualEndpointImbalance m q ρ) atTop (𝓝 0) := by
  let B := fun m => actualBulkEntropy m q ρ
  have hB : BddAbove (Set.range B) :=
    ⟨2 + FA1F.theta (1-q) + max (-Real.log q) (-Real.log (1-q)),
      fun _ ⟨m,hm⟩ => by rw [← hm]; exact actualBulk_entropy_uniform m hq hQ ρ hρ⟩
  have ht := tendsto_atTop_ciSup (actualBulkEntropy_monotone hq hQ ρ hρ) hB
  change Tendsto B atTop (𝓝 (⨆ m, B m)) at ht
  have ht' : Tendsto (fun m => B (m+1)) atTop (𝓝 (⨆ m, B m)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun m => B (m+1)-B m) atTop (𝓝 0) := by
    simpa using ht'.sub ht
  have hs : Tendsto (fun m => Real.sqrt (B (m+1)-B m)) atTop (𝓝 0) := by
    simpa using hd.sqrt
  refine squeeze_zero (fun m => Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (fun m => ?_) hs
  apply Real.le_sqrt_of_sq_le
  exact (actual_endpoint_imbalance_sq m hq hQ ρ hρ).trans
    (le_sub_iff_add_le.mpr (by simpa [add_comm] using actualBulk_growth m hq hQ ρ hρ))

/-- The positive part of the true boundary term in (1) vanishes as the
physical prefix grows. This is uniform in the cutoff argument, for each
actual stationary front law. -/
theorem actual_boundary_positive_part_tendsto {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun m => max 0 (∫ x,localEntropy (m+1) m q ρ x ∂ρ)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun _=>ha.trans_le (le_max_left _ _)),
    fun a ha => ?_⟩
  have hExp : Tendsto (fun L : ℝ => L * Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hL : ∃ L : ℝ, 1≤L ∧ L*Real.exp (-L)<a/2 := by
    have H := (eventually_ge_atTop (1:ℝ)).and (hExp.eventually_lt_const (show 0<a/2 by linarith))
    exact H.exists
  obtain ⟨L,hL,hLa⟩ := hL
  have hI := actualEndpointImbalance_tendsto hq hQ ρ hρ
  have hL0 : 0<L := by linarith
  have hi : 0 < a/2/L := div_pos (by linarith) hL0
  filter_upwards [hI.eventually_lt_const hi] with m hm
  refine max_lt ha ?_
  have hM : L*actualEndpointImbalance m q ρ<a/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL0).mp hm
  exact (actual_far_endpoint_cutoff m hq hQ ρ hρ hL).trans_lt (by linarith)

#print axioms actual_boundary_positive_part_tendsto
end FA1FFront
