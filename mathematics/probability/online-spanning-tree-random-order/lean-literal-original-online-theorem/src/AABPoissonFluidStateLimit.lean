import AABPoissonFluidUpper
import AABUniqueness
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 800000
attribute [local irreducible] strictMarkedHistory poissonVirtualNoise
attribute [local irreducible] feasible dynamics poissonThresholdPolicy actualPoissonVirtualReplay
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

/-- Uniform state error for the genuine marked Poisson process driven by a deterministic cutoff. -/
theorem actualPoissonThreshold_fluid_state_probability {K : ℕ} (hK : 1≤K)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (θ : ℝ→Rates K) (hθ : isControl M θ)
      (z : ℝ→State K) (_hz : Solution h θ z) {n : ℕ} (_hn : 2≤n) {ε : ℝ} (_hε : 0<ε),
      ENNReal.ofReal (ε^2) *
        poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
          {s | ∃ t∈Icc 0 h, C*(ε+h*poissonRateRemainder n K M) <
            ‖poissonStatePath K (poissonThresholdPolicy (n:=n) (fun j a => θ a j)) s t - z t‖}
        ≤ (K:ℝ≥0∞)*ENNReal.ofReal (2*h*M/n) := by
  obtain ⟨C,hC,H⟩ := robust_same_control_feasible_ode (K:=K) hh.le hM.le
  refine ⟨C,hC,?_⟩
  intro θ hθ z hz n hn ε hε
  let A := poissonThresholdPolicy (n:=n) (fun j t => θ t j)
  let m := poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
  let E (i : Fin K) : Set (PoissonRectangleSample (CheapPhysicalOffer n)) :=
    {s | ∃ t∈Icc 0 h, ε<‖poissonVirtualNoise h M A i s t‖}
  have hA := poissonThresholdPolicy_measurable (n:=n) (fun j t => θ t j)
    (fun j => (measurable_pi_apply j).comp hθ.1)
  have hsub : {s | ∃ t∈Icc 0 h, C*(ε+h*poissonRateRemainder n K M) <
      ‖poissonStatePath K A s t-z t‖} ⊆ ⋃ i : Fin K,E i := by
    intro s hs
    by_contra! hnE
    have hnoise (t) (ht : t∈Icc 0 h) (i : Fin K) : ‖poissonVirtualNoise h M A i s t‖≤ε :=
      le_of_not_gt (fun h => hnE (mem_iUnion.mpr ⟨i,t,ht,h⟩))
    let v := poissonStatePath K A s
    have hv : Measurable v := poissonStatePath_measurable K A hA s
    have hF (t : ℝ) (_ : t∈Icc 0 h) : feasible (v t) := by
      change feasible (virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 t)) K)
      exact virtualState_feasible K _ (by omega)
    have hδ : 0≤ε+h*poissonRateRemainder n K M :=
      add_nonneg hε.le (mul_nonneg hh.le (by unfold poissonRateRemainder; positivity))
    obtain ⟨w,hw,hw'⟩ := H θ hθ v hv hF _ hδ
      (fun t ht => poisson_threshold_path_residual hn hK hh hM hε.le θ hθ s hnoise t ht)
    have hzw := actual_control_solution_unique hh.le hθ hz hw
    obtain ⟨t,ht,hbad⟩ := hs
    exact (not_lt_of_ge (by rw [hzw ht]; exact hw' t ht)) hbad
  have hE (i : Fin K) : ENNReal.ofReal (ε^2)*m (E i) ≤ ENNReal.ofReal (2*h*M/n) :=
    actualPoissonVirtual_measurable_rule_uniform_error hn hK hh hM A hA i hε
  calc
    _ ≤ ENNReal.ofReal (ε^2) * m (⋃ i : Fin K,E i) := mul_le_mul_left' (measure_mono hsub) _
    _ ≤ ENNReal.ofReal (ε^2) * ∑' i : Fin K,m (E i) := mul_le_mul_left' (measure_iUnion_le E) _
    _ = ∑' i : Fin K, ENNReal.ofReal (ε^2)*m (E i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' _i : Fin K, ENNReal.ofReal (2*h*M/n) := ENNReal.tsum_le_tsum hE
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul]

#print axioms actualPoissonThreshold_fluid_state_probability
end AABFluid
