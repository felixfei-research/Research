import ASEP1DReadyInitialStratumEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def largeGapStratum (N:ℕ):Set (ℤ→Bool):={η|gapSequence η 0=N}
def rightFrontStratum (Q N R:ℕ):Set (ℤ→Bool):={η|solidNeighborhood Q η∧vacancyFrontNat R η=N}
def leftFrontStratum (Q N R:ℕ):Set (ℤ→Bool):={η|solidNeighborhood Q η∧vacancyFrontNat R (reflectConfig η)=N}
theorem largeGapStratum_measurable (N:ℕ):MeasurableSet (largeGapStratum N):=((measurable_pi_apply (0:ℤ)).comp gapSequence_measurable) (measurableSet_singleton N)
theorem rightFrontStratum_measurable (Q N R:ℕ):MeasurableSet (rightFrontStratum Q N R):=by
  have e:rightFrontStratum Q N R={η|solidNeighborhood Q η}∩ (vacancyFrontClipped R)⁻¹'{(N:ℝ)}:=by
    ext η;simp only [rightFrontStratum,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,vacancyFrontClipped_nat,Nat.cast_inj]
  rw [e]
  exact (solidNeighborhood_measurable Q).inter ((vacancyFrontClipped_measurable R) (measurableSet_singleton _))
theorem leftFrontStratum_measurable (Q N R:ℕ):MeasurableSet (leftFrontStratum Q N R):=by
  have e:leftFrontStratum Q N R={η|solidNeighborhood Q η}∩ (leftVacancyFrontClipped R)⁻¹'{(N:ℝ)}:=by
    ext η;simp only [leftFrontStratum,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,leftVacancyFrontClipped,vacancyFrontClipped_nat,Nat.cast_inj]
  rw [e]
  exact (solidNeighborhood_measurable Q).inter ((leftVacancyFrontClipped_measurable R) (measurableSet_singleton _))
theorem readyCoefficient_lower (N K:ℕ) (hK:0<K) (hNK:2*N≤K) (x y:ℝ) (hy:0<y) (hxy:4*x≤y):
    (1/8:ℝ)≤1/2*(1-(N:ℝ)/K-x/y):=by
  have hK0:0<(K:ℝ):=by exact_mod_cast hK
  have hN:(N:ℝ)/K≤1/2:=by
    rw [div_le_iff₀ hK0]
    have H:(2:ℝ)*N≤K:=by exact_mod_cast hNK
    linarith
  have hX:x/y≤1/4:=by rw [div_le_iff₀ hy];linarith
  linarith
#print axioms largeGapStratum_measurable
#print axioms rightFrontStratum_measurable
#print axioms leftFrontStratum_measurable
#print axioms readyCoefficient_lower
end
end ASEP1D
