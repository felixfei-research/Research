import ASEP1DGridStopIntegralExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem gridStop_measurable {α:Type*} [MeasurableSpace α] (good:ℕ→α→Prop) (N:ℕ)
    (hGood:∀i≤N,MeasurableSet {a|good i a}):Measurable (gridStop good N) :=by
  apply measurable_to_countable'
  intro k
  by_cases hk:k≤N
  · have H:(gridStop good N)⁻¹'{k}=
      (if k=0 then Set.univ else {a|gridAlive good (k-1) a})∩
        (if k=N then Set.univ else {a|¬gridAlive good k a}):=by
      ext a
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff]
      have h:=gridStop_le good N a
      by_cases h0:k=0
      · rw [if_pos h0]
        by_cases hN:k=N
        · rw [if_pos hN];simp;omega
        · rw [if_neg hN];simp only [Set.mem_univ,true_and,Set.mem_setOf_eq]
          have Q:=gridStop_alive_iff good N k a (lt_of_le_of_ne hk hN)
          rw [←Q]
          omega
      · rw [if_neg h0]
        have Q:=gridStop_alive_iff good N (k-1) a (by omega)
        by_cases hN:k=N
        · rw [if_pos hN];simp only [Set.mem_univ,and_true,Set.mem_setOf_eq];rw [←Q];omega
        · rw [if_neg hN];simp only [Set.mem_setOf_eq]
          have Q':=gridStop_alive_iff good N k a (lt_of_le_of_ne hk hN)
          rw [←Q,←Q']
          omega
    rw [H]
    apply MeasurableSet.inter
    · split_ifs
      · exact MeasurableSet.univ
      · exact gridAlive_measurable good _ (fun i hi=>hGood i (hi.trans (Nat.sub_le _ _ ) |>.trans hk))
    · split_ifs
      · exact MeasurableSet.univ
      · exact (gridAlive_measurable good k (fun i hi=>hGood i (hi.trans hk))).compl
  · have H:(gridStop good N)⁻¹'{k}=∅:=by
      ext a
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false]
      exact iff_false_intro (fun h=>hk (h ▸ gridStop_le good N a))
    rw [H]
    exact MeasurableSet.empty
def meshStopTime {α:Type*} (f:α→NNReal→β) (P:β→Prop) (T:NNReal) (n:ℕ) (a:α):NNReal:=
  rankMeshTime 0 (rankMeshWidth 0 T n) (gridStop (fun i a=>P (f a (rankMeshTime 0 (rankMeshWidth 0 T n) i))) (n+1) a)
theorem meshStopTime_le {α β:Type*} (f:α→NNReal→β) (P:β→Prop) (T:NNReal) (n:ℕ) (a:α):
    meshStopTime f P T n a≤T:=by
  unfold meshStopTime
  calc
    _≤rankMeshTime 0 (rankMeshWidth 0 T n) (n+1):=by unfold rankMeshTime;gcongr;exact gridStop_le _ _ _
    _=T:=rankMeshTime_end 0 T (zero_le _) n
#print axioms gridStop_measurable
#print axioms meshStopTime_le
end
end ASEP1D
