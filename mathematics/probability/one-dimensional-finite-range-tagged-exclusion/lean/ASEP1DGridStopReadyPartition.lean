import ASEP1DGridStopTime
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem gridStop_fiberFormula {α:Type*} (good:ℕ→α→Prop) (N k:ℕ) (hk:k≤N):
    (gridStop good N)⁻¹'{k}=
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
      rw [←Q,←Q'];omega
theorem gridStop_fiberMeasurable {α:Type*} [MeasurableSpace α] (good:ℕ→α→Prop) (N k:ℕ) (hk:k≤N)
    (hGood:∀i≤k,MeasurableSet {a|good i a}):MeasurableSet ((gridStop good N)⁻¹'{k}):=by
  rw [gridStop_fiberFormula good N k hk]
  apply MeasurableSet.inter
  · split_ifs
    · exact MeasurableSet.univ
    · exact gridAlive_measurable good _ (fun i hi=>hGood i (hi.trans (Nat.sub_le _ _)))
  · split_ifs
    · exact MeasurableSet.univ
    · exact (gridAlive_measurable good k hGood).compl
theorem finiteStop_readyTransfer {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (B:Set α) (hB:MeasurableSet B) (j:α→ℕ) (N M:ℕ) (hj:∀a,j a≤N)
    (hJM:Measurable j) (ready:ℕ→Set α) (hReady:∀i,MeasurableSet (ready i))
    (later:ℕ→α→ℝ) (hL:∀k,Integrable (later k) μ) (hL0:∀k a,0≤later k a)
    (c:ℕ→ℕ) (hc:∀i≤N,c i≤M)
    (hHold:∀i≤N,(1/2:ℝ)*μ.real (B∩(j⁻¹'{i})∩ready i)≤∫a in B∩(j⁻¹'{i})∩ready i,later (c i) a ∂μ):
    (1/2:ℝ)*(∫a in B,(ready (j a)).indicator (fun _=>1) a ∂μ)≤
      ∑k∈Finset.range (M+1),∫a in B,later k a ∂μ:=by
  let E:=fun i=>B∩(j⁻¹'{i})∩ready i
  have hE:∀i,MeasurableSet (E i):=fun i=>(hB.inter (hJM (measurableSet_singleton i))).inter (hReady i)
  have hpoint:∀a, (ready (j a)).indicator (fun _=>(1:ℝ)) a=∑i∈Finset.range (N+1),((j⁻¹'{i})∩ready i).indicator (fun _=>(1:ℝ)) a:=by
    intro a
    symm
    rw [Finset.sum_eq_single (j a)]
    · simp [Set.indicator_apply]
    · intro i hi hij;have hn:j a≠i:=Ne.symm hij;simp [Set.indicator_apply,hn]
    · intro H;exact (H (Finset.mem_range.mpr (by have Q:=hj a;omega))).elim
  have hI:∀i∈Finset.range (N+1),Integrable (((j⁻¹'{i})∩ready i).indicator (fun _=>(1:ℝ))) (μ.restrict B):=fun i hi=>(integrable_const _).indicator ((hJM (measurableSet_singleton i)).inter (hReady i))
  simp only [hpoint]
  rw [integral_finset_sum _ hI,mul_sum]
  have he:∀i,(∫a in B,((j⁻¹'{i})∩ready i).indicator (fun _=>(1:ℝ)) a ∂μ)=μ.real (E i):=by
    intro i
    rw [integral_indicator ((hJM (measurableSet_singleton i)).inter (hReady i)),Measure.restrict_restrict ((hJM (measurableSet_singleton i)).inter (hReady i)),integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    unfold E
    congr 2
    ext a
    simp only [Set.mem_inter_iff]
    tauto
  simp_rw [he]
  calc
    _≤∑i∈Finset.range (N+1),∫a in E i,later (c i) a ∂μ:=Finset.sum_le_sum (fun i hi=>hHold i (by have H:=Finset.mem_range.mp hi;omega))
    _=∑i∈Finset.range (N+1),∫a,(E i).indicator (later (c i)) a ∂μ:=by simp_rw [integral_indicator (hE _)]
    _=∫a,∑i∈Finset.range (N+1),(E i).indicator (later (c i)) a ∂μ:=by rw [integral_finset_sum _ (fun i hi=>(hL _).indicator (hE _))]
    _≤∫a,∑k∈Finset.range (M+1),B.indicator (later k) a ∂μ:=by
      apply integral_mono (integrable_finset_sum _ (fun i hi=>(hL _).indicator (hE _))) (integrable_finset_sum _ (fun i hi=>(hL _).indicator hB))
      intro a
      change (∑i∈Finset.range (N+1),(E i).indicator (later (c i)) a)≤∑k∈Finset.range (M+1),B.indicator (later k) a
      rw [Finset.sum_eq_single (j a)]
      · by_cases h:a∈E (j a)
        · rw [Set.indicator_of_mem h]
          have hBa:a∈B:=h.1.1
          calc
            _=B.indicator (later (c (j a))) a:=(Set.indicator_of_mem hBa _).symm
            _≤_:=Finset.single_le_sum (f:=fun k=>B.indicator (later k) a) (s:=Finset.range (M+1)) (fun k hk=>Set.indicator_nonneg (fun _ _=>hL0 _ _) _) (Finset.mem_range.mpr (by have H:=hc (j a) (hj a);omega))
        · rw [Set.indicator_of_notMem h]
          exact Finset.sum_nonneg (fun k hk=>Set.indicator_nonneg (fun _ _=>hL0 _ _) _)
      · intro i hi hne
        exact Set.indicator_of_notMem (fun ha=>hne (ha.1.2.symm)) _
      · intro H;exact (H (Finset.mem_range.mpr (by have Q:=hj a;omega))).elim
    _=∑k∈Finset.range (M+1),∫a in B,later k a ∂μ:=by rw [integral_finset_sum _ (fun i hi=>(hL _).indicator hB)];simp_rw [integral_indicator hB]
#print axioms gridStop_fiberFormula
#print axioms gridStop_fiberMeasurable
#print axioms finiteStop_readyTransfer
end
end ASEP1D
