import ASEP1DLabPiecewiseMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem orthogonalFiniteSum_square {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (n:ℕ) (X:ℕ→Ω→ℝ) (hX:∀i,MemLp (X i) 2 μ)
    (hcross:∀i j:ℕ,i<j→j<n→(∫a,X i a*X j a∂μ)=0):
    (∫a,(∑i∈Finset.range n,X i a)^2∂μ)=∑i∈Finset.range n,∫a,X i a^2∂μ:=by
  have hI:∀i j,Integrable (fun a=>X i a*X j a) μ:=fun i j=>(hX i).integrable_mul (hX j)
  have hsum:∀i,Integrable (fun a=>∑j∈Finset.range n,X i a*X j a) μ:=fun i=>integrable_finset_sum _ fun j _=>hI i j
  have hpair:∀i∈Finset.range n,∀j∈Finset.range n,(∫a,X i a*X j a∂μ)=if i=j then (∫a,X i a^2∂μ) else 0:=by
    intro i hi j hj
    by_cases he:i=j
    · subst j;simp [pow_two]
    · rw [if_neg he]
      rcases lt_or_gt_of_ne he with h|h
      · exact hcross i j h (Finset.mem_range.mp hj)
      · simp_rw [mul_comm (X i _) (X j _)]
        exact hcross j i h (Finset.mem_range.mp hi)
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>hsum i)]
  simp_rw [integral_finset_sum _ (fun j _=>hI _ j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_congr rfl (fun j hj=>hpair i hi j hj),Finset.sum_ite_eq]
  simp [hi,pow_two]
#print axioms orthogonalFiniteSum_square
end
end ASEP1D
