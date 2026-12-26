import LondonActualPartitionQuantitativeCross
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E]
variable {S:Type*} [Fintype S] [LinearOrder S] {G:Type*} [Fintype G] [DecidableEq G]

def londonLocalPairWeight (g:S→G)(y:S→E)(k:G):ℝ:=
  ∑p:LondonOrderedPair (LondonGroupSites g k),(dist (y (londonPairFirst p).1) (y (londonPairSecond p).1)^6)⁻¹

def londonPartitionPairWeight (g:S→G)(y:S→E):ℝ:=
  ∑k:G,londonLocalPairWeight g y k

lemma london_partition_sum_site (g:S→G)(F:S→ℝ):
    (∑k:G,∑i:LondonGroupSites g k,F i.1)=∑i:S,F i:=by
  rw [←Fintype.sum_sigma (fun p:Σ k:G,LondonGroupSites g k=>F p.2.1)]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) _ _ (fun _=>rfl)

/-- Actual retained within-group inverse-sixth weight exactly
equals the ordered-label half sum used in physical grouping;
it is nonnegative and cannot exceed the actual all-pair weight. -/
theorem actual_london_partition_pair_weight (g:S→G)(y:S→E):
    londonPartitionPairWeight g y=
        (1/2:ℝ)*(∑i:S,∑j:S,if g i=g j then (dist (y i) (y j)^6)⁻¹ else 0) ∧
    0≤londonPartitionPairWeight g y ∧
    londonPartitionPairWeight g y≤londonWeight (fun i j=>dist (y i) (y j)):=by
  let f:=fun i j:S=>(dist (y i) (y j)^6)⁻¹
  have hdiag:∀i,f i i=0:=by intro i;simp [f]
  have hsym:∀i j,f i j=f j i:=by intro i j;unfold f;rw [dist_comm]
  have hW:(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j)=
      ∑k:G,∑i:LondonGroupSites g k,∑j∈(Finset.univ:Finset (LondonGroupSites g k)).erase i,f i.1 j.1:=by
    simp_rw [london_fiber_inner_sum]
    rw [←Fintype.sum_sigma (fun p:Σ k:G,LondonGroupSites g k=>∑j∈(Finset.univ:Finset (LondonGroupSites g p.1)).erase p.2,f p.2.1 j.1)]
    symm
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) _ _ (by intro ⟨k,i,h⟩;subst k;rfl)
  have hI:∀i:S,(∑j:S,if g i=g j then f i j else 0)=
      ∑j∈(Finset.univ.erase i).filter (fun j=>g i=g j),f i j:=by
    intro i
    rw [←Finset.sum_erase_add Finset.univ (fun j=>if g i=g j then f i j else 0) (Finset.mem_univ i)]
    simp only [if_true,hdiag,add_zero,Finset.sum_filter]
  have hl:∀k:G,londonLocalPairWeight g y k=(1/2:ℝ)*(∑i:LondonGroupSites g k,∑j∈Finset.univ.erase i,f i.1 j.1):=by
    intro k
    exact (london_ordered_pair_sum (fun i j:LondonGroupSites g k=>f i.1 j.1) (fun i j=>hsym _ _)).symm
  have he:londonPartitionPairWeight g y=(1/2:ℝ)*(∑i:S,∑j:S,if g i=g j then f i j else 0):=by
    unfold londonPartitionPairWeight
    simp_rw [hl,hI,←Finset.mul_sum,hW]
  refine ⟨he,?_,?_⟩
  · unfold londonPartitionPairWeight londonLocalPairWeight;positivity
  · rw [he]
    unfold londonWeight orderedPairWeight
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    rw [hI i]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j _ _
    positivity

#print axioms actual_london_partition_pair_weight
end
end LondonLower
