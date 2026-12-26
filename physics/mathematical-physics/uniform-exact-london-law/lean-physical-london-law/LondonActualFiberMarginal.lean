import LondonActualPartitionCrossReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G]
variable {P:Type*} [Fintype P] [DecidableEq P]

lemma london_fiber_pair_marginal_eq (g:S→G)(k:G)
    (ψ:E→E→ℝ)(a b i:LondonGroupSites g k)(x:E):
    londonPairRealMarginal μ ψ a b i x=londonPairRealMarginal μ ψ a.1 b.1 i.1 x:=by
  unfold londonPairRealMarginal
  by_cases h:i=a
  · subst i;simp
  · by_cases h2:i=b
    · subst i
      have hh:b.1≠a.1:=fun h0=>h (Subtype.ext h0)
      simp [h,hh]
    · have ha:i.1≠a.1:=fun h0=>h (Subtype.ext h0)
      have hb:i.1≠b.1:=fun h0=>h2 (Subtype.ext h0)
      simp [h,h2,ha,hb]

/-- The local-group marginal correction, computed on its genuine
fiber of positions, is literally identical to the prior global
indexing used by the R21 physical cross estimate. -/
theorem actual_london_fiber_marginal_eq (g:S→G)(k:G)
    (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→LondonGroupSites g k)(r:S→S→ℝ)
    (i:LondonGroupSites g k):
    londonCorrelatedSignedMarginal μ (fun i:LondonGroupSites g k=>φ i.1) ψ a b
      (fun i j:LondonGroupSites g k=>r i.1 j.1) i=
    londonCorrelatedSignedMarginal μ φ ψ (fun p=>(a p).1) (fun p=>(b p).1) r i.1:=by
  funext x
  unfold londonCorrelatedSignedMarginal londonGroupPairBudget
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have h1:i=a p↔i.1=(a p).1:=⟨fun h=>congrArg Subtype.val h,Subtype.ext⟩
  have h2:i=b p↔i.1=(b p).1:=⟨fun h=>congrArg Subtype.val h,Subtype.ext⟩
  simp only [london_fiber_pair_marginal_eq μ g k,h1,h2]

lemma london_lifted_pair_unique (g:S→G)(k:G)
    (a b:P→LondonGroupSites g k)
    (h:∀p q:P,p≠q→({a p,b p}:Finset (LondonGroupSites g k))≠{a q,b q}):
    ∀p q:P,p≠q→({(a p).1,(b p).1}:Finset S)≠{(a q).1,(b q).1}:=by
  intro p q hn H
  apply h p q hn
  apply Finset.ext
  intro i
  have hEq: i.1∈({(a p).1,(b p).1}:Finset S)↔i.1∈({(a q).1,(b q).1}:Finset S):=by rw [H]
  simpa [Subtype.ext_iff] using hEq

#print axioms actual_london_fiber_marginal_eq
end
end LondonLower
