import ASEPFiniteRangePhysicalCycleBlockSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeBernoulliTransportSum {ι κ:Type*} [Fintype ι] [Fintype κ]
    (e:ι≃κ) (ρ:ℝ) (F:(κ→Bool)→ℂ):
    (∑m:ι→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (m∘e.symm))=
      ∑n:κ→Bool,(actualBernoulliProductWeight ρ n:ℂ)*F n:=by
  let M:((κ→Bool)≃(ι→Bool)):={
    toFun := fun f=>f∘e
    invFun := fun f=>f∘e.symm
    left_inv := by intro f;funext x;simp [Function.comp_def]
    right_inv := by intro f;funext x;simp [Function.comp_def] }
  rw [←Equiv.sum_comp M (fun m=>(actualBernoulliProductWeight ρ m:ℂ)*F (m∘e.symm))]
  apply Finset.sum_congr rfl
  intro n _
  change (actualBernoulliProductWeight ρ (n∘e):ℂ)*F ((n∘e)∘e.symm)=_
  rw [asepFiniteRangeBernoulliWeightEquiv]
  congr 1
  congr 1
  funext x
  simp [Function.comp_def]

theorem asepFiniteRangeBernoulliTransportSplit {ι κ α:Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (e:ι⊕κ≃α) (ρ:ℝ) (F:(α→Bool)→ℂ):
    (∑n:α→Bool,(actualBernoulliProductWeight ρ n:ℂ)*F n)=
      ∑a:ι→Bool,∑b:κ→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductWeight ρ b:ℂ)*F (Sum.elim a b∘e.symm):=by
  rw [←asepFiniteRangeBernoulliTransportSum e ρ F]
  convert asepFiniteRangeBernoulliSumTypeWeightedSum ρ (fun m=>F (m∘e.symm)) using 1 <;> congr 1 <;> ext x <;> simp

#print axioms asepFiniteRangeBernoulliTransportSum
#print axioms asepFiniteRangeBernoulliTransportSplit
end
end ASEPTwoPin
