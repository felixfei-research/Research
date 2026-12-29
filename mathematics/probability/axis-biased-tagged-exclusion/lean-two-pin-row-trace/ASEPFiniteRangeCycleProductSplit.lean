import ASEPFiniteRangeCycleKernelEdgeExpansion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeBernoulliSumTypeWeight {ι κ:Type*} [Fintype ι] [Fintype κ]
    (ρ:ℝ) (a:ι→Bool) (b:κ→Bool):
    actualBernoulliProductWeight ρ (Sum.elim a b)=actualBernoulliProductWeight ρ a*actualBernoulliProductWeight ρ b:=by
  unfold actualBernoulliProductWeight
  rw [Fintype.prod_sum_type]
  rfl

def asepFiniteRangeSumMaskEquiv (ι κ:Type*):((ι⊕κ)→Bool)≃((ι→Bool)×(κ→Bool)) where
  toFun m:=(m∘Sum.inl,m∘Sum.inr)
  invFun p:=Sum.elim p.1 p.2
  left_inv m:=by funext z;cases z <;> rfl
  right_inv p:=by cases p;rfl

theorem asepFiniteRangeBernoulliSumTypeWeightedSum {ι κ:Type*} [Fintype ι] [Fintype κ]
    (ρ:ℝ) (F:((ι⊕κ)→Bool)→ℂ):
    (∑m,(actualBernoulliProductWeight ρ m:ℂ)*F m)=
      ∑a:ι→Bool,∑b:κ→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductWeight ρ b:ℂ)*F (Sum.elim a b):=by
  let e:=asepFiniteRangeSumMaskEquiv ι κ
  have H:=Equiv.sum_comp e.symm (fun m=>(actualBernoulliProductWeight ρ m:ℂ)*F m)
  rw [←H,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (actualBernoulliProductWeight ρ (Sum.elim a b):ℂ)*F (Sum.elim a b)=_
  rw [asepFiniteRangeBernoulliSumTypeWeight,Complex.ofReal_mul]

theorem asepFiniteRangeBernoulliWeightEquiv {ι κ:Type*} [Fintype ι] [Fintype κ]
    (e:ι≃κ) (ρ:ℝ) (a:κ→Bool):
    actualBernoulliProductWeight ρ (a∘e)=actualBernoulliProductWeight ρ a:=
  Equiv.prod_comp e (fun i=>actualBulkBernoulliWeight ρ (a i))

#print axioms asepFiniteRangeBernoulliSumTypeWeight
#print axioms asepFiniteRangeBernoulliSumTypeWeightedSum
#print axioms asepFiniteRangeBernoulliWeightEquiv
end
end ASEPTwoPin
