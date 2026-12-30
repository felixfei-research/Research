import ASEP1DGapCylinderLocalArrows
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gapCylinderArrowOrigins_card (V:Finset ℤ) (η:ℤ→Bool) (L:ℤ):
    (gapCylinderArrowOrigins V η L).card≤V.card*(2*(2*L+1).toNat):=by
  unfold gapCylinderArrowOrigins
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑j∈V,2*(2*L+1).toNat:=by
      apply Finset.sum_le_sum
      intro j hj
      apply (Finset.card_union_le _ _).trans
      rw [Int.card_Icc,Int.card_Icc,show orderPosition η j+L+1-(orderPosition η j-L)=2*L+1 by ring,
        show orderPosition η (j+1)+L+1-(orderPosition η (j+1)-L)=2*L+1 by ring]
      omega
    _=_:=by simp [nsmul_eq_mul]
def orderGapGenerator (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈gapCylinderArrowOrigins V η L,
    (F (gapSequence (orderArrowUpdate η u z))-F (gapSequence η))
theorem orderGapGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ)
    (C:ℝ) (hC:∀g,|F g|≤C) (η:ℤ→Bool):
    |orderGapGenerator S p L V F η|≤(∑z∈S,p z)*(V.card*(2*(2*L+1).toNat):ℕ)*(2*C):=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC _)
  unfold orderGapGenerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*((V.card*(2*(2*L+1).toNat):ℕ)*(2*C)):=by
      apply Finset.sum_le_sum
      intro z hz
      rw [abs_mul,abs_of_nonneg (hp z)]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈gapCylinderArrowOrigins V η L,2*C:=Finset.sum_le_sum fun u hu=>(abs_sub _ _).trans (by linarith [hC (gapSequence (orderArrowUpdate η u z)),hC (gapSequence η)])
        _≤_:=by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast gapCylinderArrowOrigins_card V η L) (by positivity)
    _=_:=by rw [←Finset.sum_mul];ring
#print axioms gapCylinderArrowOrigins_card
#print axioms orderGapGenerator_bound
end
end ASEP1D
