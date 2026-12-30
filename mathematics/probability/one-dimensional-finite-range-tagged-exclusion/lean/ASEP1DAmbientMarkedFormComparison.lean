import ASEP1DMarkedRestoreSummedEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def ambientFiniteEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (R:ℤ) (F:(ℤ→Bool)→ℝ):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-R) R,∫η,(F (orderArrowUpdate η u z)-F η)^2 ∂palmMeasure ρ hρ hρ1
theorem ambientArrowEnergy_triangle (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ)
    (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,(F (orderArrowUpdate η u z)-F η)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*(∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)+2*restoreArrowEnergy ρ hρ hρ1 u z F:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hI:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (orderArrowUpdate_measurable u z) measurable_id
  have hJ:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (markedArrowUpdate_measurable u z) measurable_id
  have hK:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (markedArrowUpdate_measurable u z) (orderArrowUpdate_measurable u z)
  simp only [id_eq] at hI hJ
  unfold restoreArrowEnergy markedArrowCost
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hJ.const_mul _) (hK.const_mul _)]
  apply integral_mono hI ((hJ.const_mul _).add (hK.const_mul _))
  intro η
  dsimp
  nlinarith [sq_nonneg (2*F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z)-F η)]
theorem ambientMarked_finiteFormComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L R:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*ambientFiniteEnergy ρ hρ hρ1 S p R F≤
      (2*δ+2*restoreEnergyConstant S p L)*markedFiniteEnergy ρ hρ hρ1 S p (max R (L+4*((2*L.natAbs+1:ℕ):ℤ)+2)) F:=by
  let E:=markedFiniteEnergy ρ hρ hρ1 S p R F
  let G:=∑z∈S,p z*∑u∈Finset.Icc (-R) R,restoreArrowEnergy ρ hρ hρ1 u z F
  have H:ambientFiniteEnergy ρ hρ hρ1 S p R F≤2*E+2*G:=by
    unfold ambientFiniteEnergy E G markedFiniteEnergy
    calc
      _≤∑z∈S,p z*∑u∈Finset.Icc (-R) R,(2*(∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)+2*restoreArrowEnergy ρ hρ hρ1 u z F):=
        Finset.sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu=>ambientArrowEnergy_triangle ρ hρ hρ1 u z F hF C hC) (hp z)
      _=_:=by
        simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,mul_add,←mul_assoc,mul_comm (p _) 2,mul_assoc]
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have HG:=markedRestore_summedEnergy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L R hL hZ F hF C hC
  let B:=max R (L+4*((2*L.natAbs+1:ℕ):ℤ)+2)
  let E':=markedFiniteEnergy ρ hρ hρ1 S p B F
  have HE:E≤E':=markedFiniteEnergy_mono ρ hρ hρ1 S p hp R B (le_max_left _ _) F
  have HE2:markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F≤E':=markedFiniteEnergy_mono ρ hρ hρ1 S p hp _ B (le_max_right _ _) F
  have hK:0≤restoreEnergyConstant S p L:=by
    unfold restoreEnergyConstant
    exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (sq_nonneg _)) (sq_nonneg _)) (by positivity)) (localAnchorRateConstant_nonneg _ _)
  have HG':δ*G≤restoreEnergyConstant S p L*E':=HG.trans (mul_le_mul_of_nonneg_left HE2 hK)
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(2*E+2*G)≤(2*δ+2*restoreEnergyConstant S p L)*E'
  nlinarith [mul_le_mul_of_nonneg_left HE hδ.le]
#print axioms ambientArrowEnergy_triangle
#print axioms ambientMarked_finiteFormComparison
end
end ASEP1D
