import ASEP1DAmbientMarkedFormComparison
import ASEP1DMarkedRestoreSummedEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientMarked_finiteFormComparison_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L R:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*ambientFiniteEnergy ρ hρ hρ1 S p R F≤
      (2*δ+2*restoreEnergyConstant_general S p δ L)*markedFiniteEnergy ρ hρ hρ1 S p (max R (generalRankRadius S p δ L)) F:=by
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
  have HG:=markedRestore_summedEnergy_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L R hL hZ F hF C hC
  let B:=max R (generalRankRadius S p δ L)
  let E':=markedFiniteEnergy ρ hρ hρ1 S p B F
  have HE:E≤E':=markedFiniteEnergy_mono ρ hρ hρ1 S p hp R B (le_max_left _ _) F
  have HE2:markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F≤E':=markedFiniteEnergy_mono ρ hρ hρ1 S p hp _ B (le_max_right _ _) F
  have hK:0≤restoreEnergyConstant_general S p δ L:=by
    unfold restoreEnergyConstant_general
    exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (sq_nonneg _)) (sq_nonneg _)) (by positivity)) (generalRankCost_nonneg S p δ _)
  have HG':δ*G≤restoreEnergyConstant_general S p δ L*E':=HG.trans (mul_le_mul_of_nonneg_left HE2 hK)
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(2*E+2*G)≤(2*δ+2*restoreEnergyConstant_general S p δ L)*E'
  nlinarith [mul_le_mul_of_nonneg_left HE hδ.le]
#print axioms ambientMarked_finiteFormComparison_general
end
end ASEP1D
