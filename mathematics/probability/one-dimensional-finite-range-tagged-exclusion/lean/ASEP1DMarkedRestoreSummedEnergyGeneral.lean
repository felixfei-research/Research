import ASEP1DMarkedRestoreSummedEnergy
import ASEP1DActualCrossedPairEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def restoreEnergyConstant_general (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (L:ℤ):ℝ:=
  (∑z∈S,p z*((orderShiftRange z).card:ℝ)^2)*(L:ℝ)^2*((Finset.Icc (-L) L).card:ℝ)*generalRankCost S p δ L
theorem markedRestore_summedEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L R:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∑z∈S,p z*∑u∈Finset.Icc (-R) R,restoreArrowEnergy ρ hρ hρ1 u z F)≤
      restoreEnergyConstant_general S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F:=by
  let A:=generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F
  let J:=Finset.Icc (-L) L
  let T:=Finset.Icc (-R) R
  let K:=fun z=>((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*A
  have H(z:ℤ)(hz:z∈S):δ*(∑u∈T,restoreArrowEnergy ρ hρ hρ1 u z F)≤(J.card:ℝ)*K z:=by
    have hz0:z≠0:=fun h=>hS0 (h ▸ hz)
    have he:∑u∈T,restoreArrowEnergy ρ hρ hρ1 u z F=∑u∈T∩J,restoreArrowEnergy ρ hρ hρ1 u z F:=by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro u hu hn
      have hJ:u∉J:=fun h=>hn (Finset.mem_inter.mpr ⟨hu,h⟩)
      have hU:L < |u|:=by unfold J at hJ;rw [Finset.mem_Icc,←abs_le] at hJ;omega
      exact markedRestore_far_integral ρ hρ hρ1 F u z hz0 ((hZ z hz).trans_lt hU)
    rw [he]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun u hu hn=>restoreArrowEnergy_nonneg ρ hρ hρ1 u z F)) hδ.le).trans
    rw [Finset.mul_sum]
    calc
      _≤∑u∈J,K z:=Finset.sum_le_sum fun u hu=>markedRestore_globalEnergy_general ρ hρ hρ1 S p hp δ hδ hControl L hL F hF C hC u z hz0 (hZ z hz)
      _=_:=by simp
  change δ*(∑z∈S,p z*∑u∈T,restoreArrowEnergy ρ hρ hρ1 u z F)≤_
  rw [Finset.mul_sum]
  calc
    _≤∑z∈S,p z*((J.card:ℝ)*K z):=by
      apply Finset.sum_le_sum
      intro z hz
      rw [←mul_assoc,mul_comm δ _,mul_assoc]
      exact mul_le_mul_of_nonneg_left (H z hz) (hp z)
    _=_:=by
      unfold K A restoreEnergyConstant_general J
      rw [show (∑z∈S,p z*(↑(#(Finset.Icc (-L) L))*((↑(#(orderShiftRange z)):ℝ)^2*(L:ℝ)^2*(generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F)))) =
        ∑z∈S,p z*(↑(#(orderShiftRange z)):ℝ)^2*((L:ℝ)^2*↑(#(Finset.Icc (-L) L))*generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F) by apply Finset.sum_congr rfl;intro z hz;ring]
      rw [←Finset.sum_mul]
      ring
#print axioms restoreEnergyConstant_general
#print axioms markedRestore_summedEnergy_general
end
end ASEP1D
