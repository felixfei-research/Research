import ASEP1DMarkedRestoreFar
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def restoreArrowEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ):ℝ:=
  ∫η,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂palmMeasure ρ hρ hρ1
def restoreEnergyConstant (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ):ℝ:=
  (∑z∈S,p z*((orderShiftRange z).card:ℝ)^2)*(L:ℝ)^2*((Finset.Icc (-L) L).card:ℝ)*localAnchorRateConstant L (2*L.natAbs+1)
theorem restoreArrowEnergy_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ):
    0≤restoreArrowEnergy ρ hρ hρ1 u z F:=integral_nonneg fun η=>sq_nonneg _
theorem markedRestore_summedEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L R:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∑z∈S,p z*∑u∈Finset.Icc (-R) R,restoreArrowEnergy ρ hρ hρ1 u z F)≤
      restoreEnergyConstant S p L*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F:=by
  let A:=localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F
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
      _≤∑u∈J,K z:=Finset.sum_le_sum fun u hu=>markedRestore_globalEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC u z hz0 (hZ z hz)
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
      unfold K A restoreEnergyConstant J
      rw [show (∑z∈S,p z*(↑(#(Finset.Icc (-L) L))*((↑(#(orderShiftRange z)):ℝ)^2*(L:ℝ)^2*(localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F)))) =
        ∑z∈S,p z*(↑(#(orderShiftRange z)):ℝ)^2*((L:ℝ)^2*↑(#(Finset.Icc (-L) L))*localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F) by apply Finset.sum_congr rfl;intro z hz;ring]
      rw [←Finset.sum_mul]
      ring
#print axioms restoreArrowEnergy_nonneg
#print axioms markedRestore_summedEnergy
end
end ASEP1D
