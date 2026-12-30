import ASEP1DOrderRerootTelescopeEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem boundedDifference_square_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (T V:(ℤ→Bool)→(ℤ→Bool)) (hT:Measurable T) (hV:Measurable V):
    Integrable (fun η=>(F (T η)-F (V η))^2) (palmMeasure ρ hρ hρ1):=by
  haveI:IsProbabilityMeasure (palmMeasure ρ hρ hρ1):=by infer_instance
  apply Integrable.of_bound (((hF.comp hT).sub (hF.comp hV)).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((2*C)^2)
  apply Eventually.of_forall
  intro η
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:|F (T η)-F (V η)|≤2*C:=(abs_sub _ _).trans (by linarith [hC (T η),hC (V η)])
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
theorem markedRestore_branchEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z d r:ℤ) (hz:z≠0) (hZ:|z|≤L) (E:Set (ℤ→Bool)) (hE:MeasurableSet E)
    (hBranch:E⊆orderArrowBranch u z d)
    (hRank:∀η∈E,ordinaryRankIncrement (palmOccupation η) 0 u z=r):
    δ*(∫η in E,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂palmMeasure ρ hρ hρ1)≤
      (r.natAbs:ℝ)^2*(localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F):=by
  let μ:=palmMeasure ρ hρ hρ1
  let n:=r.natAbs
  let T:=fun (i:ℕ) (η:ℤ→Bool)=>orderReroot (orderArrowUpdate η u z) (min 0 r+(i:ℤ))
  let G:=fun i η=>adjacentAnchorCost F (T i η)
  let A:=localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F
  have hI:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (markedArrowUpdate_measurable u z) (orderArrowUpdate_measurable u z)
  have hTG (i:ℕ):Measurable (T i):=orderReroot_variable_measurable _ _ (orderArrowUpdate_measurable u z) measurable_const
  have hGI (i:ℕ):Integrable (G i) μ:=by
    unfold G adjacentAnchorCost
    exact boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (orderReroot_variable_measurable _ _ (hTG i) measurable_const) (hTG i)
  have H: (∫η in E,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂μ)≤
      (n:ℝ)*∑i∈Finset.range n,∫η in E,G i η ∂μ:=by
    rw [←integral_finset_sum _ (fun i hi=>(hGI i).integrableOn),←integral_const_mul]
    apply integral_mono_ae hI.integrableOn (((integrable_finset_sum _ (fun i hi=>(hGI i).integrableOn))).const_mul _)
    apply (ae_restrict_iff' hE).mpr
    apply Eventually.of_forall
    intro η hηE
    obtain ⟨hη,hu,hv,hd⟩:=hBranch hηE
    change (F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2≤(n:ℝ)*∑i∈Finset.range n,G i η
    rw [markedOrderArrow_rankRelation η hη u z hz hu hv,hRank η hηE]
    exact orderReroot_signedEnergy (orderArrowUpdate η u z) (orderArrowUpdate_twoSided η u z hη) F r
  have H2:∀i∈Finset.range n,δ*(∫η in E,G i η ∂μ)≤A:=by
    intro i hi
    have hi':i<n:=Finset.mem_range.mp hi
    have hr:r≠0:=by intro he;subst r;omega
    apply actualCrossedPair_postEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC u z d (min 0 r+(i:ℤ)) hZ E hE hBranch
    intro η hηE
    obtain ⟨hη,hu,hv,hd⟩:=hBranch hηE
    have hr':ordinaryRankIncrement (palmOccupation η) 0 u z≠0:=by rw [hRank η hηE];exact hr
    have HG:=markedRank_postCrossedGeometry η hη u z hz hu hv hr'
    dsimp only at HG
    rw [hRank η hηE,hd] at HG
    apply HG.2.2 <;> omega
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*((n:ℝ)*∑i∈Finset.range n,∫η in E,G i η ∂μ)≤(n:ℝ)^2*A
  rw [←mul_assoc,mul_comm δ _,mul_assoc,Finset.mul_sum]
  calc
    _≤(n:ℝ)*∑i∈Finset.range n,A:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum H2) (by positivity)
    _=(n:ℝ)^2*A:=by simp;ring
#print axioms boundedDifference_square_integrable
#print axioms markedRestore_branchEnergy
end
end ASEP1D
