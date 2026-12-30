import ASEP1DMarkedGeneratingAnchorRestore
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def RankControlAt (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (R:ℤ) (B:ℤ) (C:ℝ):Prop:=
    0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
      δ*(∫η in anchorVacancySet R,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
        C*markedFiniteEnergy ρ hρ hρ1 S p B F∧
      ∀(u z:ℤ) (hz:z≠0) (hZ:|z|≤R),
        δ*restoreArrowEnergy ρ hρ hρ1 u z F≤
        ((orderShiftRange z).card:ℝ)^2*(R:ℝ)^2*(C*markedFiniteEnergy ρ hρ hρ1 S p B F)
def RankControlAll (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ):Prop:=
    ∀R:ℤ,0≤R→∃B:ℤ,∃C:ℝ,RankControlAt S p δ R B C
theorem rankControlAll_exists (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (δ:ℝ) (hδ:0<δ):
    RankControlAll S p δ:=by
  intro R hR
  obtain ⟨B,C,hB,hC,H⟩:=generatingAnchorControl_exists S p hp hS hgen hdiv L hL hZ R hR
  -- Restore control is evaluated at the desired R, not necessarily the kernel range.
  -- The exact R coefficient is recovered by reusing the finite synthetic support comparison at R.
  obtain ⟨B3,C3,hB3,hC3,H3⟩:=markedLocalSimulatedEnergy S p hp hS hgen hdiv L hL hZ (R+4*((2*R.natAbs+1:ℕ):ℤ)+2)
  let D:=localAnchorRateConstant R (2*R.natAbs+1)*C3
  have hD:0≤D:=mul_nonneg (localAnchorRateConstant_nonneg _ _) hC3
  refine ⟨max B B3,δ*max C D,by omega,by positivity,?_⟩
  intro ρ hρ hρ1 F hF M hM
  let E:=markedFiniteEnergy ρ hρ hρ1 S p (max B B3) F
  have hE:0≤E:=Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (Finset.sum_nonneg fun u _=>markedArrowCost_integral_nonneg ρ hρ hρ1 u z F)
  have H0:=(H ρ hρ hρ1 F hF M hM).trans (mul_le_mul_of_nonneg_left (markedFiniteEnergy_mono ρ hρ hρ1 S p hp B (max B B3) (le_max_left _ _) F) hC)
  constructor
  · exact (mul_le_mul_of_nonneg_left H0 hδ.le).trans (by change δ*(C*E)≤δ*max C D*E;nlinarith only [mul_le_mul_of_nonneg_right (le_max_left C D) (show 0≤δ*E by positivity)])
  · intro u z hz hzR
    have H4:=markedRestore_globalEnergy ρ hρ hρ1 pseudoMarkedSupport (fun _=>1) (by simp) 1 (by norm_num) (by rfl) (by simp) R hR F hF M hM u z hz hzR
    rw [one_mul,pseudoMarkedEnergy_eq] at H4
    let K:=((orderShiftRange z).card:ℝ)^2*(R:ℝ)^2
    have hK:0≤K:=by unfold K;positivity
    have H5:=mul_le_mul_of_nonneg_left (H3 ρ hρ hρ1 F hF M hM) (mul_nonneg hK (localAnchorRateConstant_nonneg R (2*R.natAbs+1)))
    have H6:restoreArrowEnergy ρ hρ hρ1 u z F≤K*D*markedFiniteEnergy ρ hρ hρ1 S p B3 F:=H4.trans (by convert H5 using 1 <;> ring)
    have H7:=H6.trans (mul_le_mul_of_nonneg_left (markedFiniteEnergy_mono ρ hρ hρ1 S p hp B3 (max B B3) (le_max_right _ _) F) (mul_nonneg hK hD))
    apply (mul_le_mul_of_nonneg_left H7 hδ.le).trans
    change δ*(K*D*E)≤K*(δ*max C D*E)
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_right C D) (show 0≤δ*K*E by positivity)]
def generalRankRadius (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (R:ℤ):ℤ:=
    if H:∃B:ℤ,∃C:ℝ,RankControlAt S p δ R B C then H.choose else 0
def generalRankCost (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (R:ℤ):ℝ:=
    if H:∃B:ℤ,∃C:ℝ,RankControlAt S p δ R B C then H.choose_spec.choose else 0
theorem generalRankControl_spec (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (h:RankControlAll S p δ) (R:ℤ) (hR:0≤R):
    RankControlAt S p δ R (generalRankRadius S p δ R) (generalRankCost S p δ R):=by
  have H:=h R hR
  unfold generalRankRadius generalRankCost
  rw [dif_pos H,dif_pos H]
  exact H.choose_spec.choose_spec
theorem generalRankCost_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (R:ℤ):0≤generalRankCost S p δ R:=by
  unfold generalRankCost
  split_ifs with H
  · exact H.choose_spec.choose_spec.2.1
  · exact le_rfl
theorem generalRankRadius_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (R:ℤ):0≤generalRankRadius S p δ R:=by
  unfold generalRankRadius
  split_ifs with H
  · exact H.choose_spec.choose_spec.1
  · exact le_rfl
#print axioms rankControlAll_exists
#print axioms generalRankControl_spec
#print axioms generalRankCost_nonneg
#print axioms generalRankRadius_nonneg
end
end ASEP1D
