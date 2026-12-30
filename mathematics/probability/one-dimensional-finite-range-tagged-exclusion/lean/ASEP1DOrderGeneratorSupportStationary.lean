import ASEP1DOrderCylinderGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderEnvGenerator_support (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    orderPhysicalSupport (R+2*L) (orderEnvGenerator S p R L F):=by
  intro η ξ h
  have he:F η=F ξ:=hF _ _ fun x hx=>h x (by omega)
  unfold orderEnvGenerator
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply Finset.sum_congr rfl;intro u hu
  rw [he]
  congr 1
  apply hF;intro x hx
  by_cases h0:x=0
  · subst x;simp [palmOccupation]
  · have hU:|u|≤R+L:=by rw [Finset.mem_Icc,←abs_le] at hu;exact hu
    have hV:|u+z|≤R+2*L:=(abs_add_le _ _).trans (by linarith [hZ z hz])
    have hg1:palmOccupation η u=palmOccupation ξ u:=h u (by omega)
    have hg2:palmOccupation η (u+z)=palmOccupation ξ (u+z):=h _ hV
    have hg:(palmOccupation η u=true∧palmOccupation η (u+z)=false)↔(palmOccupation ξ u=true∧palmOccupation ξ (u+z)=false):=by rw [hg1,hg2]
    have hd:orderArrowShift (palmOccupation η) u z=orderArrowShift (palmOccupation ξ) u z:=by
      apply orderArrowShift_support
      intro y hy
      apply h
      rw [Finset.mem_Icc] at hy
      rw [abs_le] at hU hV ⊢
      omega
    unfold palmOccupation
    rw [if_neg h0,if_neg h0]
    unfold orderArrowUpdate
    by_cases H:palmOccupation η u=true∧palmOccupation η (u+z)=false
    · rw [if_pos H,if_pos (hg.mp H),←hd,unsqueeze_squeeze _ h0]
      let d:=orderArrowShift (palmOccupation η) u z
      have hD:|d|≤L:=(orderArrowShift_bound _ _ _).trans (hZ z hz)
      have hh:|d+x|≤R+2*L:=(abs_add_le _ _).trans (by omega)
      change ordinaryJump (palmOccupation η) u (u+z) (d+x)=ordinaryJump (palmOccupation ξ) u (u+z) (d+x)
      unfold ordinaryJump
      rw [h _ hh]
    · rw [if_neg H,if_neg (not_congr hg |>.mp H)]
      have HH:=h x (by omega:|x|≤R+2*L)
      simpa [palmOccupation,h0] using HH
theorem orderEnvGenerator_invariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ)
    (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∫η,orderEnvGenerator S p R L F η ∂palmMeasure ρ hρ hρ1=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  let K:=R+3*L+3
  have hK:R+L≤K:=by omega
  simp_rw [orderEnvGenerator_cutoff S p R L K hR hZ hK F hF]
  have hI (u z:ℤ):Integrable (fun η=>F (orderArrowUpdate η u z)-F η) μ:=by
    apply Integrable.of_bound ((hM.comp (orderArrowUpdate_measurable u z)).sub hM).stronglyMeasurable.aestronglyMeasurable (2*C)
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs]
    change |F (orderArrowUpdate η u z)-F η|≤2*C
    exact (abs_sub _ _).trans (by linarith [hC (orderArrowUpdate η u z),hC η])
  have hIF:Integrable F μ:=Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC _)
  have hUF (u z:ℤ):Integrable (fun η=>F (orderArrowUpdate η u z)) μ:=
    Integrable.of_bound (hM.comp (orderArrowUpdate_measurable u z)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC _)
  rw [integral_finset_sum _ (fun z _=>(integrable_finset_sum _ (fun u _=>hI u z)).const_mul _)]
  apply Finset.sum_eq_zero;intro z hz
  rw [integral_const_mul,integral_finset_sum _ (fun u _=>hI u z)]
  have hEq (u:ℤ):(∫η,F (orderArrowUpdate η u z)-F η ∂μ)=
      (∫η in orderArrowGateSet u z,F (orderArrowUpdate η u z) ∂μ)-(∫η in orderArrowGateSet u z,F η ∂μ):=by
    rw [←integral_sub (hUF u z).integrableOn hIF.integrableOn,←integral_indicator (orderArrowGate_measurable u z)]
    apply integral_congr_ae;apply Eventually.of_forall;intro η
    by_cases he:η∈orderArrowGateSet u z
    · rw [Set.indicator_of_mem he]
    · rw [Set.indicator_of_notMem he]
      have H:orderArrowUpdate η u z=η:=by unfold orderArrowUpdate;exact if_neg he
      dsimp only;rw [H,sub_self]
  simp_rw [hEq,Finset.sum_sub_distrib]
  have h1:3*|z|≤K:=by unfold K;linarith [hZ z hz]
  have h2:|z|<K:=by unfold K;linarith [hZ z hz]
  have hV:∀x∈orderPhysicalWindow R,|unsqueeze x|<K-|z|:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    rw [Finset.mem_Icc,←abs_le] at hy
    by_cases h0:y=0
    · subst y
      change |unsqueeze (squeeze 0)|<K-|z|
      simp [unsqueeze,squeeze]
      unfold K;linarith [hZ z hz]
    · rw [unsqueeze_squeeze y h0]
      unfold K;linarith [hZ z hz]
  have H:=orderArrowCylinder_stationary ρ hρ hρ1 (orderPhysicalWindow R) F hM (orderPhysicalSupport_cylinder R F hF) C hC K z h1 h2 hV
  rw [H,mul_zero]
#print axioms orderEnvGenerator_support
#print axioms orderEnvGenerator_invariant
end
end ASEP1D
