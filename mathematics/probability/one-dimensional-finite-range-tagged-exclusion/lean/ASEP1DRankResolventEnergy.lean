import ASEP1DRankDriftResolvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def rankDualEnergyConstant (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ):ℝ:=
  (actualRankFluxBound S p 0)^2*localAnchorRateConstant L (2*L.natAbs+1)
theorem rankDualEnergyConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ):0≤rankDualEnergyConstant S p L:=
  mul_nonneg (sq_nonneg _) (localAnchorRateConstant_nonneg _ _)
theorem lineMarkedGeneratorEnergy_eq (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ F))=
      markedFiniteEnergy ρ hρ hρ1 S p (R+L) F.1:=by
  rw [lineGenerator_energyIdentity true S hS ρ hρ hρ1 p hp hpos L R hL hR hZ F hF]
  unfold lineArrowSquare markedFiniteEnergy markedArrowCost
  simp only [if_true]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [integral_const_mul,integral_finset_sum]
    intro u hu
    obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
    exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (markedArrowUpdate_measurable u z) measurable_id
  · intro z hz
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro u hu
    obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
    exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (markedArrowUpdate_measurable u z) measurable_id
theorem rankDrift_closedGraphDualBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    δ*(inner ℝ (lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)) a.1)^2≤rankDualEnergyConstant S p L*(-2*inner ℝ a.1 a.2):=by
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)
  let K:=rankDualEnergyConstant S p L
  let C:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|δ*(inner ℝ b a.1)^2≤K*(-2*inner ℝ a.1 a.2)}
  have hC:IsClosed C:=isClosed_le (continuous_const.mul ((continuous_const.inner continuous_fst).pow 2)) (continuous_const.mul (continuous_const.mul (continuous_fst.inner continuous_snd)))
  apply closure_minimal _ hC ha
  intro x hx
  obtain ⟨F,rfl⟩:=hx
  obtain ⟨hM,⟨M,hM'⟩,_⟩:=F.2
  let R:=physicalCylinderRadius F
  have hRF:=physicalCylinderRadius_spec F
  have H:=rankDrift_energyDual ρ hρ hρ1 S p hp δ hδ hS4 hP hS L R hL hRF.1 hZ F.1 hM M hM' hRF.2
  change δ*(inner ℝ b (lineCylinderToLp ρ hρ hρ1 F))^2≤K*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ F)))
  rw [lineCylinder_inner,lineMarkedGeneratorEnergy_eq S hS ρ hρ hρ1 p hp hpos L R hL hRF.1 hZ F hRF.2]
  have He:(∫η,b η*F.1 η ∂palmMeasure ρ hρ hρ1)=∫η,rankDrift S p η*F.1 η ∂palmMeasure ρ hρ hρ1:=by
    apply integral_congr_ae
    have Hb:=MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ))
    filter_upwards [Hb] with η hη
    change ((MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ))) η)*F.1 η=_
    rw [hη]
    rfl
  rw [He]
  exact H
theorem rankDrift_resolvent_uniformEnergy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (lam:ℝ) (hlam:0<lam) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (he:lam•a.1-a.2=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)):
    lam*‖a.1‖^2-inner ℝ a.1 a.2≤2*rankDualEnergyConstant S p L/δ:=by
  have Hd:=rankDrift_closedGraphDualBound S hS ρ hρ hρ1 p hp hpos L hL hZ δ hδ hS4 hP a ha
  rw [←he,real_inner_comm,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at Hd
  have hd:=lineClosedGraph_dissipative true S hS ρ hρ hρ1 p hp hpos L hL hZ a ha
  let E:=lam*‖a.1‖^2-inner ℝ a.1 a.2
  let K:=rankDualEnergyConstant S p L
  have hE:0≤E:=by unfold E;nlinarith [mul_nonneg hlam.le (sq_nonneg ‖a.1‖)]
  have hK:0≤K:=rankDualEnergyConstant_nonneg S p L
  have H:δ*E^2≤2*K*E:=by unfold E K at *;nlinarith [mul_nonneg hK (mul_nonneg hlam.le (sq_nonneg ‖a.1‖))]
  change E≤2*K/δ
  rw [le_div_iff₀ hδ]
  by_cases h:E=0
  · simp [h,hK]
  · exact le_of_mul_le_mul_right (by nlinarith only [H]) (lt_of_le_of_ne hE (Ne.symm h))
#print axioms rankDualEnergyConstant_nonneg
#print axioms lineMarkedGeneratorEnergy_eq
#print axioms rankDrift_closedGraphDualBound
#print axioms rankDrift_resolvent_uniformEnergy
end
end ASEP1D
