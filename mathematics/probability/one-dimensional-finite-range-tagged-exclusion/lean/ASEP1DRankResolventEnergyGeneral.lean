import ASEP1DRankResolventEnergy
import ASEP1DActualRankFluxL2EnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankDualEnergyConstant_general (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (L:ℤ):ℝ:=
  (actualRankFluxBound S p 0)^2*generalRankCost S p δ L
theorem rankDualEnergyConstant_nonneg_general (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (L:ℤ):0≤rankDualEnergyConstant_general S p δ L:=
  mul_nonneg (sq_nonneg _) (generalRankCost_nonneg S p δ _)
theorem rankDrift_closedGraphDualBound_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    δ*(inner ℝ (lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)) a.1)^2≤rankDualEnergyConstant_general S p δ L*(-2*inner ℝ a.1 a.2):=by
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)
  let K:=rankDualEnergyConstant_general S p δ L
  let C:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|δ*(inner ℝ b a.1)^2≤K*(-2*inner ℝ a.1 a.2)}
  have hC:IsClosed C:=isClosed_le (continuous_const.mul ((continuous_const.inner continuous_fst).pow 2)) (continuous_const.mul (continuous_const.mul (continuous_fst.inner continuous_snd)))
  apply closure_minimal _ hC ha
  intro x hx
  obtain ⟨F,rfl⟩:=hx
  obtain ⟨hM,⟨M,hM'⟩,_⟩:=F.2
  let R:=physicalCylinderRadius F
  have hRF:=physicalCylinderRadius_spec F
  have H:=rankDrift_energyDual_general ρ hρ hρ1 S p hp δ hδ hControl hS L R hL hRF.1 hZ F.1 hM M hM' hRF.2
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
theorem rankDrift_resolvent_uniformEnergy_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (lam:ℝ) (hlam:0<lam) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (he:lam•a.1-a.2=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ)):
    lam*‖a.1‖^2-inner ℝ a.1 a.2≤2*rankDualEnergyConstant_general S p δ L/δ:=by
  have Hd:=rankDrift_closedGraphDualBound_general S hS ρ hρ hρ1 p hp hpos L hL hZ δ hδ hControl a ha
  rw [←he,real_inner_comm,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at Hd
  have hd:=lineClosedGraph_dissipative true S hS ρ hρ hρ1 p hp hpos L hL hZ a ha
  let E:=lam*‖a.1‖^2-inner ℝ a.1 a.2
  let K:=rankDualEnergyConstant_general S p δ L
  have hE:0≤E:=by unfold E;nlinarith [mul_nonneg hlam.le (sq_nonneg ‖a.1‖)]
  have hK:0≤K:=rankDualEnergyConstant_nonneg_general S p δ L
  have H:δ*E^2≤2*K*E:=by unfold E K at *;nlinarith [mul_nonneg hK (mul_nonneg hlam.le (sq_nonneg ‖a.1‖))]
  change E≤2*K/δ
  rw [le_div_iff₀ hδ]
  by_cases h:E=0
  · simp [h,hK]
  · exact le_of_mul_le_mul_right (by nlinarith only [H]) (lt_of_le_of_ne hE (Ne.symm h))
#print axioms rankDualEnergyConstant_general
#print axioms rankDualEnergyConstant_nonneg_general
#print axioms rankDrift_closedGraphDualBound_general
#print axioms rankDrift_resolvent_uniformEnergy_general
end
end ASEP1D
