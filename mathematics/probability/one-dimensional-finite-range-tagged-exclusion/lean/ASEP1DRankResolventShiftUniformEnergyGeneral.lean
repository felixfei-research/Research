import ASEP1DRankResolventShiftUniformEnergy
import ASEP1DRankResolventGradientLpUniformGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankResolvent_shiftUniformEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z) (R:ℤ) (hR:0≤R):
    ∃A B C:ℝ,0≤A∧0≤B∧0≤C∧∀lam:ℝ,0<lam→lam≤1→
      ∃u J:LineL2 ρ hρ hρ1,
        (u,lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
          (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        (u,lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))∈
          (lineGeneratorGraph false S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        (∫η in anchorVacancySet R,((orderRerootHilbert ρ hρ hρ1 1 u-u) η)^2 ∂palmMeasure ρ hρ hρ1)≤A∧
        (∀t:NNReal, (lineEndpointNorm false S hS0 ρ hρ hρ1 p hp hpos (orderRerootHilbert ρ hρ hρ1 1 u-u) t)^2≤B*(t:ℝ)+C*(t:ℝ)^2)∧
        lam*‖u‖^2≤2*rankDualEnergyConstant_general S p δ L/δ∧
        -inner ℝ u (lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))≤2*rankDualEnergyConstant_general S p δ L/δ∧
        -inner ℝ u (lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))≤(2*δ+2*restoreEnergyConstant_general S p δ L)*(2*rankDualEnergyConstant_general S p δ L/δ)/δ∧
        ‖J‖≤‖actualRankFluxToLp ρ hρ hρ1 S p 0‖+Real.sqrt (8*rankFluxConstantB_general S p δ L*rankDualEnergyConstant_general S p δ L/δ^2):=by
  let K:=rankDualEnergyConstant_general S p δ L
  let Q:=rankFluxConstantB_general S p δ L
  let E:=2*δ+2*restoreEnergyConstant_general S p δ L
  let J0:=actualRankFluxToLp ρ hρ hρ1 S p 0
  let H:=2*K/δ
  let W:=Real.sqrt H+2*(‖J0‖+Real.sqrt (8*Q*K/δ^2))
  have hK:0≤K:=rankDualEnergyConstant_nonneg_general S p δ _
  have hQ:0≤Q:=rankFluxConstantB_nonneg_general S p δ _
  have hr:0≤restoreEnergyConstant_general S p δ L:=by
    unfold restoreEnergyConstant_general
    exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (sq_nonneg _)) (sq_nonneg _)) (by positivity)) (generalRankCost_nonneg S p δ _)
  have hE:0≤E:=by unfold E;linarith
  have hH:0≤H:=by unfold H;positivity
  have hW:0≤W:=by unfold W;positivity
  let A:=2*generalRankCost S p δ R*H/δ
  let B:=16*E*H/δ
  let C:=16*W^2
  have hA:0≤A:=by unfold A;exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (generalRankCost_nonneg S p δ _)) hH) hδ.le
  refine ⟨A,B,C,hA,by unfold B;positivity,by unfold C;positivity,?_⟩
  intro lam hlam hlam1
  obtain ⟨u,J,hu,hv,hU,hJ⟩:=actualRankAmbientResolvent_exists_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos lam hlam
  let v:=lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  let w:=lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J)
  let D:=orderRerootHilbert ρ hρ hρ1 1
  change (u,v)∈_ at hu
  change (u,w)∈_ at hv
  change lam*‖u‖^2-inner ℝ u v≤H at hU
  have hN:0≤lam*‖u‖^2:=mul_nonneg hlam.le (sq_nonneg _)
  have hL:inner ℝ u v≤0:=lineClosedGraph_dissipative true S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ _ hu
  have hMass:lam*‖u‖^2≤H:=by linarith
  have hEnergy:-inner ℝ u v≤H:=by linarith
  have hForm:=lineMarkedAmbient_closedHilbertEnergy_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L (by omega) hZ hpos u v w hu hv
  change δ*(-2*inner ℝ u w)≤E*(-2*inner ℝ u v) at hForm
  have hForm':-inner ℝ u w≤E*H/δ:=by rw [le_div_iff₀ hδ];nlinarith only [hForm,mul_le_mul_of_nonneg_left hEnergy hE]
  have hdu:=orderGraph_closedDifference ρ hρ hρ1 S hS0 p hp L (by omega) hZ 1 (u,w) hv
  have hDE:=orderGraph_shiftDifferenceEnergy ρ hρ hρ1 S hS0 p hp L (by omega) hZ hpos 1 u w hv
  have hDE':-inner ℝ (D u-u) (D w-w)≤4*(E*H/δ):=by change -inner ℝ (D u-u) (D w-w)≤4*(-inner ℝ u w) at hDE; linarith only [hDE,hForm']
  have hMu:‖lam•u‖≤Real.sqrt H:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
    apply (Real.le_sqrt (by positivity) hH).2
    nlinarith only [hMass,mul_le_mul_of_nonneg_right hlam1 (show 0≤lam*‖u‖^2 by positivity)]
  have hJ':‖J-J0‖≤Real.sqrt (8*Q*K/δ^2):=by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    have HH:=mul_le_mul_of_nonneg_right hJ hδ.le
    unfold Q K J0 at *
    field_simp [hδ.ne'] at HH
    nlinarith only [HH]
  have hJb:‖J‖≤‖J0‖+Real.sqrt (8*Q*K/δ^2):=by
    calc
      _=‖(J-J0)+J0‖:=by abel_nf
      _≤‖J-J0‖+‖J0‖:=norm_add_le _ _
      _≤_:=by linarith
  have hw:‖w‖≤W:=by
    unfold w W
    apply (norm_sub_le _ _).trans
    have h:=norm_sub_le J (orderRerootHilbert ρ hρ hρ1 (-1) J)
    rw [LinearIsometry.norm_map] at h
    linarith
  have hdw:‖D w-w‖≤2*W:=(orderGraph_shiftDifferenceNorm ρ hρ hρ1 1 w).trans (by linarith)
  have hAweight:=lineAnchorWeighted_closedGraph_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L (by omega) hZ hpos R hR (u,v) hu
  refine ⟨u,J,hu,hv,?_,?_,hMass,hEnergy,hForm',hJb⟩
  · unfold A
    rw [le_div_iff₀ hδ]
    change δ*(∫η in anchorVacancySet R,((D u-u) η)^2 ∂palmMeasure ρ hρ hρ1)≤_ at hAweight
    nlinarith only [hAweight,mul_le_mul_of_nonneg_left hEnergy (generalRankCost_nonneg S p δ R)]
  · intro t
    have HT:=lineEndpoint_closedEstimate false S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ (D u-u,D w-w) hdu t
    have hN':‖D w-w‖^2≤(2*W)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdw
    change (lineEndpointNorm false S hS0 ρ hρ hρ1 p hp hpos (D u-u) t)^2≤_
    change (lineEndpointNorm false S hS0 ρ hρ hρ1 p hp hpos (D u-u) t)^2≤4*(t:ℝ)*(-inner ℝ (D u-u) (D w-w))+4*(t:ℝ)^2*‖D w-w‖^2 at HT
    have e:B=16*(E*H/δ):=by unfold B;ring
    rw [e]
    unfold C
    nlinarith only [HT,mul_le_mul_of_nonneg_left hDE' (show 0≤4*(t:ℝ) by positivity),mul_le_mul_of_nonneg_left hN' (show 0≤4*(t:ℝ)^2 by positivity)]
#print axioms actualRankResolvent_shiftUniformEnergy_general
end
end ASEP1D
