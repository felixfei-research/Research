import ASEP1DActualRankFluxDualBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem rankDrift_fluxPairing (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,rankDrift S p η*F η ∂palmMeasure ρ hρ hρ1)=
      ∫η,actualRankFlux S p (fun _=>0) η*(F η-F (orderReroot η 1)) ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let J:=actualRankFlux S p (fun _=>0)
  let K:=actualRankFluxBound S p 0
  let T:=fun η:ℤ→Bool=>orderReroot η 1
  let V:=fun η:ℤ→Bool=>orderReroot η (-1)
  have hJ:Measurable J:=actualRankFlux_measurable S p _ measurable_const
  have hT:Measurable T:=orderReroot_variable_measurable id _ measurable_id measurable_const
  have hV:Measurable V:=orderReroot_variable_measurable id _ measurable_id measurable_const
  have hK:∀η,|J η|≤K:=actualRankFlux_bound S p _ 0 (by simp)
  have hK0:0≤K:=(abs_nonneg _).trans (hK (fun _=>false))
  have hI(T':(ℤ→Bool)→(ℤ→Bool))(hT':Measurable T') (V':(ℤ→Bool)→(ℤ→Bool))(hV':Measurable V'):
      Integrable (fun η=>J (T' η)*F (V' η)) μ:=boundedMeasurable_integrable ρ hρ hρ1 _ ((hJ.comp hT').mul (hF.comp hV')) (K*C)
       (fun η=>by rw [abs_mul];exact mul_le_mul (hK _) (hC _) (abs_nonneg _) hK0)
  have hEq:(fun η=>rankDrift S p η*F η)=ᵐ[μ](fun η=>(J η-J (V η))*F η):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    have H:=actualRankFlux_identity_local S p hS0 η ⟨hr,hl⟩ (fun _=>0)
    simp only [sub_self,Finset.sum_const_zero,mul_zero,add_zero] at H
    change rankDrift S p η=J η-J (V η) at H
    rw [H]
  have hShift:(∫η,J (V η)*F η ∂μ)=∫η,J η*F (T η) ∂μ:=by
    have he:(fun η=>J (V (T η))*F (T η))=ᵐ[μ](fun η=>J η*F (T η)):=by
      filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
      change J (orderReroot (orderReroot η 1) (-1))*F (T η)=_
      rw [orderReroot_comp η ⟨hr,hl⟩,show (1:ℤ)+ -1=0 by norm_num,orderReroot_zero]
    rw [←integral_congr_ae he]
    have H:=integral_map hT.aemeasurable ((hJ.comp hV).mul hF).aestronglyMeasurable (μ:=μ)
    change (∫η,J (V η)*F η ∂Measure.map T μ)=_ at H
    rw [orderReroot_preservesPalm ρ hρ hρ1 1] at H
    exact H
  change (∫η,rankDrift S p η*F η ∂μ)=∫η,J η*(F η-F (T η)) ∂μ
  rw [integral_congr_ae hEq]
  simp_rw [sub_mul,mul_sub]
  have hI1:Integrable (fun η=>J η*F η) μ:=hI id measurable_id id measurable_id
  have hI2:Integrable (fun η=>J (V η)*F η) μ:=hI V hV id measurable_id
  have hI3:Integrable (fun η=>J η*F (T η)) μ:=hI id measurable_id T hT
  rw [integral_sub hI1 hI2,integral_sub hI1 hI3,hShift]
theorem rankDrift_energyDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L N:ℤ) (hL:0≤L) (hN:0≤N) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (hSupport:orderPhysicalSupport N F):
    δ*(∫η,rankDrift S p η*F η ∂palmMeasure ρ hρ hρ1)^2≤
      (actualRankFluxBound S p 0)^2*localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
  rw [rankDrift_fluxPairing ρ hρ hρ1 S p hS0 F hF C hC]
  have H:=actualRankFlux_dualBound ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ (fun _=>0) measurable_const 0 (by simp) F hF C hC
  let T:=L+4*((2*L.natAbs+1:ℕ):ℤ)+2
  have H1:markedFiniteEnergy ρ hρ hρ1 S p T F≤markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
    by_cases h:T≤N+L
    · exact markedFiniteEnergy_mono ρ hρ hρ1 S p hp T (N+L) h F
    · exact (markedCylinderEnergy_stable ρ hρ hρ1 S p hS0 N L (N+L) T hN hZ le_rfl (by omega) F hSupport).symm.le
  apply H.trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left H1 (mul_nonneg (sq_nonneg _) (localAnchorRateConstant_nonneg _ _))
theorem rankDrift_centered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S):
    (∫η,rankDrift S p η ∂palmMeasure ρ hρ hρ1)=0:=by
  have H:=rankDrift_fluxPairing ρ hρ hρ1 S p hS0 (fun _=>1) measurable_const 1 (by simp)
  simpa using H
#print axioms rankDrift_fluxPairing
#print axioms rankDrift_energyDual
#print axioms rankDrift_centered
end
end ASEP1D
