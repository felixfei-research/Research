import ASEPActualPalmCompletedResolventCutoffUniformZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

theorem actualBallisticZSubBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0):
    actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (f-g)≤
      2*(actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v f+actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v g):=by
  let Z:=actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v
  let A:=actualBallisticTestCloudCLM n hn lam t w α ρ hlam ht hα v
  let B:= -(actualPalmMergedDriftCLM ρ v)
  have he (x:GlobalCloudL2):(Z x).toReal=(inner ℂ (A x) (B x)).re:=by
    unfold Z A B
    rw [actualBallisticTestCloudCLM_apply,ContinuousLinearMap.neg_apply,actualPalmMergedDriftCLM_apply]
    exact (actualBallisticTestDegreeZRealExact n hn lam t w α ρ hlam ht hα v x).symm
  have hp:0≤(inner ℂ (A (f+g)) (B (f+g))).re:=he (f+g) ▸ ENNReal.toReal_nonneg
  have hZ:Z f≠⊤ ∧ Z g≠⊤:=⟨actualBallisticDegreeZFinite n hn lam t w α ρ 8 hlam ht hα v f hf,actualBallisticDegreeZFinite n hn lam t w α ρ 8 hlam ht hα v g hg⟩
  have hZs:Z (f-g)≠⊤:=actualBallisticDegreeZFinite n hn lam t w α ρ 8 hlam ht hα v (f-g) (by intro C h;rw [lp.coeFn_sub,Pi.sub_apply,hf C h,hg C h,sub_self])
  change Z (f-g)≤2*(Z f+Z g)
  apply (ENNReal.toReal_le_toReal hZs (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr hZ))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hZ.1 hZ.2,ENNReal.toReal_ofNat]
  simp_rw [he,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
  simp only [map_add,inner_add_left,inner_add_right,Complex.add_re] at hp
  linarith

theorem actualBallisticDegreeAFullBound (n:ℕ) (hn:0<n) (lam δ:ℝ) (hlam:0≤lam) (u:GlobalCloudL2)
    (hu:∀B,B.card≠n→u B=0):
    actualDegreeBallisticA n hn lam δ u≤ENNReal.ofReal (lam*‖u‖^2)+(1/4)*complexExchangeEnergy n u:=by
  unfold actualDegreeBallisticA
  have h: (∫⁻ z:UnitTorus2,ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam 1 (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)))=
      ENNReal.ofReal lam*homogeneousSqMass n u+ENNReal.ofReal (1/4)*complexExchangeEnergy n u:=actualReferenceFiberAuxEnergyIntegral n hn lam 1 hlam (by norm_num) u
  have hh:∀z:UnitTorus2,actualReferenceFiberPaperEnergy n lam (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)=
    actualReferenceFiberAuxEnergy n lam 1 (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z):=by
      intro z;unfold actualReferenceFiberPaperEnergy actualReferenceFiberAuxEnergy;ring
  change (∫⁻z:UnitTorus2 in {z|physicalMomentumRadius z≤δ},ENNReal.ofReal (actualReferenceFiberPaperEnergy n lam (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)))≤_
  simp_rw [hh]
  apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
  rw [h,actualPalmHomogeneousMassExact n u hu,←ENNReal.ofReal_mul hlam]
  have he:ENNReal.ofReal ((1:ℝ)/4)=(1:ℝ≥0∞)/4:=by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num
  rw [he]
#print axioms actualBallisticZSubBound
#print axioms actualBallisticDegreeAFullBound
end
end ASEPTwoPin
