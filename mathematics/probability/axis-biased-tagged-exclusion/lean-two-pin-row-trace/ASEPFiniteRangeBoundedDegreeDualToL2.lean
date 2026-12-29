import ASEPFiniteRangeCloudEnergyDualAdditiveMaximal
import ASEPFiniteRangeConstructedFiniteDegreeGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeDegreeGraphEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeDegreeGraph ρ D p m).topologicalClosure):
    actualPalmGraphEnergy a≤(26*((m+1:ℕ):ℝ)*(∑j∈D,|p j|))*‖a.1‖^2:=by
  have H:=asepFiniteRangeDegreeGraphNormBound ρ hρ hρ1 D hD p hp hpos m a ha
  unfold actualPalmGraphEnergy
  have h1:-(inner ℂ a.1 a.2).re≤‖inner ℂ a.1 a.2‖:=by
    simpa only [inner_neg_right,norm_neg,Complex.neg_re] using Complex.re_le_norm (-(inner ℂ a.1 a.2))
  apply (h1.trans (norm_inner_le_norm _ _)).trans
  calc
    _≤‖a.1‖*((26*((m+1:ℕ):ℝ)*(∑j∈D,|p j|))*‖a.1‖):=mul_le_mul_of_nonneg_left H (norm_nonneg _)
    _=_:=by ring

theorem asepFiniteRangeBoundedDegreeDualToL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f)
    (b:ASEPFiniteRangeArrowL2 D)
    (hb:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ f g.1=
      inner ℂ b (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)):
    ‖f‖≤Real.sqrt (2*(26*((m+1:ℕ):ℝ)*(∑j∈D,|p j|)))*‖b‖:=by
  let K:=actualPalmDegreeAtMostSubmodule m
  let u:K:=⟨f,(actualPalmDegreeAtMostSubmoduleMem m f).2 hf⟩
  let v:=asepFiniteRangeFiniteDegreeGeneratorCLM ρ hρ hρ1 D hD p hp hpos m K (fun g=>(actualPalmDegreeAtMostSubmoduleMem m g.1).1 g.2) u
  have hv:=asepFiniteRangeFiniteDegreeGeneratorCLMGraph ρ hρ hρ1 D hD p hp hpos m K (fun g=>(actualPalmDegreeAtMostSubmoduleMem m g.1).1 g.2) u
  let a:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨(u.1,v),asepFiniteRangeDegreeGraphClosedSubset ρ D p m hv⟩
  have hE:=asepFiniteRangeDegreeGraphEnergyBound ρ hρ hρ1 D hD p hp hpos m a.1 hv
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  have hG:‖G a‖^2=2*actualPalmGraphEnergy a.1:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos a.1 a.2
  have hpair:=asepFiniteRangeActualEnergyDualGraphExtension ρ hρ hρ1 D hD p hp hpos f b hb a
  change inner ℂ f f=inner ℂ b (G a) at hpair
  let c:=2*(26*((m+1:ℕ):ℝ)*(∑j∈D,|p j|))
  have hc:0≤c:=by unfold c; positivity
  have hGrad:‖G a‖≤Real.sqrt c*‖f‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hc,hG]
    change _≤c*‖f‖^2
    unfold c
    change actualPalmGraphEnergy a.1≤_ at hE
    nlinarith only [hE]
  have hN:‖f‖^2≤‖b‖*‖G a‖:=by
    have h:=congrArg norm hpair
    rw [inner_self_eq_norm_sq_to_K] at h
    rw [norm_pow] at h
    change ‖((‖f‖:ℝ):ℂ)‖^2=_ at h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
    exact h.le.trans (norm_inner_le_norm _ _)
  by_cases hzero:‖f‖=0
  · rw [hzero]; positivity
  have hposf:0<‖f‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have H:=hN.trans (mul_le_mul_of_nonneg_left hGrad (norm_nonneg _))
  change ‖f‖≤Real.sqrt c*‖b‖
  apply (le_of_mul_le_mul_right _ hposf)
  nlinarith only [H]

#print axioms asepFiniteRangeDegreeGraphEnergyBound
#print axioms asepFiniteRangeBoundedDegreeDualToL2
end
end ASEPTwoPin
