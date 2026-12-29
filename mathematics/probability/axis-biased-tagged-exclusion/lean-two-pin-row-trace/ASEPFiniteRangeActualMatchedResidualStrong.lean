import ASEPFiniteRangeActualMatchedDriftSource
import ASEPFiniteRangePhysicalReferenceResidualStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualMatchedResidualStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p.rate k|/2<M) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2)
    :
    let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
    let q:=fun i=>c.rate (asepFiniteRangeDirection i)
    let a:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p.rate p.nonneg p.positive q k n
    let f:=fun n=>asepFiniteRangeDriftCloud ρ D p.rate k+(a n).1.2-(actualPalmCorrectorGridMass n:ℂ) • (a n).1.1
    ∃u:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,∃v:GlobalCloudL2,
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (a n)) atTop (𝓝 u)∧
      Tendsto f atTop (𝓝 v)∧
      (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ v g.1‖≤C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p g‖)∧
      ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
        ‖inner ℂ (f n-v) g.1‖≤ε*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p g‖:=by
  let hD':∀z∈D.image (fun z=>-z),z≠0:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact neg_ne_zero.mpr (hD w hw)
  let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
  let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
  let r:=asepFiniteRangeCushionRateData D hU d
  let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
  let q:=fun i=>c.rate (asepFiniteRangeDirection i)
  obtain ⟨hq,hqpos,hx,hy⟩:=asepFiniteRangeMatchedRateAxesPositive D hU p.rate M hM
  have hvq:∃i,actualPalmTaggedVelocity q i≠0:=by
    obtain ⟨i,hi⟩:=hv
    refine ⟨i,?_⟩
    rw [asepFiniteRangeNearestVelocityExact]
    exact hi ∘ (by
      intro h
      simpa [c,asepFiniteRangeMatchedRateData,asepMatchedNearestRateMean] using h)
  obtain ⟨b,hb⟩:=asepFiniteRangeActualMatchedDriftSource ρ hρ hρ1 D hD hU p M hM K (by linarith) (fun f=>(hform f).2) k
  obtain ⟨S,hS⟩:=asepFiniteRangeTrueEnergyEquiv ρ hρ hρ1 D D hD hD c.rate p.rate c.nonneg p.nonneg c.positive p.positive K K (by linarith) (by linarith) (fun f=>(hform f).1) (fun f=>(hform f).2)
  have hsect:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        (C*K^2)*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p v‖:=by
    intro u v
    have H(f:asepFiniteRangeCommonCylinderCore):‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c f‖≤K*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p f‖:=by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,asepFiniteRangeRateCoreGradientEnergy,asepFiniteRangeRateCoreGradientEnergy]
      nlinarith only [(hform f).2]
    apply (hsector u v).trans
    calc
      _≤C*(K*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p u‖)*(K*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p v‖):=
        mul_le_mul (mul_le_mul_of_nonneg_left (H u) hC) (H v) (norm_nonneg _) (by positivity)
      _=_:=by ring
  obtain ⟨B,hB⟩:=asepFiniteRangeActualSectorDifferenceFactor ρ hρ hρ1 D hD p.rate t.rate r.rate p.nonneg t.nonneg r.nonneg
    p.positive t.positive r.positive (C*K^2) (by positivity) hsect
  have hRate:p.rate=fun z=>c.rate z+(t.rate z-r.rate z):=by
    funext z
    have h:=(asepFiniteRangeActualMeanNeutralRateData D hU hSym p.rate p.nonneg M hM).2.2 z
    change p.rate z-c.rate z=t.rate z-r.rate z at h
    linarith
  have hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c g‖≤K*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p g‖:=by
    intro g
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,asepFiniteRangeRateCoreGradientEnergy,asepFiniteRangeRateCoreGradientEnergy]
    nlinarith only [(hform g).2]
  exact asepFiniteRangePhysicalReferenceResidualStrong ρ hρ hρ1 D hD p.rate t.rate r.rate c.rate p.nonneg t.nonneg r.nonneg c.nonneg
    p.positive t.positive r.positive c.positive hD' t.reflectedPositive r.reflectedPositive p.reflectedPositive c.reflectedPositive
    S.toContinuousLinearMap hS B hB hRate q (fun i=>(hq i).le) hqpos hx hy
    (asepFiniteRangeMatchedRateGraph ρ D hU p.rate M hM).symm K (by linarith) hcomp k hvq b hb

#print axioms asepFiniteRangeActualMatchedResidualStrong
end
end ASEPTwoPin
