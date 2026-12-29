import ASEPFiniteRangeActualMatchedDriftSource
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualConditionalTaggedKVSeq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (h0:Tendsto lam atTop (𝓝 0)):
    ∃u:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,
      Tendsto (fun n=>let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (lam n) (hlam n) (asepFiniteRangeDriftCloud ρ D p.rate k);
        (((Real.sqrt (lam n):ℂ) • a.1.1),asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive a)) atTop (𝓝 (0,u)):=by
  let hD':∀z∈D.image (fun z=>-z),z≠0:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact neg_ne_zero.mpr (hD w hw)
  let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
  let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
  let r:=asepFiniteRangeCushionRateData D hU d
  let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
  let q:=fun i=>c.rate (asepFiniteRangeDirection i)
  obtain ⟨hq,hqpos,hx,hy⟩:=asepFiniteRangeMatchedRateAxesPositive D hU p.rate M hM
  have hEq: (actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D c.rate).topologicalClosure:=
    (asepFiniteRangeMatchedRateGraph ρ D hU p.rate M hM).le
  have hvq:∃i,actualPalmTaggedVelocity q i≠0:=by
    obtain ⟨i,hi⟩:=hv
    refine ⟨i,?_⟩
    rw [asepFiniteRangeNearestVelocityExact]
    exact hi ∘ (by
      intro h
      simpa [c,asepFiniteRangeMatchedRateData,asepMatchedNearestRateMean] using h)
  obtain ⟨w,hw⟩:=asepFiniteRangeNearestTaggedOrdinaryKV ρ hρ hρ1 c.rate q D c.nonneg (fun i=>(hq i).le) hD c.positive hqpos hx hy hEq k hvq lam hlam h0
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
  obtain ⟨A₀,_,hmass,hlim⟩:=asepFiniteRangeActualConditionalAnalyticKV ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector lam hlam h0
  exact asepFiniteRangeActualOrdinaryTransferKVSeq ρ hρ hρ1 D hD p.rate t.rate r.rate c.rate p.nonneg t.nonneg r.nonneg c.nonneg
    p.positive t.positive r.positive c.positive hD' t.reflectedPositive r.reflectedPositive S.toContinuousLinearMap hS B hB
      p.reflectedPositive c.reflectedPositive hRate lam hlam _ _ b hb w hw A₀ hmass hlim

#print axioms asepFiniteRangeActualConditionalTaggedKVSeq
end
end ASEPTwoPin
