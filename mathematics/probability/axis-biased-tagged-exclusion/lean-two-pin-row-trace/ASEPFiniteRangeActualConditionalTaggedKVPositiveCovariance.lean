import ASEPFiniteRangeActualConditionalTaggedKVOneSided
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualConditionalTaggedKVPositiveCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0)
    (i j:{z:Site // z∈D}) (hi:0<p.rate i.val) (hj:0<p.rate j.val)
    (hd:i.val.1*j.val.2-i.val.2*j.val.1≠0):
    ∃u:Fin 2→asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,
      (∀k,Tendsto (fun lam=>asepFiniteRangeRateOrdinaryResolventAllMass ρ hρ hρ1 D hD p lam
        (asepFiniteRangeDriftCloud ρ D p.rate k)) (nhdsWithin 0 (Ioi 0)) (𝓝 (0,u k)))∧
      ∀a b:ℝ,a≠0∨b≠0→
        let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+(u 0).1
        let V:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+(u 1).1
        0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2:=by
  choose u hu using fun k=>asepFiniteRangeActualConditionalTaggedKVOneSided ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  refine ⟨u,hu,?_⟩
  intro a b hab
  let s(n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hs:∀n,0<s n:=by intro n;unfold s;positivity
  have hs0:Tendsto s atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hsT:Tendsto s atTop (nhdsWithin 0 (Ioi 0)):=tendsto_nhdsWithin_iff.mpr ⟨hs0,Eventually.of_forall hs⟩
  let f(k:Fin 2)(n:ℕ):=(asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (s n) (hs n)) (asepFiniteRangeDriftCloud ρ D p.rate k)
  have H(k:Fin 2):Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (f k n)) atTop (𝓝 (u k).1):=by
    have h: Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (f k n)) atTop (𝓝 (u k)):=by
      have H':= (continuous_snd.tendsto (0,u k)).comp ((hu k).comp hsT)
      apply H'.congr'
      exact Eventually.of_forall fun n=>by simp [Function.comp_def,asepFiniteRangeRateOrdinaryResolventAllMass,hs n,f]
    exact (continuous_subtype_val.tendsto (u k)).comp h
  exact asepFiniteRangeCovariancePositiveSpanning ρ hρ hρ1 D hD p.rate p.nonneg p.positive (f 0) (f 1) (u 0).1 (u 1).1 (H 0) (H 1) i j hi hj hd a b hab

#print axioms asepFiniteRangeActualConditionalTaggedKVPositiveCovariance
end
end ASEPTwoPin
