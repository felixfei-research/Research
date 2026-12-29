import ASEPFiniteRangeCoreGeneratorDirectionalSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMatchedSectorClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D) (hSym:∀z,-z∈D↔z∈D)
    (p:ASEPFiniteRangePositiveRate D) (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p.rate k|/2<R0):
    let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
    let d:=asepFiniteRangeMatchedDifference D hU p.rate R0 hR0
    let r:=asepFiniteRangeCushionRateData D hU d
    let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg R0 hR0)
    ∃C:ℝ,0≤C∧∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-
        asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
      C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖:=by
  intro c d r t
  have H:=asepFiniteRangeActualMeanNeutralRateData D hU hSym p.rate p.nonneg R0 hR0
  dsimp only at H
  have h0(k:Fin 2):asepFiniteRangeRateMean D t.rate k-asepFiniteRangeRateMean D r.rate k=0:=by
    have H0:=H.2.1 k
    change asepFiniteRangeRateMean D r.rate k=0∧asepFiniteRangeRateMean D t.rate k=0 at H0
    rw [H0.1,H0.2,sub_self]
  have hx:∑a∈D,(t.rate a-r.rate a)*(a.1:ℝ)=0:=by
    have H0:=h0 0
    unfold asepFiniteRangeRateMean at H0
    simp [actualPalmSiteAxis] at H0
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    exact H0
  have hy:∑a∈D,(t.rate a-r.rate a)*(a.2:ℝ)=0:=by
    have H0:=h0 1
    unfold asepFiniteRangeRateMean at H0
    simp [actualPalmSiteAxis] at H0
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    exact H0
  exact asepFiniteRangeActualNeutralGeneratorDifferenceSector ρ hρ hρ1 D D hD hD c t r
    (asepFiniteRangeMatchedRateGenerates D hU p.rate R0 hR0) hx hy

theorem asepFiniteRangeCarrierMatchedSectorClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean S p k|/2<R0):
    let D:=asepFiniteRangeSymmetricCarrier S
    let hD:=asepFiniteRangeCarrierNonzero S hS
    let hU:=asepFiniteRangeCarrierUnit S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let c:=asepFiniteRangeMatchedRateData D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
    let d:=asepFiniteRangeMatchedDifference D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
    let r:=asepFiniteRangeCushionRateData D hU d
    let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU q.rate q.nonneg R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k))
    ∃C:ℝ,0≤C∧∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
      C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖:=by
  intro D hD hU q c d r t
  have hR:∀k,|asepFiniteRangeRateMean D q.rate k|/2<R0:=by
    intro k;rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k
  exact asepFiniteRangeMatchedSectorClosed ρ hρ hρ1 D hD hU (asepFiniteRangeCarrierSymmetric S) q R0 hR

#print axioms asepFiniteRangeMatchedSectorClosed
#print axioms asepFiniteRangeCarrierMatchedSectorClosed
end
end ASEPTwoPin
