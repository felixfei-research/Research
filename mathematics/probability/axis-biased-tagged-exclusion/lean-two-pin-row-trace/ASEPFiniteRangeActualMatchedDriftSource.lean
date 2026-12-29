import ASEPFiniteRangeActualOrdinaryTransferKVSeq
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeNearestVelocityExact (p:Site→ℝ) (k:Fin 2):
    actualPalmTaggedVelocity (fun i=>p (asepFiniteRangeDirection i)) k=
      asepFiniteRangeRateMean asepFiniteRangeUnitSupport p k:=by
  unfold actualPalmTaggedVelocity asepFiniteRangeRateMean asepFiniteRangeUnitSupport
  rw [Finset.sum_image (fun a _ b _ h=>asepFiniteRangeDirectionInjective h)]
  rfl

theorem asepFiniteRangeActualMatchedDriftSource (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D) (p:ASEPFiniteRangePositiveRate D)
    (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p.rate k|/2<M) (K:ℝ) (hK:0≤K)
    (hcomp:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (k:Fin 2):
    let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
    let q:=fun i=>c.rate (asepFiniteRangeDirection i)
    ∃b:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,
      ∀g:asepFiniteRangeCommonCylinderCore,
        inner ℂ (asepFiniteRangeDriftCloud ρ D p.rate k-actualPalmTaggedDriftCloud ρ q k) g.1=
          inner ℂ b.1 (asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p g):=by
  intro c q
  obtain ⟨hq,hqpos,hx,hy⟩:=asepFiniteRangeMatchedRateAxesPositive D hU p.rate M hM
  obtain ⟨C,hC,H⟩:=asepFiniteRangeMatchedDriftDifferenceTrueDual ρ hρ hρ1 q (fun i=>(hq i).le) hqpos hx hy D hU p.rate M k
  have hF:asepFiniteRangeDriftCloud ρ D (fun z=>p.rate z-asepMatchedNearestRate (asepFiniteRangeRateMean D p.rate) M z) k=
    asepFiniteRangeDriftCloud ρ D p.rate k-actualPalmTaggedDriftCloud ρ q k:=by
    rw [asepFiniteRangeDriftCloudRateSub,←asepFiniteRangeDriftCloudEnlarge ρ _ _ hU _
      (fun z _ h=>asepMatchedNearestRateSupport _ _ z h),asepFiniteRangeDriftCloudNearest]
    rfl
  apply asepFiniteRangeActualNearestSourceDual ρ hρ hρ1 D hD p.rate c.rate p.nonneg c.nonneg p.positive c.positive q
    (asepFiniteRangeMatchedRateGraph ρ D hU p.rate M hM).symm.le K C hK hC
  · intro f
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    change ‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c f‖^2≤(K*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p f‖)^2
    rw [mul_pow,asepFiniteRangeRateCoreGradientEnergy,asepFiniteRangeRateCoreGradientEnergy]
    nlinarith only [hcomp f]
  · intro a ha
    rw [←hF]
    exact H a ha

#print axioms asepFiniteRangeNearestVelocityExact
#print axioms asepFiniteRangeActualMatchedDriftSource
end
end ASEPTwoPin
