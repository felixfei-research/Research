import ASEPActualRPSymmetricStripBound
open Finset BigOperators ENNReal MeasureTheory Set Filter
namespace ASEPTwoPin
noncomputable section

theorem bandSpectrum_idempotent (δ:ℝ) (v:MomentumL2):
    bandSpectrum δ (bandSpectrum δ v)=bandSpectrum δ v:=by
  apply Lp.ext
  filter_upwards [bandSpectrum_ae δ (bandSpectrum δ v),bandSpectrum_ae δ v] with t h1 h2
  rw [h1]
  by_cases ht:t∈momentumBand δ
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht,h2,Set.indicator_of_notMem ht]

theorem actualOrbitProjection_idempotent (δ:ℝ) (u:OrbitSeq):
    actualOrbitMomentumProjection δ (actualOrbitMomentumProjection δ u)=actualOrbitMomentumProjection δ u:=by
  unfold actualOrbitMomentumProjection
  rw [momentumSpectrum_inverse,bandSpectrum_idempotent]

theorem physicalOrbitProjection (n:ℕ) (hn:0<n) (δ:ℝ)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (A:BottomDegreeCloud n):
    physicalOrbitSeq n (actualCloudMomentumProjection n hn δ f hf) (actualProjection_l2 n hn δ f hf) A=
    actualOrbitMomentumProjection δ (physicalOrbitSeq n f hf A):=by
  apply lp.ext;funext k
  change actualCloudMomentumProjection n hn δ f hf (verticalShiftCloud k A.val.val)=_
  exact actualCloudProjection_orbit n hn δ f hf A k

theorem actualCloudProjectionIdempotent (n:ℕ) (hn:0<n) (δ:ℝ)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    actualCloudMomentumProjection n hn δ (actualCloudMomentumProjection n hn δ f hf) (actualProjection_l2 n hn δ f hf)
      =actualCloudMomentumProjection n hn δ f hf:=by
  funext B;by_cases hc:B.card=n
  · let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
    let q:=degreeCoords n C
    have he:verticalShiftCloud q.2 q.1.val.val=B:=congrArg (fun C:DegreeCloud n=>C.val.val) (degreeAssemble_coords n C)
    rw [←he,actualCloudProjection_orbit,actualCloudProjection_orbit,physicalOrbitProjection,actualOrbitProjection_idempotent]
  · rw [actualProjection_homogeneous _ _ _ _ _ _ hc,actualProjection_homogeneous _ _ _ _ _ _ hc]

theorem actualStripRangeRPSkew (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hgcard:∀ B,B.card≠n→g B=0)
    (hrange:actualCloudMomentumProjection n hn δ f hf=f):
    ENNReal.ofReal (‖actualRPFormL2 f g‖^2)≤
       (24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
         complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  have h:=actualLowRPBothL2 n hn δ hd0 hd f g hf hg hgcard
  rwa [hrange] at h

#print axioms actualCloudProjectionIdempotent
#print axioms actualStripRangeRPSkew
end
end ASEPTwoPin
