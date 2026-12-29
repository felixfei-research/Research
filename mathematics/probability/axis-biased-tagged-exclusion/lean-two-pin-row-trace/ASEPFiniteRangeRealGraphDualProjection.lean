import ASEPFiniteRangeBoundedDegreeDualToL2
import ASEPActualPalmGraphRealDualProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeRealGraphEnergyLE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    actualPalmGraphEnergy (actualPalmRealGraphPair q)≤actualPalmGraphEnergy q:=by
  let r:=actualPalmRealGraphPair q
  have hr:=asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos q hq
  have hNon:0≤actualPalmGraphEnergy (q-r):=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos _ (Submodule.sub_mem _ hq hr))
  have h1:(inner ℂ q.1 r.2).re=(inner ℂ r.1 r.2).re:=by
    change (inner ℂ q.1 (actualPalmRealLp q.2)).re=(inner ℂ (actualPalmRealLp q.1) (actualPalmRealLp q.2)).re
    rw [actualPalmRealLpInnerReal,actualPalmRealLpInnerReal,actualPalmRealLpIdempotent]
  have h2:(inner ℂ r.1 q.2).re=(inner ℂ r.1 r.2).re:=by
    change (inner ℂ (actualPalmRealLp q.1) q.2).re=(inner ℂ (actualPalmRealLp q.1) (actualPalmRealLp q.2)).re
    rw [actualPalmRealLpInnerReal,actualPalmRealLpIdempotent]
  unfold actualPalmGraphEnergy at hNon ⊢
  change 0≤-(inner ℂ (q.1-r.1) (q.2-r.2)).re at hNon
  rw [inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,Complex.sub_re,h1,h2] at hNon
  linarith

theorem asepFiniteRangeRealGraphDualBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ‖inner ℂ a.1 (actualPalmRealLp f)‖^2≤(2*C^2)*actualPalmGraphEnergy a:=by
  have H (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
      (inner ℂ q.1 (actualPalmRealLp f)).re^2≤C^2*actualPalmGraphEnergy q:=by
    rw [actualPalmRealLpInnerReal]
    have he:=asepFiniteRangeRealGraphEnergyLE D hD ρ hρ hρ1 p hp hpos q hq
    have hd:=hC (actualPalmRealGraphPair q) (asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos q hq)
    change ‖inner ℂ (actualPalmRealLp q.1) f‖^2≤C^2*actualPalmGraphEnergy (actualPalmRealGraphPair q) at hd
    have hR:=Complex.abs_re_le_norm (inner ℂ (actualPalmRealLp q.1) f)
    have hh:((inner ℂ (actualPalmRealLp q.1) f).re)^2≤‖inner ℂ (actualPalmRealLp q.1) f‖^2:=by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hR
    exact hh.trans (hd.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  have hr:=H a ha
  have hi:=H (Complex.I • a) (Submodule.smul_mem _ _ ha)
  have hE:actualPalmGraphEnergy (Complex.I • a)=actualPalmGraphEnergy a:=by
    unfold actualPalmGraphEnergy
    change -(inner ℂ (Complex.I • a.1) (Complex.I • a.2)).re=_
    rw [inner_smul_left,inner_smul_right]
    simp [Complex.mul_re,Complex.mul_im]
  rw [hE] at hi
  change (inner ℂ (Complex.I • a.1) (actualPalmRealLp f)).re^2≤_ at hi
  rw [inner_smul_left] at hi
  simp [Complex.mul_re] at hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith

#print axioms asepFiniteRangeRealGraphEnergyLE
#print axioms asepFiniteRangeRealGraphDualBound
end
end ASEPTwoPin
