import ASEPActualPalmCloudEnergyDualAdditiveMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmRealLpIdempotent (f:GlobalCloudL2):
    actualPalmRealLp (actualPalmRealLp f)=actualPalmRealLp f:=by
  apply lp.ext;funext B
  change actualPalmRealCoeffMap (actualPalmRealCoeffMap (f B))=actualPalmRealCoeffMap (f B)
  simp [actualPalmRealCoeffMap]

theorem actualPalmRealLpInnerReal (a b:GlobalCloudL2):
    (inner ℂ a (actualPalmRealLp b)).re=(inner ℂ (actualPalmRealLp a) b).re:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  change Complex.reCLM (∑' B:Finset Site,inner ℂ (a B) (actualPalmRealLp b B))=Complex.reCLM (∑' B:Finset Site,inner ℂ (actualPalmRealLp a B) (b B))
  rw [Complex.reCLM.map_tsum (lp.summable_inner a (actualPalmRealLp b)),Complex.reCLM.map_tsum (lp.summable_inner (actualPalmRealLp a) b)]
  apply tsum_congr
  intro B
  change (inner ℂ (a B) (actualPalmRealCoeffMap (b B))).re=
    (inner ℂ (actualPalmRealCoeffMap (a B)) (b B)).re
  simp [RCLike.inner_apply,actualPalmRealCoeffMap,Complex.mul_re,Complex.conj_re,Complex.conj_im]

theorem actualPalmRealGraphDualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖inner ℂ a.1 (actualPalmRealLp f)‖^2≤(2*C^2)*actualPalmGraphEnergy a:=by
  have H (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
      (inner ℂ q.1 (actualPalmRealLp f)).re^2≤C^2*actualPalmGraphEnergy q:=by
    rw [actualPalmRealLpInnerReal]
    have he:=actualPalmRealGraphEnergyLE ρ hρ hρ1 p hp hpos q hq
    have hd:=hC (actualPalmRealGraphPair q) (actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos q hq)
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
#print axioms actualPalmRealLpIdempotent
#print axioms actualPalmRealLpInnerReal
#print axioms actualPalmRealGraphDualBound
end
end ASEPTwoPin
