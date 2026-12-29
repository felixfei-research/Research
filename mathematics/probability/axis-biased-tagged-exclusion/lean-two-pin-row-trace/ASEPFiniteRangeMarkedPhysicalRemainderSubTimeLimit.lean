import ASEPFiniteRangeMarkedPhysicalRemainderDiffusiveLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedPhysicalRemainderSubTimeLimit (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (τ:ℕ→NNReal) (hτ:∀n,τ n≤actualPalmMarkedKVTime n):
    Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(asepFiniteRangeMarkedPhysicalCylinderRemainder D
      (actualPalmMarkedKVMass n) ρ p k (V n) (g n) (τ n) a)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let lam:=actualPalmMarkedKVMass
  let T:=τ
  let q:=fun n=>actualPalmCylinderLp (V n) (g n) (hg n)
  let e:=fun n=>(lam n:ℂ)•q n-asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k
  let R:=fun n=>∫a,(asepFiniteRangeMarkedPhysicalCylinderRemainder D (lam n) ρ p k (V n) (g n) (T n) a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have hBound (n:ℕ):lam n*R n≤4*(3*(lam n*‖q n‖^2)+(1+lam n)^2*(lam n)^3):=by
    have hp':0<lam n:=actualPalmMarkedKVMassPositive n
    have h:=asepFiniteRangeMarkedPhysicalRemainderEnergyBound D hD (lam n) ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) (T n)
    change R n≤4*((lam n)^2*(T n:ℝ)^2*‖q n‖^2+2*‖q n‖^2+(T n:ℝ)^2*‖e n‖^2) at h
    have hP:lam n*(T n:ℝ)≤1:=by
      rw [←actualPalmMarkedKVMassTimeProduct n]
      apply mul_le_mul_of_nonneg_left _ hp'.le
      exact_mod_cast hτ n
    have hS: (lam n)^2*(T n:ℝ)^2≤1:=by
      rw [←mul_pow]
      simpa using (sq_le_sq₀ (mul_nonneg hp'.le (T n).2) zero_le_one).mpr hP
    have he:‖e n‖^2≤((1+lam n)*(lam n)^2)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hDef n)
    have he':lam n*((T n:ℝ)^2*‖e n‖^2)≤(1+lam n)^2*(lam n)^3:=by
      calc
        _≤lam n*((T n:ℝ)^2*((1+lam n)*(lam n)^2)^2):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hp'.le
        _=(1+lam n)^2*(lam n)^3*((lam n)^2*(T n:ℝ)^2):=by ring
        _≤_:=by simpa using (mul_le_mul_of_nonneg_left hS (by positivity:0≤(1+lam n)^2*(lam n)^3))
    have h1:(lam n)^2*(T n:ℝ)^2*‖q n‖^2≤‖q n‖^2:=by
      simpa using mul_le_mul_of_nonneg_right hS (sq_nonneg ‖q n‖)
    nlinarith [mul_le_mul_of_nonneg_left h hp'.le,mul_le_mul_of_nonneg_left h1 hp'.le]
  change Tendsto (fun n=>lam n*R n) atTop (𝓝 0)
  apply squeeze_zero (fun n=>mul_nonneg (actualPalmMarkedKVMassPositive n).le (integral_nonneg fun _=>sq_nonneg _)) hBound
  have h0:Tendsto lam atTop (𝓝 0):=actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds
  have h1:Tendsto (fun n=>(1+lam n)^2*(lam n)^3) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:= (1:ℝ))).add h0).pow 2 |>.mul (h0.pow 3)
  simpa using ((hMass.const_mul 3).add h1).const_mul 4

#print axioms asepFiniteRangeMarkedPhysicalRemainderSubTimeLimit
end
end ASEPTwoPin
