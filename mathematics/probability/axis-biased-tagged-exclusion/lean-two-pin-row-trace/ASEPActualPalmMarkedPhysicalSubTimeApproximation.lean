import ASEPActualPalmMarkedPhysicalFixedTimeApproximation
import ASEPActualPalmMarkedPhysicalRemainderSubTimeLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedPhysicalSubTimeApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:ActualPalmArrowL2) (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)-actualPalmTaggedDriftCloud ρ p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hL:∀t,∃hG:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (τ:ℕ→NNReal) (hτ:∀n,τ n≤actualPalmMarkedKVTime n):
    Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p k (τ n) a-
      actualPalmMarkedAxisRawMartingale p k (τ n) a-M (τ n) a)^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let lam:=actualPalmMarkedKVMass
  let T:=τ
  let R:=fun n=>actualPalmMarkedPhysicalCylinderRemainder (lam n) ρ p k (V n) (g n) (T n)
  let G:=fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))
  let X:=fun n a=>actualPalmMarkedCenteredAxisDisplacement ρ p k (T n) a-actualPalmMarkedAxisRawMartingale p k (T n) a-M (T n) a
  have hB (n:ℕ):lam n*(∫a,(X n a)^2 ∂μ)≤2*(‖G n-u‖^2+lam n*(∫a,(R n a)^2 ∂μ)):=by
    obtain ⟨hG,hLim⟩:=hL (T n)
    let f:=fun a=>actualPalmMarkedEnvMartingale ρ p (V n) (g n) (T n) a-M (T n) a
    have hf:MemLp f 2 μ:=(actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) (T n)).sub hG
    have hRlp:MemLp (R n) 2 μ:=actualPalmMarkedPhysicalCylinderRemainderL2 μ (lam n) ρ p k (V n) (g n) (T n)
    have H:=actualPalmL2TwoTermSquareBound μ f (R n) hf hRlp
    have hD:=actualPalmMarkedPhysicalMartingaleLimitDistance ρ hρ hρ1 p hp hpos V g hg hR u hU (T n) (M (T n)) hG hLim n
    change (∫a,(f a)^2 ∂μ)=(T n:ℝ)*‖G n-u‖^2 at hD
    have he:X n=ᵐ[μ] fun a=>f a+R n a:=by
      filter_upwards [actualPalmMarkedPhysicalDisplacementCylinderRemainderAE (lam n) ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n)] with a ha
      unfold X f R
      rw [ha (T n)]
      ring
    have he' : (∫a,X n a^2 ∂μ)=(∫a,(f a+R n a)^2 ∂μ):=integral_congr_ae (he.fun_comp (fun x:ℝ=>x^2))
    rw [he']
    rw [hD] at H
    have hP:lam n*(T n:ℝ)≤1:=by
      rw [←actualPalmMarkedKVMassTimeProduct n]
      apply mul_le_mul_of_nonneg_left _ (actualPalmMarkedKVMassPositive n).le
      exact_mod_cast hτ n
    calc
      _≤lam n*(2*((T n:ℝ)*‖G n-u‖^2+(∫a,R n a^2 ∂μ))):=mul_le_mul_of_nonneg_left H (actualPalmMarkedKVMassPositive n).le
      _≤2*(‖G n-u‖^2+lam n*(∫a,R n a^2 ∂μ)):=by
        calc
          _=2*(lam n*(T n:ℝ)*‖G n-u‖^2+lam n*(∫a,R n a^2 ∂μ)):=by ring
          _≤_:=by linarith [mul_le_mul_of_nonneg_right hP (sq_nonneg ‖G n-u‖)]
  change Tendsto (fun n=>lam n*(∫a,X n a^2 ∂μ)) atTop (𝓝 0)
  apply squeeze_zero (fun n=>mul_nonneg (actualPalmMarkedKVMassPositive n).le (integral_nonneg fun _=>sq_nonneg _)) hB
  have hU':Tendsto (fun n=>‖G n-u‖^2) atTop (𝓝 0):=by simpa using (hU.sub (tendsto_const_nhds (x:=u))).norm.pow 2
  have H:=actualPalmMarkedPhysicalRemainderSubTimeLimit ρ hρ hρ1 p hp hpos k V g hg hR hMass hDef τ hτ
  simpa using (hU'.add H).const_mul 2

#print axioms actualPalmMarkedPhysicalSubTimeApproximation
end
end ASEPTwoPin
