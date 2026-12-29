import ASEPFiniteRangeMarkedPhysicalFixedTimeApproximation
import ASEPFiniteRangeMarkedPhysicalRemainderSubTimeLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedPhysicalSubTimeApproximation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:(ASEPFiniteRangeArrowL2 D)) (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hL:∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (τ:ℕ→NNReal) (hτ:∀n,τ n≤actualPalmMarkedKVTime n):
    Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k (τ n) a-
      asepFiniteRangeMarkedAxisRawMartingale D p k (τ n) a-M (τ n) a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let lam:=actualPalmMarkedKVMass
  let T:=τ
  let R:=fun n=>asepFiniteRangeMarkedPhysicalCylinderRemainder D (lam n) ρ p k (V n) (g n) (T n)
  let G:=fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))
  let X:=fun n a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k (T n) a-asepFiniteRangeMarkedAxisRawMartingale D p k (T n) a-M (T n) a
  have hB (n:ℕ):lam n*(∫a,(X n a)^2 ∂μ)≤2*(‖G n-u‖^2+lam n*(∫a,(R n a)^2 ∂μ)):=by
    obtain ⟨hG,hLim⟩:=hL (T n)
    let f:=fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n) (T n) a-M (T n) a
    have hf:MemLp f 2 μ:=(asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V n) (g n) (T n)).sub hG
    have hRlp:MemLp (R n) 2 μ:=asepFiniteRangeMarkedPhysicalCylinderRemainderL2 D μ (lam n) ρ p k (V n) (g n) (T n)
    have H:=actualPalmL2TwoTermSquareBound μ f (R n) hf hRlp
    have hD:=asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p hp hpos V g hg hR u hU (T n) (M (T n)) hG hLim n
    change (∫a,(f a)^2 ∂μ)=(T n:ℝ)*‖G n-u‖^2 at hD
    have he:X n=ᵐ[μ] fun a=>f a+R n a:=by
      filter_upwards [asepFiniteRangeMarkedPhysicalDisplacementCylinderRemainderAE D (lam n) ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n)] with a ha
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
  have H:=asepFiniteRangeMarkedPhysicalRemainderSubTimeLimit D hD ρ hρ hρ1 p hp hpos k V g hg hR hMass hDef τ hτ
  simpa using (hU'.add H).const_mul 2

#print axioms asepFiniteRangeMarkedPhysicalSubTimeApproximation
end
end ASEPTwoPin
