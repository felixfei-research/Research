import ASEPActualPalmMarkedCompletedBracketScalingL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmMarkedTaggedKVCorrectedLimitBracketFull (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r rB:ℕ→ℕ) (u:ActualPalmArrowL2),
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
      let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g rB
      StrictMono r∧StrictMono rB∧
      (∀t,MemLp (X t) 2 μ)∧actualPalmMarkedNaturalMartingaleProperty μ X∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-‖actualPalmRawTagArrowField ρ p k+u‖^2| ∂μ) atTop (𝓝 0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p k (actualPalmMarkedKVTime n) a-
        actualPalmMarkedAxisRawMartingale p k (actualPalmMarkedKVTime n) a-M (actualPalmMarkedKVTime n) a)^2 ∂μ)) atTop (𝓝 0):=by
  obtain ⟨V,g,hg,u,hR,hMass,hDef,hU,_⟩:=actualPalmMarkedTaggedKVTerminalL2Limit ρ hρ hρ1 p hp hpos hx hy k hv
  obtain ⟨r,rB,hr,hrB,hM,hMart,hBmart,hBpath,hL,hMpath,hBL⟩:=actualPalmMarkedCompletedCorrectedBracketMartingale ρ hρ hρ1 p hp hpos k V g hg hR u hU
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  refine ⟨V,g,r,rB,u,hr,hrB,hM,hMart,hBmart,hBpath,actualPalmMarkedCompletedBracketScalingL1 ρ hρ hρ1 p hp hpos k V g hg hR u hU _ hBL,?_⟩
  let lam:=actualPalmMarkedKVMass
  let T:=actualPalmMarkedKVTime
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
    have hP:lam n*(T n:ℝ)=1:=actualPalmMarkedKVMassTimeProduct n
    calc
      _≤lam n*(2*((T n:ℝ)*‖G n-u‖^2+(∫a,R n a^2 ∂μ))):=mul_le_mul_of_nonneg_left H (actualPalmMarkedKVMassPositive n).le
      _=2*(‖G n-u‖^2+lam n*(∫a,R n a^2 ∂μ)):=by
        calc
          _=2*(lam n*(T n:ℝ)*‖G n-u‖^2+lam n*(∫a,R n a^2 ∂μ)):=by ring
          _=_:=by rw [hP,one_mul]
  change Tendsto (fun n=>lam n*(∫a,X n a^2 ∂μ)) atTop (𝓝 0)
  apply squeeze_zero (fun n=>mul_nonneg (actualPalmMarkedKVMassPositive n).le (integral_nonneg fun _=>sq_nonneg _)) hB
  have hU':Tendsto (fun n=>‖G n-u‖^2) atTop (𝓝 0):=by simpa using (hU.sub (tendsto_const_nhds (x:=u))).norm.pow 2
  have H:=actualPalmMarkedPhysicalRemainderDiffusiveLimit ρ hρ hρ1 p hp hpos k V g hg hR hMass hDef
  simpa using (hU'.add H).const_mul 2

#print axioms actualPalmMarkedTaggedKVCorrectedLimitBracketFull
end
end ASEPTwoPin
