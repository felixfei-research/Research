import ASEPFiniteRangeMarkedPhysicalRemainderDiffusiveLimit
import ASEPActualPalmMarkedPhysicalFixedTimeApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedPhysicalCylinderRemainderL2 (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (T:NNReal):
    MemLp (asepFiniteRangeMarkedPhysicalCylinderRemainder D lam ρ p k V g T) 2 μ:=by
  unfold asepFiniteRangeMarkedPhysicalCylinderRemainder
  exact ((((asepFiniteRangeMarkedSupIntegratedL2 D μ _ 0 T).const_mul lam).add (asepFiniteRangeMarkedCylinderEndpointL2 D μ _ 0)).sub
    (asepFiniteRangeMarkedCylinderEndpointL2 D μ _ T)).sub (asepFiniteRangeMarkedSupIntegratedL2 D μ _ 0 T)

theorem asepFiniteRangeActualMarkedPhysicalFixedTimeApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (u:(ASEPFiniteRangeArrowL2 D)),
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
      (∀t,∃hG:MemLp (M t) 2 μ,
        ‖asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2)∧
      (∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
        (∫a in B,M t a ∂μ)=∫a in B,M s a ∂μ)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k (actualPalmMarkedKVTime n) a-
        asepFiniteRangeMarkedAxisRawMartingale D p.rate k (actualPalmMarkedKVTime n) a-M (actualPalmMarkedKVTime n) a)^2 ∂μ)) atTop (𝓝 0):=by
  obtain ⟨V,g,hg,u,r,hr,hR,hMass,hDef,hGrad,hMeas,hAd,hL,hM,hA⟩:=asepFiniteRangeActualMarkedTaggedKVActualMartingalePath ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  refine ⟨V,g,r,u,fun t=>?_,hM,?_⟩
  · obtain ⟨hG,_,_,hE⟩:=hL t
    exact ⟨hG,hE⟩
  let lam:=actualPalmMarkedKVMass
  let T:=actualPalmMarkedKVTime
  let R:=fun n=>asepFiniteRangeMarkedPhysicalCylinderRemainder D (lam n) ρ p.rate k (V n) (g n) (T n)
  let G:=fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
  let X:=fun n a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k (T n) a-asepFiniteRangeMarkedAxisRawMartingale D p.rate k (T n) a-M (T n) a
  have hB (n:ℕ):lam n*(∫a,(X n a)^2 ∂μ)≤2*(‖G n-u‖^2+lam n*(∫a,(R n a)^2 ∂μ)):=by
    obtain ⟨hG,hLim,_,_⟩:=hL (T n)
    let f:=fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) (T n) a-M (T n) a
    have hf:MemLp f 2 μ:=(asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) (T n)).sub hG
    have hRlp:MemLp (R n) 2 μ:=asepFiniteRangeMarkedPhysicalCylinderRemainderL2 D μ (lam n) ρ p.rate k (V n) (g n) (T n)
    have H:=actualPalmL2TwoTermSquareBound μ f (R n) hf hRlp
    have hD:=asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p.rate p.nonneg p.positive V g hg hR u hGrad (T n) (M (T n)) hG hLim n
    change (∫a,(f a)^2 ∂μ)=(T n:ℝ)*‖G n-u‖^2 at hD
    have he:X n=ᵐ[μ] fun a=>f a+R n a:=by
      filter_upwards [asepFiniteRangeMarkedPhysicalDisplacementCylinderRemainderAE D (lam n) ρ hρ hρ1 p.rate p.nonneg p.positive k (V n) (g n) (hg n)] with a ha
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
  have hU':Tendsto (fun n=>‖G n-u‖^2) atTop (𝓝 0):=by simpa using (hGrad.sub (tendsto_const_nhds (x:=u))).norm.pow 2
  have H:=asepFiniteRangeMarkedPhysicalRemainderDiffusiveLimit D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR hMass hDef
  simpa using (hU'.add H).const_mul 2

#print axioms asepFiniteRangeMarkedPhysicalCylinderRemainderL2
#print axioms asepFiniteRangeActualMarkedPhysicalFixedTimeApproximation
end
end ASEPTwoPin
