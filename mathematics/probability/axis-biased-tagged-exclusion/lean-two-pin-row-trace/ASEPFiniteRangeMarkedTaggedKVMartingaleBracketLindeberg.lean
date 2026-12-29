import ASEPFiniteRangeMarkedCorrectedJumpLindeberg
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualMarkedTaggedKVMartingaleBracketLindeberg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r rB:ℕ→ℕ) (u:(ASEPFiniteRangeArrowL2 D)),
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
      let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p.rate k t a+M t a
      let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB
      let c:=‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2
      StrictMono r∧StrictMono rB∧
      (∀t,MemLp (X t) 2 μ)∧asepFiniteRangeMarkedNaturalMartingaleProperty D μ X∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k (actualPalmMarkedKVTime n) a-
        asepFiniteRangeMarkedAxisRawMartingale D p.rate k (actualPalmMarkedKVTime n) a-M (actualPalmMarkedKVTime n) a)^2 ∂μ)) atTop (𝓝 0):=by
  obtain ⟨u,V,g,hg,hR,hMass,hDef,hGrad,_⟩:=asepFiniteRangeActualMarkedTaggedKVTerminalL2 ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  obtain ⟨r,rB,hr,hrB,hM,hMart,hBmart,hBpath,hL,hMpath,hBL⟩:=asepFiniteRangeMarkedCompletedCorrectedBracketMartingale D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB
  let c:=‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2
  have hEnv:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M:=by
    refine ⟨asepFiniteRangeMarkedCompletedEnvMartingaleAdapted D ρ p.rate V g r,fun t=>(hL t).choose.integrable (by norm_num),?_⟩
    intro s t hst S hS
    have hS':MeasurableSet S:=asepFiniteRangeMarkedNaturalPastLE D s S hS
    have Hs:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) s)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) s) (M s) (hL s).choose (hL s).choose_spec
    have Ht:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) t)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) t) (M t) (hL t).choose (hL t).choose_spec
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    filter_upwards [] with n
    exact ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) (hg n)).2.2 s t hst S hS).symm
  have hCad:=asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 p.rate p.nonneg p.positive V g r hMpath
  have hI(t:NNReal):Integrable (B t) μ:=memLp_one_iff_integrable.mp (hBL t).choose
  have hScale:=asepFiniteRangeMarkedCompletedBracketScalingL1 D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad B hBL
  refine ⟨V,g,r,rB,u,hr,hrB,hM,hMart,hBmart,hBpath,
    actualPalmBracketUniformScalingInProbability μ B c (sq_nonneg _) (hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩) hI hScale,
    asepFiniteRangeMarkedCorrectedJumpLindeberg D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad M hEnv hL (hCad.mono fun a ha=>ha.1) (hCad.mono fun a ha=>ha.2),?_⟩
  let lam:=actualPalmMarkedKVMass
  let T:=actualPalmMarkedKVTime
  let R:=fun n=>asepFiniteRangeMarkedPhysicalCylinderRemainder D (lam n) ρ p.rate k (V n) (g n) (T n)
  let G:=fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
  let X:=fun n a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k (T n) a-asepFiniteRangeMarkedAxisRawMartingale D p.rate k (T n) a-M (T n) a
  have hB (n:ℕ):lam n*(∫a,(X n a)^2 ∂μ)≤2*(‖G n-u‖^2+lam n*(∫a,(R n a)^2 ∂μ)):=by
    obtain ⟨hG,hLim⟩:=hL (T n)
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


#print axioms asepFiniteRangeActualMarkedTaggedKVMartingaleBracketLindeberg
end
end ASEPTwoPin
