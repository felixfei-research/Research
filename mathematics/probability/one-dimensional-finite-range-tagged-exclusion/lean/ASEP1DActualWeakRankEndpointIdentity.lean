import ASEP1DWeakEndpointEvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2600000
theorem actualWeakRankEndpointIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (T:NNReal) (U:ℕ→LineL2 ρ hρ hρ1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (χ₁ χ₀:LinePathL2 S ρ hρ hρ1 p hp)
    (hD:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (U n)-U n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))
    (hχ₁:∀w,Tendsto (fun n=>inner ℝ w (lineObservedPullback true S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback true S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w χ₁)))
    (hχ₀:∀w,Tendsto (fun n=>inner ℝ w (lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w χ₀))):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,χ₁ a-χ₀ a=
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a T) i)) (actualRankIntegerAdapted S T a):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun a=>lineObserved false S a T
  let P:=fun m t=>lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  let V:=fun n=>P true T (U n)-P true 0 (U n)-(P false T (U n)-P false 0 (U n))
  let D:=fun n=>orderRerootHilbert ρ hρ hρ1 1 (U n)-U n
  have hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w (χ₁-χ₀))) :=by
    intro w
    unfold V P
    simp only [inner_sub_right] at hχ₁ hχ₀ ⊢
    exact (hχ₁ w).sub (hχ₀ w)
  let hg:=lineObservedMP false S hS ρ hρ hρ1 p hp hpos T
  let R:=actualRankIntegerAdapted S T
  have hR:Measurable R:=(actualRankIntegerAdapted_measurable S T).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl
  have E(j:ℤ):∀ᵐa∂μ,R a=j→χ₁ a-χ₀ a=orientedGradientSum (fun i=>d (orderReroot (g a) i)) j:=by
    let A:=R ⁻¹' {j}
    have hA:MeasurableSet A:=hR (measurableSet_singleton j)
    apply (ae_restrict_iff' hA).mp
    have hI:Integrable (fun a=>χ₁ a-χ₀ a) (μ.restrict A):=((Lp.memLp χ₁).integrable (by norm_num) |>.sub ((Lp.memLp χ₀).integrable (by norm_num))).integrableOn
    have hJ:Integrable (fun a=>orientedGradientSum (fun i=>d (orderReroot (g a) i)) j) (μ.restrict A):=(orientedGradientSum_pullback_integrable μ ρ hρ hρ1 g hg d j).integrableOn
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hI hJ
    intro B hB hBt
    rw [Measure.restrict_restrict hB]
    have hL:=weakL2_eventLimit μ V (χ₁-χ₀) hV (B∩A) (hB.inter hA)
    have hRhs:=orientedGradientSum_weakPullback μ ρ hρ hρ1 g hg D d hD (B∩A) j
    have Eq(n:ℕ):(∫a in B∩A,V n a∂μ)=∫a in B∩A,orientedGradientSum (fun i=>D n (orderReroot (g a) i)) j∂μ:=by
      apply integral_congr_ae
      apply (ae_restrict_iff' (hB.inter hA)).mpr
      have hTel:= (lineObservedMP false S hS ρ hρ hρ1 p hp hpos T).quasiMeasurePreserving.tendsto_ae.eventually (orderRerootHilbert_telescopeAE ρ hρ hρ1 (U n) j)
      filter_upwards [Lp.coeFn_sub (P true T (U n)-P true 0 (U n)) (P false T (U n)-P false 0 (U n)),Lp.coeFn_sub (P true T (U n)) (P true 0 (U n)),Lp.coeFn_sub (P false T (U n)) (P false 0 (U n)),
         lineObservedPullback_ae true S hS ρ hρ hρ1 p hp hpos T (U n),lineObservedPullback_ae true S hS ρ hρ hρ1 p hp hpos 0 (U n),lineObservedPullback_ae false S hS ρ hρ hρ1 p hp hpos T (U n),lineObservedPullback_ae false S hS ρ hρ hρ1 p hp hpos 0 (U n),
         markedAmbient_rerootAE S hS ρ hρ hρ1 p hp,markedAmbient_initialAE S hS ρ hρ hρ1 p hp,hTel] with a e0 e1 e2 e3 e4 e5 e6 er ei et hBA
      have hr:R a=j:=hBA.2
      have hmark:orderReroot (g a) j=lineObserved true S a T:=by rw [←hr]; exact er T
      change P true T (U n) a=_ at e3
      change P true 0 (U n) a=_ at e4
      change P false T (U n) a=_ at e5
      change P false 0 (U n) a=_ at e6
      change V n a=_
      rw [e0,Pi.sub_apply,e1,e2,Pi.sub_apply,Pi.sub_apply,e3,e4,e5,e6,ei,←hmark]
      change U n (orderReroot (g a) j)-U n (lineObserved true S a 0)-(U n (g a)-U n (lineObserved true S a 0))=_
      rw [←et]
      ring
    simp_rw [Eq] at hL
    have H:=tendsto_nhds_unique hL hRhs
    have e:((χ₁-χ₀):_→ℝ)=ᵐ[μ.restrict (B∩A)](fun a=>χ₁ a-χ₀ a):=(Lp.coeFn_sub χ₁ χ₀).filter_mono (ae_mono Measure.restrict_le_self)
    rw [←integral_congr_ae e]
    exact H
  have hAll:∀ᵐa∂μ,∀j:ℤ,R a=j→χ₁ a-χ₀ a=orientedGradientSum (fun i=>d (orderReroot (g a) i)) j:=ae_all_iff.mpr E
  exact hAll.mono fun a h=>h (R a) rfl
#print axioms actualWeakRankEndpointIdentity
end
end ASEP1D
