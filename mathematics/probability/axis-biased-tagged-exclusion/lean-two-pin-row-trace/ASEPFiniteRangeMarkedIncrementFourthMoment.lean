import ASEPFiniteRangeMarkedIncrementFourthDomination
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedIncrementFourthTransitionLIntegral (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (m:ℕ) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    (∫⁻v,ENNReal.ofReal (((min (asepFiniteRangeMarkedTotalCount D v-asepFiniteRangeMarkedTotalCount D u) m)^4:ℕ):ℝ)
      ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)≤ENNReal.ofReal (256*Real.exp ((∑i∈D,p i)*t)):=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  let F:=asepFiniteRangeMarkedIncrementFourthTruncSup D (asepFiniteRangeMarkedTotalCount D u) m
  have hF:∀v,0≤(F.1 v).re:=by intro v;unfold F;rw [asepFiniteRangeMarkedIncrementFourthTruncSupApply];positivity
  have he:∀v,(F.1 v).re=(((min (asepFiniteRangeMarkedTotalCount D v-asepFiniteRangeMarkedTotalCount D u) m)^4:ℕ):ℝ):=asepFiniteRangeMarkedIncrementFourthTruncSupApply D _ m
  simp_rw [←he]
  rw [asepFiniteRangeMarkedSupObservableNonnegativeLIntegral D μ F hF,asepFiniteRangeMarkedTransitionSupIntegral]
  apply ENNReal.ofReal_le_ofReal
  have H:=asepFiniteRangeMarkedIncrementFourthInfiniteDomination D p hp (asepFiniteRangeMarkedTotalCount D u) m t ht u
  simpa [F,asepFiniteRangeMarkedIncrementExp,mul_comm] using H

def asepFiniteRangeMarkedTotalIncrement (D:Finset Site) (a:ASEPFiniteRangeMarkedRealTimePath D) (s t:NNReal):ℕ:=
  asepFiniteRangeMarkedTotalCount D (asepFiniteRangeMarkedJointRegularization D a t)-
    asepFiniteRangeMarkedTotalCount D (asepFiniteRangeMarkedJointRegularization D a s)

theorem asepFiniteRangeMarkedTotalCountMeasurable (D:Finset Site):Measurable (asepFiniteRangeMarkedTotalCount D):=
  (measurable_of_countable (fun v:ASEPFiniteRangeCountRegister D=>∑i:{z:Site // z∈D},v i)).comp measurable_snd

theorem asepFiniteRangeMarkedTotalIncrementMeasurable (D:Finset Site) (s t:NNReal):Measurable (fun a=>asepFiniteRangeMarkedTotalIncrement D a s t):=
  ((asepFiniteRangeMarkedTotalCountMeasurable D).comp (asepFiniteRangeMarkedJointRegularizationMeasurable D t)).sub
    ((asepFiniteRangeMarkedTotalCountMeasurable D).comp (asepFiniteRangeMarkedJointRegularizationMeasurable D s))

theorem asepFiniteRangeMarkedIncrementFourthTruncPathLIntegral (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (m:ℕ) (s t:NNReal) (hst:s≤t):
    (∫⁻a,ENNReal.ofReal (((min (asepFiniteRangeMarkedTotalIncrement D a s t) m)^4:ℕ):ℝ)
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤ENNReal.ofReal (256*Real.exp ((∑i∈D,p i)*((t:ℝ)-(s:ℝ)))):=by
  by_cases h:s=t
  · subst t;simp [asepFiniteRangeMarkedTotalIncrement]
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let τ:Fin 1→NNReal:=fun _=>s
  have hτ:StrictMono τ:=fun a b hab=>False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab)
  have ht:τ (Fin.last 0)<t:=lt_of_le_of_ne hst h
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 τ hτ.monotone
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp 0 τ hτ.monotone
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst))
  let K':Kernel (Fin 1→ASEPFiniteRangeMarkedState D) (ASEPFiniteRangeMarkedState D):=K.comap (fun h=>h (Fin.last 0)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>(fun j=>asepFiniteRangeMarkedPathState D a (τ j),asepFiniteRangeMarkedPathState D a t)
  have hf:Measurable f:=(measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _).prodMk (asepFiniteRangeMarkedPathStateMeasurable D _)
  let G:=fun q:(Fin 1→ASEPFiniteRangeMarkedState D)×ASEPFiniteRangeMarkedState D=>ENNReal.ofReal (((min (asepFiniteRangeMarkedTotalCount D q.2-asepFiniteRangeMarkedTotalCount D (q.1 (Fin.last 0))) m)^4:ℕ):ℝ)
  have hG:Measurable G:=(measurable_of_countable (fun v:ℕ=>ENNReal.ofReal (((min v m)^4:ℕ):ℝ))).comp
    (((asepFiniteRangeMarkedTotalCountMeasurable D).comp measurable_snd).sub
      ((asepFiniteRangeMarkedTotalCountMeasurable D).comp ((measurable_pi_apply _).comp measurable_fst)))
  have H:Measure.map f μ=ν.compProd K':=asepFiniteRangeMarkedRealTimeNextJoint D ρ hρ hρ1 p hp 0 τ hτ t ht
  have he:(fun a=>ENNReal.ofReal (((min (asepFiniteRangeMarkedTotalIncrement D a s t) m)^4:ℕ):ℝ))=ᵐ[μ] fun a=>G (f a):=by
    filter_upwards [asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp t] with a ha hb
    unfold asepFiniteRangeMarkedTotalIncrement G f τ
    rw [ha,hb]
  rw [lintegral_congr_ae he,←lintegral_map hG hf,H,Measure.lintegral_compProd hG]
  calc
    _≤∫⁻a:Fin 1→ASEPFiniteRangeMarkedState D,ENNReal.ofReal (256*Real.exp ((∑i∈D,p i)*((t:ℝ)-(s:ℝ)))) ∂ν:=by
      apply lintegral_mono
      intro a
      change (∫⁻b,G (a,b) ∂K' a)≤_

      unfold K' K
      rw [Kernel.comap_apply]
      exact asepFiniteRangeMarkedIncrementFourthTransitionLIntegral D p hp m _ _ (a (Fin.last 0))
    _=_:=by simp

#print axioms asepFiniteRangeMarkedIncrementFourthTransitionLIntegral
#print axioms asepFiniteRangeMarkedTotalCountMeasurable
#print axioms asepFiniteRangeMarkedTotalIncrementMeasurable
#print axioms asepFiniteRangeMarkedIncrementFourthTruncPathLIntegral
end
end ASEPTwoPin
