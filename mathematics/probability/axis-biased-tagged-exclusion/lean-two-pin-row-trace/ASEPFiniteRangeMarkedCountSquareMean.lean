import ASEPFiniteRangeMarkedCountSquareDomination
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountSquareTruncMeanBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (m:ℕ) (t:NNReal):
    (∫a,(((min (asepFiniteRangeMarkedCountRegularization D a t i) m)^2:ℕ):ℝ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      2*Real.exp ((∑i∈D,p i)*(t:ℝ)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let τ:Fin 1→NNReal:=fun _=>0
  have hτ:StrictMono τ:=fun a b hab=>False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab)
  let F:=asepFiniteRangeMarkedCountSquareTruncSup D i m
  have hF:∀u,0≤(F.1 u).re:=by intro u;unfold F;rw [asepFiniteRangeMarkedCountSquareTruncSupApply D];positivity
  have H:=asepFiniteRangeMarkedHistoryRegularizedSupExpectation D ρ hρ hρ1 p hp 0 τ hτ t (by change 0≤t;exact zero_le _) univ MeasurableSet.univ F hF
  dsimp only [τ] at H
  simp only [Set.preimage_univ,Measure.restrict_univ,NNReal.coe_zero,sub_zero] at H
  change (∫a,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h,((asepFiniteRangeMarkedSupTime D p hp (t:ℝ) F).1 (h (Fin.last 0))).re ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 τ hτ.monotone at H
  rw [asepFiniteRangeMarkedFiniteGridLaw] at H
  change (∫a,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h,((asepFiniteRangeMarkedSupTime D p hp (t:ℝ) F).1 (h (Fin.last 0))).re ∂Measure.map (fun u:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>u) (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp 0 (by norm_num)) at H
  rw [asepFiniteRangeMarkedInitialAtZero D] at H
  let G:=asepFiniteRangeMarkedSupTime D p hp (t:ℝ) F
  have hG:Measurable (fun h:Fin 1→(ASEPFiniteRangeMarkedState D)=>(G.1 (h (Fin.last 0))).re):=
    Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D G).comp (measurable_pi_apply _))
  have hmap:=integral_map (μ:=asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1) (φ:=fun u:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>u) (measurable_pi_lambda _ (fun _=>measurable_id)).aemeasurable hG.stronglyMeasurable.aestronglyMeasurable
  replace H:=H.trans hmap
  change (∫a,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=∫u,(G.1 u).re ∂asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1 at H
  unfold asepFiniteRangeMarkedInitialMeasure at H
  have hmap2:=integral_map (μ:=actualPalmBernoulliMeasure ρ hρ hρ1) (φ:=fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)) (measurable_id.prodMk measurable_const).aemeasurable (Complex.continuous_re.measurable.comp (asepFiniteRangeMarkedSupObservableMeasurable D G)).stronglyMeasurable.aestronglyMeasurable
  replace H:=H.trans hmap2
  have H':(∫a,(((min (asepFiniteRangeMarkedCountRegularization D a t i) m)^2:ℕ):ℝ) ∂μ)=∫η,(G.1 (η,0)).re ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
    unfold F at H
    simp_rw [asepFiniteRangeMarkedCountSquareTruncSupApply D] at H
    exact H
  rw [H']
  haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have ht:0≤(t:ℝ):=t.2
  calc
    _≤∫η:ActualPalmConfig,2*Real.exp ((∑i∈D,p i)*(t:ℝ)) ∂actualPalmBernoulliMeasure ρ hρ hρ1:=integral_mono_of_nonneg
      (Eventually.of_forall fun η=>by change 0≤(G.1 (η,0)).re;unfold G;rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ ht];exact asepFiniteRangeMarkedInfinitePositive D p hp _ ht F hF _)
      (integrable_const _) (Eventually.of_forall fun η=>by
        change (G.1 (η,0)).re≤2*Real.exp ((∑i∈D,p i)*(t:ℝ))
        unfold G
        rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ ht]
        have HB:=asepFiniteRangeMarkedCountSquareInfiniteDomination D p hp i m (t:ℝ) t.2 (η,0)
        simp [asepFiniteRangeMarkedCountExp,asepFiniteRangeMarkedTotalCount,mul_comm] at HB
        simpa [F,mul_comm] using HB)
    _=_:=by simp

theorem asepFiniteRangeMarkedCountSquareIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)^2)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)^2
  let g:=fun m:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(((min (asepFiniteRangeMarkedCountRegularization D a t i) m)^2:ℕ):ℝ)
  have hm:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedCountRegularization D a t i):=(measurable_pi_apply i).comp (asepFiniteRangeMarkedCountRegularizationMeasurable D t)
  have hf:Measurable f:=((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp hm).pow_const 2
  have hg:∀m,Measurable (g m):=fun m=>(measurable_of_countable (fun q:ℕ=>(((min q m)^2:ℕ):ℝ))).comp hm
  have hi:∀m,Integrable (g m) μ:=fun m=>Integrable.of_bound (hg m).stronglyMeasurable.aestronglyMeasurable ((m:ℝ)^2)
    (Eventually.of_forall fun a=>by unfold g;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact_mod_cast pow_le_pow_left' (min_le_right _ _) 2)
  have hmono:Monotone (fun m=>fun a=>ENNReal.ofReal (g m a)):=by
    intro m k h a
    apply ENNReal.ofReal_le_ofReal
    unfold g;exact_mod_cast pow_le_pow_left' (min_le_min_left _ h) 2
  have hsup:∀a,ENNReal.ofReal (f a)=⨆m,ENNReal.ofReal (g m a):=by
    intro a
    apply le_antisymm
    · apply le_iSup_of_le (asepFiniteRangeMarkedCountRegularization D a t i)
      simp [f,g]
    · apply iSup_le
      intro m;apply ENNReal.ofReal_le_ofReal;unfold f g;exact_mod_cast pow_le_pow_left' (min_le_left _ _) 2
  refine ⟨hf.stronglyMeasurable.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he:(∫⁻a,ENNReal.ofReal ‖f a‖ ∂μ)=∫⁻a,⨆m,ENNReal.ofReal (g m a) ∂μ:=by
    apply lintegral_congr
    intro a;rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity),hsup]
  rw [he,lintegral_iSup (μ:=μ) (f:=fun m a=>ENNReal.ofReal (g m a)) (fun m=>ENNReal.measurable_ofReal.comp (hg m)) hmono]
  apply lt_of_le_of_lt (iSup_le fun m=>?_) (ENNReal.ofReal_lt_top (r:=2*Real.exp ((∑i∈D,p i)*(t:ℝ))))
  rw [←ofReal_integral_eq_lintegral_ofReal (hi m) (Eventually.of_forall fun a=>by unfold g;positivity)]
  exact ENNReal.ofReal_le_ofReal (asepFiniteRangeMarkedCountSquareTruncMeanBound D ρ hρ hρ1 p hp i m t)

#print axioms asepFiniteRangeMarkedCountSquareTruncMeanBound
#print axioms asepFiniteRangeMarkedCountSquareIntegrable
end
end ASEPTwoPin
