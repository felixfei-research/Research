import ASEP1DPalmSpatialBothMax
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem rankEndpointTruncated_expected (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (T:NNReal) (hT:0<T) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (χ₁ χ₀:LinePathL2 S ρ hρ hρ1 p hp)
    (hχ:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,χ₁ a-χ₀ a=
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a T) i)) (actualRankIntegerAdapted S T a))
    (N:ℕ) (hN:0<N):
    (∫a,min 1 (|χ₁ a|/Real.sqrt (T:ℝ))∂pathLaw S ρ hρ hρ1 p hp)≤
      ((∫a,|χ₀ a|∂pathLaw S ρ hρ hρ1 p hp)+(∫η,palmBothMax ρ hρ hρ1 d N η∂palmMeasure ρ hρ hρ1))/Real.sqrt (T:ℝ)+
      (∫a,(actualOrderRank S a T:ℝ)^2∂pathLaw S ρ hρ hρ1 p hp)/(N:ℝ)^2:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let s:=Real.sqrt (T:ℝ)
  have hs:0<s:=Real.sqrt_pos.2 (by exact_mod_cast hT)
  let R:=actualRankIntegerAdapted S T
  let A:=palmBothMax ρ hρ hρ1 d N
  let f:=fun a=>min 1 (|χ₁ a|/s)
  let g:=fun a=>(|χ₀ a|+A (lineObserved false S a T))/s+(R a:ℝ)^2/(N:ℝ)^2
  have hR:∀ᵐa∂μ,R a=actualOrderRank S a T:=by
    filter_upwards [actualRankIntegerAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a e e0
    exact e T
  have hRi:Integrable (fun a=>(R a:ℝ)^2) μ:=by
    have H:MemLp (fun a=>((actualOrderRank S a T-actualOrderRank S a 0:ℤ):ℝ)) 2 μ:=(actualRankIncrement_meshL1 S hS ρ hρ hρ1 p hp hpos 0 T hT).1
    have E:∀ᵐa∂μ,(R a:ℝ)=((actualOrderRank S a T-actualOrderRank S a 0:ℤ):ℝ):=by
      filter_upwards [hR,actualOrderRank_initial S ρ hρ hρ1 p hp] with a e e0
      rw [e,e0,sub_zero]
    have HL:MemLp (fun a=>(R a:ℝ)) 2 μ:=(memLp_congr_ae E).mpr H
    exact (memLp_two_iff_integrable_sq HL.aestronglyMeasurable).mp HL
  have hAi:=palmBothMax_integrable ρ hρ hρ1 d N
  let P:=lineObservedMP false S hS ρ hρ hρ1 p hp hpos T
  have hAo:Integrable (fun a=>A (lineObserved false S a T)) μ:=((memLp_one_iff_integrable.mpr hAi).comp_measurePreserving P).integrable (by norm_num)
  have h0:Integrable (fun a=>|χ₀ a|) μ:=((Lp.memLp χ₀).integrable (by norm_num)).abs
  have hf:Integrable f μ:=Integrable.of_bound (by unfold f;exact (measurable_const.min (continuous_abs.measurable.comp (Lp.stronglyMeasurable χ₁).measurable |>.div_const s)).aestronglyMeasurable) 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) (div_nonneg (abs_nonneg _) hs.le))];exact min_le_left _ _)
  have hg:Integrable g μ:=((h0.add hAo).div_const s).add (hRi.div_const _)
  have hfg:∀ᵐa∂μ,f a≤g a:=by
    filter_upwards [hχ] with a ha
    by_cases hr:|R a|≤(N:ℤ)
    · have H:=palmBothMax_bounds ρ hρ hρ1 d N (R a) hr (lineObserved false S a T)
      have H1:|χ₁ a-χ₀ a|≤A (lineObserved false S a T):=by rw [ha];exact H
      have H2:=abs_sub_le (χ₁ a) (χ₀ a) 0
      simp only [sub_zero] at H2
      have H3:|χ₁ a|≤|χ₀ a|+A (lineObserved false S a T):=by linarith
      exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right H3 hs.le).trans (le_add_of_nonneg_right (by positivity)))
    · have H: (N:ℝ) < |(R a:ℝ)|:=by exact_mod_cast lt_of_not_ge hr
      have H1:1≤(R a:ℝ)^2/(N:ℝ)^2:=by
        apply (le_div_iff₀ (by positivity)).2
        rw [one_mul,←sq_abs (R a:ℝ)]
        exact pow_le_pow_left₀ (by positivity) H.le 2
      exact (min_le_left _ _).trans (H1.trans (le_add_of_nonneg_left (div_nonneg (add_nonneg (abs_nonneg _) (palmBothMax_nonneg ρ hρ hρ1 d N _)) hs.le)))
  have H:=integral_mono_ae hf hg hfg
  have hA0:(∫a,A (lineObserved false S a T)∂μ)=∫η,A η∂palmMeasure ρ hρ hρ1:=by rw [←integral_map P.measurable.aemeasurable (by rw [P.map_eq];exact hAi.aestronglyMeasurable),P.map_eq]
  have hR0:(∫a,(R a:ℝ)^2∂μ)=∫a,(actualOrderRank S a T:ℝ)^2∂μ:=integral_congr_ae (by filter_upwards [hR] with a e;rw [e])
  change _≤∫a,(|χ₀ a|+A (lineObserved false S a T))/s+(R a:ℝ)^2/(N:ℝ)^2∂μ at H
  have hAB:Integrable (fun a=>|χ₀ a|+A (lineObserved false S a T)) μ:=h0.add hAo
  rw [integral_add (hAB.div_const _) (hRi.div_const _),integral_div,integral_div,integral_add h0 hAo,hA0,hR0] at H
  exact H
#print axioms rankEndpointTruncated_expected
end
end ASEP1D
