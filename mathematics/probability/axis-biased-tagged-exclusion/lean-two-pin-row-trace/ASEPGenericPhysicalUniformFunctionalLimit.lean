import ASEPGenericUniformLipschitzPathTest
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepGenericPhysicalUniformFunctionalLimit {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (F:Fin 2→NNReal→Ω→ℝ)(h0:∀k,∀ᵐz∂μ,F k 0 z=0)
    (hF:∀k t,AEMeasurable (F k t) μ)(hT:∀k,asepAllHorizonGridTight μ (F k))
    (A B C:ℝ)
    (hWeak:∀m:ℕ,∀w:ℕ→NNReal,(∀i,w i≤1)→∀f:C(Fin m×Fin 2→ℝ,ℂ),∀M:ℝ,0≤M→(∀x,‖f x‖≤M)→
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun r:ℝ=>∫z,f (asepScaledBlockIncrement F T m r z) ∂μ) atTop
        (𝓝 (∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun i:Fin m=>w i.val)))))
    (g:ASEPVectorPathFunction→ℂ)(L:NNReal)(hL:asepUniformLipschitzPathTest g L)(M:ℝ)(hM:0≤M)(hB:∀x,‖g x‖≤M)
    (hgm:∀r:ℝ,AEStronglyMeasurable (fun z=>g (asepPhysicalScaledPath F r z)) μ):
    Tendsto (fun r:ℝ=>∫z,g (asepPhysicalScaledPath F r z) ∂μ) atTop
      (𝓝 (∫x,g (asepContinuousVectorEval x) ∂asepBrownianVectorBorelLaw A B C)):=by
  let G:=fun x:ASEPBrownianVectorPath=>g (asepContinuousVectorEval x)
  have hG:Continuous G:=asepUniformLipschitzPathTestContinuous g L hL
  let P:=fun n r z=>asepDyadicReconstruct n (asepScaledBlockIncrement F (asepDyadicGridTime n) (2^n) r z)
  let Q:=fun n x=>asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n x)
  have hP(n:ℕ)(r:ℝ):AEMeasurable (P n r) μ:=by
    apply (asepDyadicReconstructContinuous n).measurable.comp_aemeasurable
    apply aemeasurable_pi_lambda
    intro i
    exact aemeasurable_const.mul ((hF _ _).sub (hF _ _))
  have hD(n:ℕ):Tendsto (fun r:ℝ=>∫z,G (P n r z) ∂μ) atTop
      (𝓝 (∫x,G (Q n x) ∂asepBrownianVectorBorelLaw A B C)):=by
    let f:C(Fin (2^n)×Fin 2→ℝ,ℂ):=⟨G∘asepDyadicReconstruct n,hG.comp (asepDyadicReconstructContinuous n)⟩
    have hW:asepDyadicWidth n≤1:=by
      unfold asepDyadicWidth
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num: (1:NNReal)≤2))
    have H:=hWeak (2^n) (fun _=>asepDyadicWidth n) (fun _=>hW) f M hM (fun _=>hB _)
    rw [←asepBrownianVectorBorelDyadicWeak A B C n f M hM (fun _=>hB _)] at H
    exact H
  have hQ:=asepBrownianDyadicTestConvergence A B C g L hL M hB
  apply Metric.tendsto_nhds.2
  intro e he
  let ε:=e/(12*((L:ℝ)+1))
  let δ:=e/(24*(M+1))
  have hε:0<ε:=by unfold ε;positivity
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨m0,hm0,h0T⟩:=hT 0 ε hε (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨m1,hm1,h1T⟩:=hT 1 ε hε (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hnPow(n:ℕ):n+1≤2^n:=by
    induction n with
    | zero=>decide
    | succ n ih=>rw [pow_succ];omega
  have Hn:∀ᶠn:ℕ in atTop,max m0 m1≤2^n:=(eventually_ge_atTop (max m0 m1)).mono (fun n hn=>hn.trans ((Nat.le_succ n).trans (hnPow n)))
  obtain ⟨n,hn,hq⟩:∃n:ℕ,max m0 m1≤2^n∧dist (∫x,G (Q n x) ∂asepBrownianVectorBorelLaw A B C) (∫x,G x ∂asepBrownianVectorBorelLaw A B C)<e/3:=
    (Hn.and ((Metric.tendsto_nhds.mp hQ) (e/3) (by positivity))).exists
  have hReal:Tendsto (fun r:ℝ=>(r^2).toNNReal) atTop atTop:=Real.tendsto_toNNReal_atTop.comp (tendsto_pow_atTop (by decide:2≠0))
  have hF0:=hReal.eventually (h0T (2^n) ((le_max_left _ _).trans hn))
  have hF1:=hReal.eventually (h1T (2^n) ((le_max_right _ _).trans hn))
  filter_upwards [eventually_gt_atTop (0:ℝ),hF0,hF1,(Metric.tendsto_nhds.mp (hD n)) (e/3) (by positivity)] with r hr hf0 hf1 hh
  let S:=actualPalmScaledGridModulusEvent (F 0) (r^2).toNNReal (2^n) ε∪actualPalmScaledGridModulusEvent (F 1) (r^2).toNNReal (2^n) ε
  have hS:μ S≤ENNReal.ofReal (2*δ):=by
    apply (measure_union_le _ _).trans
    rw [show 2*δ=δ+δ by ring,ENNReal.ofReal_add hδ.le hδ.le]
    exact add_le_add hf0 hf1
  have hAE:∀ᵐz∂μ,z∉S→‖g (asepPhysicalScaledPath F r z)-G (P n r z)‖≤(L:ℝ)*(2*ε):=by
    have H0:∀ᵐz∂μ,∀k,F k 0 z=0:=by rw [ae_all_iff];exact h0
    filter_upwards [H0] with z hz hzS
    apply hL _ _ _ (by positivity)
    intro k t
    have H:asepContinuousVectorEval (P n r z) k t=asepDyadicReconstructAxis n (asepScaledBlockIncrement F (asepDyadicGridTime n) (2^n) r z) k t:=by fin_cases k <;> rfl
    rw [H]
    apply asepPhysicalDyadicInterpolationBound F r hr z n k ε hε.le (hz k)
    fin_cases k
    · exact fun h=>hzS (Or.inl h)
    · exact fun h=>hzS (Or.inr h)
  have hErr:=asepGenericBoundedTestOuterError μ (fun z=>g (asepPhysicalScaledPath F r z)) (fun z=>G (P n r z)) (hgm r)
    (hG.measurable.comp_aemeasurable (hP n r)).aestronglyMeasurable M ((L:ℝ)*(2*ε)) hM (by positivity) (fun _=>hB _) (fun _=>hB _) S hAE
  have hS':μ.real S≤2*δ:=by
    have H:=ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hS
    simpa [measureReal_def,ENNReal.toReal_ofReal hδ.le,ENNReal.toReal_ofReal (show 0≤2*δ by positivity)] using H
  have hE:(L:ℝ)*(2*ε)+2*M*(2*δ)≤e/3:=by
    unfold ε δ
    have h1:0<12*((L:ℝ)+1):=by positivity
    have h2:0<24*(M+1):=by positivity
    have H1:(L:ℝ)*(2*(e/(12*((L:ℝ)+1))))≤e/6:=by
      rw [←mul_div_assoc,←mul_div_assoc]
      apply (div_le_iff₀ h1).2
      nlinarith [NNReal.coe_nonneg L]
    have H2:2*M*(2*(e/(24*(M+1))))≤e/6:=by
      rw [←mul_div_assoc,←mul_div_assoc]
      apply (div_le_iff₀ h2).2
      nlinarith
    linarith
  have hA:dist (∫z,g (asepPhysicalScaledPath F r z) ∂μ) (∫z,G (P n r z) ∂μ)≤e/3:=by
    rw [dist_eq_norm]
    exact hErr.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hS' (by positivity)) _).trans hE)
  exact (dist_triangle _ (∫z,G (P n r z) ∂μ) _).trans_lt (by
    have H:=dist_triangle (∫z,G (P n r z) ∂μ) (∫x,G (Q n x) ∂asepBrownianVectorBorelLaw A B C) (∫x,G x ∂asepBrownianVectorBorelLaw A B C)
    change dist (∫z,G (P n r z) ∂μ) _ < e/3 at hh
    linarith)
#print axioms asepGenericPhysicalUniformFunctionalLimit
end
end ASEPTwoPin
