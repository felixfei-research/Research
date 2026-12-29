import ASEPActualPalmPinnedAnchorWeightTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1000000

theorem actualPinnedAnchorCutoffGlobalStrong (ρ:ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (g:ℕ→GlobalCloudL2) (hG:∀m B,B.card≠m+2→g m B=0)
    (hE:(∑'m,complexExchangeEnergy (m+2) (g m))≠⊤):
    let p:=fun (i m:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) (m+2)
    let hp:=fun (i m:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) (m+2)
    let hb:=fun (i m:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) (m+2)
    Tendsto (fun i=>∑'m,|(actualPhysicalPinnedAnchorForm ρ j (actualFixedCutoffLp (m+2) (by omega) (p i m) (hp i m) (hb i m) (g m)) (g m)).re|) atTop (𝓝 0):=by
  intro p hp hb
  let E:=fun m=>complexExchangeEnergy (m+2) (g m)
  let f:=fun i m=>|(actualPhysicalPinnedAnchorForm ρ j (actualFixedCutoffLp (m+2) (by omega) (p i m) (hp i m) (hb i m) (g m)) (g m)).re|
  have hEn:∀m,E m≠⊤:=fun m=>ne_top_of_le_ne_top hE (ENNReal.le_tsum m)
  have hlim (m:ℕ):Tendsto (fun i=>f i m) atTop (𝓝 0):=by
    have H:=actualFixedCutoffLpStrong (m+2) (by omega) (fun i=>p i m) (fun i=>hp i m) (fun i=>hb i m)
      (actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C (m+2)) (g m) (hG m)
    have e:=((actualPhysicalPinnedAnchorFormContinuous ρ j (g m)).tendsto (g m)).comp H
    have H':=continuous_abs.continuousAt.tendsto.comp (Complex.continuous_re.continuousAt.tendsto.comp e)
    change Tendsto (fun i=>f i m) atTop (𝓝 |(actualPhysicalPinnedAnchorForm ρ j (g m) (g m)).re|) at H'
    rw [actualPhysicalPinnedAnchorFormDiagonal ρ j (m+1) (g m) (hG m) hj,abs_zero] at H'
    exact H'
  obtain ⟨K,hK,hKbound⟩:=actualPinnedAnchorWeightUniform ρ γ c C hγ hγ1 hc hC
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  let W:=4*K
  have hW:W≠⊤:=ENNReal.mul_ne_top (by finiteness) hK
  let B:=fun m=>Real.sqrt W.toReal*(E m).toReal
  have htail (i m:ℕ) (hm:N≤m):f i m≤B m:=by
    let r:=C*actualVacancyCutoffDelta γ c (m+2)
    have hr:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
    have hr1:r≤1:=(hN (m+2) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
    have H:=actualPhysicalPinnedAnchorCutoffLowBound ρ j hj χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) hc hC m r le_rfl hr hr1 (g m) (hG m) (hEn m)
    have hh:ENNReal.ofReal ((f i m)^2)≤W*(E m)^2:=
      H.trans (mul_le_mul_right' (mul_le_mul_left' (hKbound m hr1) _) _)
    have hfin:W*(E m)^2≠⊤:=ENNReal.mul_ne_top hW (by rw [pow_two];exact ENNReal.mul_ne_top (hEn m) (hEn m))
    have h:((ENNReal.ofReal ((f i m)^2)).toReal)≤(W*(E m)^2).toReal:=(ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hh
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_pow] at h
    have he:(B m)^2=W.toReal*(E m).toReal^2:=by unfold B;rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact (sq_le_sq₀ (abs_nonneg _) (by unfold B;positivity)).1 (h.trans_eq he.symm)
  have hhead (m:ℕ):∃ b:ℝ,0≤b∧∀i,f i m≤b:=by
    obtain ⟨T,hT⟩:=Metric.tendsto_atTop.mp (hlim m) 1 (by norm_num)
    refine ⟨1+∑ i∈Finset.range T,f i m,by positivity,?_⟩
    intro i
    by_cases hi:i<T
    · have H:f i m≤∑ k∈Finset.range T,f k m:=Finset.single_le_sum (f:=fun k=>f k m) (fun k _=>abs_nonneg _) (Finset.mem_range.mpr hi)
      exact H.trans (by linarith)
    · have H:=hT i (le_of_not_gt hi)
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (abs_nonneg _)] at H
      exact H.le.trans (by have h:0≤∑ k∈Finset.range T,f k m:=Finset.sum_nonneg fun _ _=>abs_nonneg _;linarith)
  choose b hb0 hb using hhead
  let b0:=fun m=>if m<N then b m else 0
  have hb0s:Summable b0:=summable_of_ne_finset_zero (s:=Finset.range N) (by intro m hm;unfold b0;rw [if_neg (fun h=>hm (Finset.mem_range.mpr h))])
  have hBs:Summable B:=(ENNReal.summable_toReal hE).mul_left _
  have hsum:Summable (fun m=>B m+b0 m):=hBs.add hb0s
  apply actualSummableDominatedCount f (fun m=>B m+b0 m) hsum _ (fun _ _=>abs_nonneg _) _ hlim
  · intro m;change 0≤B m+b0 m
    apply add_nonneg (by unfold B;positivity)
    unfold b0;split_ifs
    · exact hb0 m
    · exact le_rfl
  · intro i m
    change f i m≤B m+b0 m
    by_cases hm:m<N
    · unfold b0;rw [if_pos hm]
      apply (hb m i).trans
      have H:0≤B m:=by unfold B;positivity
      linarith
    · unfold b0;rw [if_neg hm,add_zero]
      exact htail i m (le_of_not_gt hm)

#print axioms actualPinnedAnchorCutoffGlobalStrong
end
end ASEPTwoPin
