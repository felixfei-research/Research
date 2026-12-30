import ASEP1DAmbientTaylorDifference
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientMean_shortStationary (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (hs:Measure.map (actualAmbientOrderEnvAdapted S s) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1)
    (hshort:ambientTaylorRate S p L*((t:ℝ)-(s:ℝ))≤1/2)
    (m:ℕ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport (ambientRadius L m) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ambientMean S ρ hρ hρ1 p hp F t=palmMean ρ hρ hρ1 F:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hδ:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have H:∀n:ℕ,|ambientMean S ρ hρ hρ1 p hp F t-palmMean ρ hρ hρ1 F|≤2*C*(3:ℝ)^m*(3/4:ℝ)^n:=by
    intro n
    apply (ambientMean_taylorBound S hS ρ hρ hρ1 p hp hpos L hL hZ s hs n m F hF hM C hC t hst).trans
    change 2*C*B^n*ambientTaylorCoeff m n*((t:ℝ)-(s:ℝ))^n≤_
    calc
      _=2*C*(ambientTaylorCoeff m n*(B*((t:ℝ)-(s:ℝ)))^n):=by rw [mul_pow];ring
      _≤2*C*(ambientTaylorCoeff m n*(1/2:ℝ)^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le hδ) hshort n) (ambientTaylorCoeff_nonneg m n)) (by positivity)
      _≤2*C*((3:ℝ)^m*(3/4:ℝ)^n):=mul_le_mul_of_nonneg_left (ambientTaylorCoeff_geometric_bound m n) (by positivity)
      _=_:=by ring
  have hlim:Tendsto (fun n:ℕ=>2*C*(3:ℝ)^m*(3/4:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2*C*(3:ℝ)^m)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num: (3/4:ℝ)<1))
  have hh:|ambientMean S ρ hρ hρ1 p hp F t-palmMean ρ hρ hρ1 F|≤0:=by
    by_contra! h
    obtain ⟨n,hn⟩:=((tendsto_order.mp hlim).2 _ h).exists
    exact (not_lt_of_ge (H n)) hn
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
theorem ambientShortStationaryLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (hs:Measure.map (actualAmbientOrderEnvAdapted S s) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1)
    (hshort:ambientTaylorRate S p L*((t:ℝ)-(s:ℝ))≤1/2):
    Measure.map (actualAmbientOrderEnvAdapted S t) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=Measure.map (actualAmbientOrderEnvAdapted S t) μ
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hm:Measurable (actualAmbientOrderEnvAdapted S t):=(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hm.aemeasurable
  apply lineCylinderProbabilityExt ν (palmMeasure ρ hρ hρ1)
  intro A hA
  have hMA:=lineCylinderSet_measurable A hA
  obtain ⟨V,hV⟩:=hA
  obtain ⟨m,hm'⟩:=lineCylinderSupport_physical V A hV
  let F:=A.indicator (fun _=>(1:ℝ))
  have hF:orderPhysicalSupport (ambientRadius L m) F:=hm' L hL
  have hMF:Measurable F:=measurable_const.indicator hMA
  have hC:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈A <;> simp [h]
  have H:=ambientMean_shortStationary S hS ρ hρ hρ1 p hp hpos L hL hZ s t hst hs hshort m F hF hMF 1 hC
  unfold ambientMean palmMean at H
  rw [←integral_map hm.aemeasurable hMF.aestronglyMeasurable] at H
  change (∫η,F η ∂ν)=∫η,F η ∂palmMeasure ρ hρ hρ1 at H
  unfold F at H
  rw [integral_indicator hMA,integral_indicator hMA,integral_const,integral_const] at H
  simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  change (ν A).toReal=((palmMeasure ρ hρ hρ1) A).toReal at H
  have E:=congrArg ENNReal.ofReal H
  rwa [ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_toReal (measure_ne_top (palmMeasure ρ hρ hρ1) _)] at E
#print axioms ambientMean_shortStationary
#print axioms ambientShortStationaryLaw
end
end ASEP1D
