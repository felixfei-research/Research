import ASEP1DHeightLabVariationStatic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightLabCylinder_variationDominatesAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (T:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,t≤T→
      |actualLabCylinder S F a t-actualLabCylinder S F a 0|≤labJumpTotal S F abs a 0 T:=by
  filter_upwards [actualLabCylinderJumpTimes_finiteAE S hS ρ hρ hρ1 p hp R F hF,actualLabCylinderJumpSumAE S hS ρ hρ hρ1 p hp R F hF] with a hf hs
  intro t ht
  rw [hs 0 t (zero_le _) (hf t)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold labJumpTotal
  rw [dif_pos (hf T)]
  have hsub:(hf t).toFinset⊆(hf T).toFinset:=by
    intro v hv
    obtain ⟨hvt,hj⟩:=(Set.Finite.mem_toFinset _).mp hv
    exact (Set.Finite.mem_toFinset _).mpr ⟨hvt.trans ht,hj⟩
  calc
    _≤∑v∈(hf t).toFinset,if 0<v∧v≤T then |actualLabCylinder S F a v-labCylinderBefore S F a v| else 0:=by
      apply Finset.sum_le_sum
      intro v hv
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 ⟨h1.1,h1.2.trans ht⟩)
      · rw [abs_zero];exact abs_nonneg _
      · simp
    _≤_:=by apply Finset.sum_le_sum_of_subset_of_nonneg hsub;intro v hv hn;split_ifs <;> positivity
theorem heightLabCylinder_variation_nonneg (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (T:NNReal):
    0≤labJumpTotal S F abs a 0 T:=by
  unfold labJumpTotal
  split_ifs with h
  · apply Finset.sum_nonneg
    intro v hv
    split_ifs <;> positivity
  · rfl
theorem heightLabCylinder_hitBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hFS:labPhysicalSupport R F) (hFM:Measurable F) (hF:∀η,0≤F η∧F η≤1) (T:NNReal):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧1≤F (actualLabOccupation S a t)}≤
      ENNReal.ofReal ((1+2*(T:ℝ)*heightLabVariationRate S p R L)*(∫η,F η∂palmMeasure ρ hρ hρ1)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=fun a=>F (actualLabOccupation S a 0)+labJumpTotal S F abs a 0 T
  have hFabs:∀η,|F η|≤1:=fun η=>by rw [abs_of_nonneg (hF η).1];exact (hF η).2
  have hG0:∀a,0≤G a:=fun a=>add_nonneg (hF _).1 (heightLabCylinder_variation_nonneg S F a T)
  have hFI:Integrable (fun a=>F (actualLabOccupation S a 0)) μ:=by
    have Hm:Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>((a,0):PathTime S)):=measurable_id.prodMk measurable_const
    have H:= (actualLabOccupation_jointMeasurable S).comp Hm
    change Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>actualLabOccupation S a 0) at H
    exact Integrable.of_bound (hFM.comp H).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hFabs _)
  have hVI:=labJumpVariation_integrable S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hFS hFM 1 hFabs 0 T (zero_le _)
  have hGI:Integrable G μ:=hFI.add hVI
  have hsub:∀ᵐa∂μ,a∈{a|∃t:NNReal,t≤T∧1≤F (actualLabOccupation S a t)}→a∈{a|1≤G a}:=by
    filter_upwards [heightLabCylinder_variationDominatesAE S hS ρ hρ hρ1 p hp R F hFS T] with a ha
    rintro ⟨t,ht,H⟩
    have HH:=ha t ht
    change |F (actualLabOccupation S a t)-F (actualLabOccupation S a 0)|≤_ at HH
    change 1≤G a
    unfold G
    linarith [le_abs_self (F (actualLabOccupation S a t)-F (actualLabOccupation S a 0))]
  have hMarkov:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hG0) hGI 1
  rw [one_mul] at hMarkov
  have hFmean:=particleLab_nonnegMeanBound S hS hSym ρ hρ hρ1 p hp hpos 0 F hFM 1 hF
  have hVmean:=actualLabCylinder_variationMean S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hFS hFM 1 hFabs 0 T (zero_le _)
  have hRate:=particleLab_nonnegIntegratedMeanBound S hS hSym ρ hρ hρ1 p hp hpos T (labTransformedGenerator S p F abs R L)
    (labTransformedGenerator_measurable S p F hFM abs continuous_abs.measurable R L) (2*heightLabVariationRate S p R L)
    (heightLabVariationRate_bound S p hp R L F hF)
  have hStatic:=heightLabVariation_staticMean S hS p hp R L ρ hρ hρ1 F hFM hF
  simp only [NNReal.coe_zero] at hVmean
  rw [←hVmean] at hRate
  have H:=hRate.trans (mul_le_mul_of_nonneg_left hStatic (NNReal.coe_nonneg T))
  have hGmean:ρ*(∫a,G a∂μ)≤(1+2*(T:ℝ)*heightLabVariationRate S p R L)*(∫η,F η∂palmMeasure ρ hρ hρ1):=by
    unfold G
    rw [integral_add hFI hVI]
    nlinarith only [hFmean,H]
  have HH:ρ*μ.real {a|1≤G a}≤_ :=(mul_le_mul_of_nonneg_left hMarkov hρ.le).trans hGmean
  have HH':=ENNReal.ofReal_le_ofReal HH
  rw [ENNReal.ofReal_mul hρ.le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at HH'
  exact (mul_le_mul_left' (measure_mono_ae hsub) _).trans HH'
#print axioms heightLabCylinder_hitBound
end
end ASEP1D
