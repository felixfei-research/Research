import ASEP1DLabTaylorDifference
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labCylinderSupport_physical (V:Finset ℤ) (A:Set (ℤ→Bool)) (hA:∀η ξ:ℤ→Bool,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A)):
    ∃m:ℕ,∀L:ℤ,1≤L → labPhysicalSupport (2*L*m) (A.indicator fun _=>(1:ℝ)):=by
  let m:=(∑x∈V,x.natAbs)+1
  refine ⟨m,fun L hL η ξ h=>?_⟩
  have he:∀x∈V,η x=ξ x:=by
    intro x hx
    have hbound:x.natAbs≤m:=((Finset.single_le_sum (f:=fun x:ℤ=>x.natAbs) (fun _ _=>Nat.zero_le _) hx)).trans (Nat.le_succ _)
    have H:|x|≤(m:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast hbound
    have H':|x|≤2*L*m:=by nlinarith [Int.natCast_nonneg m]
    exact h x H'
  have hh:=hA η ξ he
  by_cases hη:η∈A
  · rw [Set.indicator_of_mem hη,Set.indicator_of_mem (hh.mp hη)]
  · rw [Set.indicator_of_notMem hη,Set.indicator_of_notMem (fun H=>hη (hh.mpr H))]
theorem labMixtureMean_shortStationary (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (hs:Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ s) (labMixtureLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1)
    (hshort:ambientTaylorRate S p L*((t:ℝ)-(s:ℝ))≤1/2)
    (m:ℕ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport (ambientRadius L m) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    labMixtureMean S ρ hρ hρ1 p hp F t=palmMean ρ hρ hρ1 F:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hδ:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have H:∀n:ℕ,|labMixtureMean S ρ hρ hρ1 p hp F t-palmMean ρ hρ hρ1 F|≤2*C*(3:ℝ)^m*(3/4:ℝ)^n:=by
    intro n
    apply (labMixtureMean_taylorBound S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s hs n m F hF hM C hC t hst).trans
    change 2*C*B^n*ambientTaylorCoeff m n*((t:ℝ)-(s:ℝ))^n≤_
    calc
      _=2*C*(ambientTaylorCoeff m n*(B*((t:ℝ)-(s:ℝ)))^n):=by rw [mul_pow];ring
      _≤2*C*(ambientTaylorCoeff m n*(1/2:ℝ)^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le hδ) hshort n) (ambientTaylorCoeff_nonneg m n)) (by positivity)
      _≤2*C*((3:ℝ)^m*(3/4:ℝ)^n):=mul_le_mul_of_nonneg_left (ambientTaylorCoeff_geometric_bound m n) (by positivity)
      _=_:=by ring
  have hlim:Tendsto (fun n:ℕ=>2*C*(3:ℝ)^m*(3/4:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2*C*(3:ℝ)^m)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num: (3/4:ℝ)<1))
  have hh:|labMixtureMean S ρ hρ hρ1 p hp F t-palmMean ρ hρ hρ1 F|≤0:=by
    by_contra! h
    obtain ⟨n,hn⟩:=((tendsto_order.mp hlim).2 _ h).exists
    exact (not_lt_of_ge (H n)) hn
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
theorem labShortStationaryLaw (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (hs:Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ s) (labMixtureLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1)
    (hshort:ambientTaylorRate S p L*((t:ℝ)-(s:ℝ))≤1/2):
    Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ t) (labMixtureLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let ν:=Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ t) μ
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  have hm:Measurable (fun ζ:NNReal→ℤ→Bool=>ζ t):=measurable_pi_apply t
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hm.aemeasurable
  apply lineCylinderProbabilityExt ν (palmMeasure ρ hρ hρ1)
  intro A hA
  have hMA:=lineCylinderSet_measurable A hA
  obtain ⟨V,hV⟩:=hA
  obtain ⟨m,hm'⟩:=labCylinderSupport_physical V A hV
  let F:=A.indicator (fun _=>(1:ℝ))
  have hF:labPhysicalSupport (ambientRadius L m) F:=hm' L hL
  have hMF:Measurable F:=measurable_const.indicator hMA
  have hC:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈A <;> simp [h]
  have H:=labMixtureMean_shortStationary S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst hs hshort m F hF hMF 1 hC
  unfold labMixtureMean palmMean at H
  rw [←integral_map hm.aemeasurable hMF.aestronglyMeasurable] at H
  change (∫η,F η ∂ν)=∫η,F η ∂palmMeasure ρ hρ hρ1 at H
  unfold F at H
  rw [integral_indicator hMA,integral_indicator hMA,integral_const,integral_const] at H
  simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  change (ν A).toReal=((palmMeasure ρ hρ hρ1) A).toReal at H
  have E:=congrArg ENNReal.ofReal H
  rwa [ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_toReal (measure_ne_top (palmMeasure ρ hρ hρ1) _)] at E
#print axioms labCylinderSupport_physical
#print axioms labMixtureMean_shortStationary
#print axioms labShortStationaryLaw
end
end ASEP1D
