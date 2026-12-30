import ASEP1DHeightLabHitBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightSpatialBad (ρ:ℝ) (V:Finset ℤ) (a:ℝ) (η:ℤ→Bool):ℝ:=
  if a≤|∑r∈V,labCenteredOcc ρ η r| then 1 else 0
theorem heightSpatialBad_measurable (ρ:ℝ) (V:Finset ℤ) (a:ℝ):Measurable (heightSpatialBad ρ V a):=
  Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp (Finset.measurable_sum V fun r _=>labCenteredOcc_measurable ρ r))) measurable_const measurable_const
theorem heightSpatialBad_bound (ρ:ℝ) (V:Finset ℤ) (a:ℝ) (η:ℤ→Bool):0≤heightSpatialBad ρ V a η ∧ heightSpatialBad ρ V a η≤1:=by unfold heightSpatialBad;split_ifs <;> norm_num
theorem heightSpatialBad_support (ρ:ℝ) (V:Finset ℤ) (a:ℝ) (R:ℤ) (hV:∀r∈V,|r|≤R):labPhysicalSupport R (heightSpatialBad ρ V a):=by
  intro η ξ h
  unfold heightSpatialBad
  have H:(∑r∈V,labCenteredOcc ρ η r)=∑r∈V,labCenteredOcc ρ ξ r:=by
    apply Finset.sum_congr rfl
    intro r hr
    unfold labCenteredOcc labOccReal
    rw [h r (hV r hr)]
  rw [H]
theorem heightSpatialBad_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (l a:ℝ) (hl:0<l) (hl1:l≤1):
    (∫η,heightSpatialBad ρ V a η∂palmMeasure ρ hρ hρ1)≤2*Real.exp ((V.card:ℝ)*l^2-l*a):=by
  let U:={η:ℤ→Bool|a≤|∑r∈V,labCenteredOcc ρ η r|}
  have hU:MeasurableSet U:=measurableSet_le measurable_const (continuous_abs.measurable.comp (Finset.measurable_sum V fun r _=>labCenteredOcc_measurable ρ r))
  have he:heightSpatialBad ρ V a=U.indicator (fun _=>1):=by funext η;simp [heightSpatialBad,U,Set.indicator]
  rw [he,integral_indicator hU,setIntegral_const,smul_eq_mul,mul_one]
  have H:=labCenteredExp_absTail ρ hρ hρ1 V l a hl hl1
  change (palmMeasure ρ hρ hρ1) U≤_ at H
  exact (ENNReal.toReal_mono (by finiteness) H).trans_eq (ENNReal.toReal_ofReal (by positivity))
theorem actualHeightSpatial_allTimeTail (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (x y:ℤ) (hxy:x≤y) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (hx:|x|≤R) (hy:|y|≤R) (hZ:∀z∈S,|z|≤L) (T:NNReal) (l a:ℝ) (hl:0<l) (hl1:l≤1):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|∃t:NNReal,t≤T∧a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}≤
      ENNReal.ofReal ((1+2*(T:ℝ)*heightLabVariationRate S p R L)*2*Real.exp (((y:ℝ)-x)*l^2-l*a)):=by
  let V:=Finset.Ioc x y
  let F:=heightSpatialBad ρ V a
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hV:∀r∈V,|r|≤R:=by
    intro r hr
    have h:=Finset.mem_Ioc.mp hr
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1,h.1],h.2.trans (abs_le.mp hy).2⟩
  have H:=heightLabCylinder_hitBound S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F
    (heightSpatialBad_support ρ V a R hV) (heightSpatialBad_measurable ρ V a) (heightSpatialBad_bound ρ V a) T
  have hsub:∀ᵐω∂μ,ω∈{ω|∃t:NNReal,t≤T∧a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}→
      ω∈{ω|∃t:NNReal,t≤T∧1≤F (actualLabOccupation S ω t)}:=by
    filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with ω hω
    rintro ⟨t,ht,hh⟩
    rw [hω x y hxy t,abs_neg] at hh
    exact ⟨t,ht,by unfold F heightSpatialBad;rw [if_pos hh]⟩
  apply (mul_le_mul_left' (measure_mono_ae hsub) _).trans
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  have HM:=heightSpatialBad_mean ρ hρ hρ1 V l a hl hl1
  have hcard:(V.card:ℝ)=(y:ℝ)-x:=by unfold V;rw [Int.card_Ioc];exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hxy)
  rw [hcard] at HM
  have hRate:0≤heightLabVariationRate S p R L:=mul_nonneg (Finset.sum_nonneg fun i _=>hp _) (Nat.cast_nonneg _)
  have HH:=mul_le_mul_of_nonneg_left HM (show 0≤1+2*(T:ℝ)*heightLabVariationRate S p R L by positivity)
  convert HH using 1 <;> ring
#print axioms heightSpatialBad_mean
#print axioms actualHeightSpatial_allTimeTail
end
end ASEP1D
