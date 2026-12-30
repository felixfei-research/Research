import ASEP1DLabCenteredExp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labCenteredExp_tail (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (l a:ℝ) (hl:|l|≤1):
    (palmMeasure ρ hρ hρ1).real {η|a≤l*(∑x∈V,labCenteredOcc ρ η x)}≤Real.exp ((V.card:ℝ)*l^2-a):=by
  let μ:=palmMeasure ρ hρ hρ1
  let f:=fun η=>Real.exp (l*(∑x∈V,labCenteredOcc ρ η x))
  have hf:Integrable f μ:=labCenteredExp_integrable ρ hρ hρ1 V l
  have H:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun η=>show 0≤f η from Real.exp_nonneg _) hf (Real.exp a)
  have he:{η|Real.exp a≤f η}={η|a≤l*(∑x∈V,labCenteredOcc ρ η x)}:=by
    ext η
    simp [f,Real.exp_le_exp]
  rw [he] at H
  have H':=H.trans (labCenteredExp_product ρ hρ hρ1 V l hl)
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos a)).mpr (by simpa [mul_comm] using H')
theorem labCenteredExp_absTail (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (l a:ℝ) (hl:0<l) (hl1:l≤1):
    (palmMeasure ρ hρ hρ1) {η|a≤|∑x∈V,labCenteredOcc ρ η x|}≤
      ENNReal.ofReal (2*Real.exp ((V.card:ℝ)*l^2-l*a)):=by
  let μ:=palmMeasure ρ hρ hρ1
  let F:=fun η=>∑x∈V,labCenteredOcc ρ η x
  let U:={η|l*a≤l*F η}
  let W:={η|l*a≤(-l)*F η}
  have hU:=labCenteredExp_tail ρ hρ hρ1 V l (l*a) (by rwa [abs_of_pos hl])
  have hW:=labCenteredExp_tail ρ hρ hρ1 V (-l) (l*a) (by rwa [abs_neg,abs_of_pos hl])
  rw [neg_sq] at hW
  have hsub:{η|a≤|F η|}⊆U∪W:=by
    intro η h
    change a≤|F η| at h
    rw [le_abs] at h
    rcases h with h|h
    · exact Or.inl (mul_le_mul_of_nonneg_left h hl.le)
    · right
      change l*a≤(-l)*F η
      nlinarith only [mul_le_mul_of_nonneg_left h hl.le]
  have H:μ.real {η|a≤|F η|}≤2*Real.exp ((V.card:ℝ)*l^2-l*a):=by
    have h:= (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le U W)
    change μ.real U≤_ at hU
    change μ.real W≤_ at hW
    linarith
  change μ {η|a≤|F η|}≤_
  rw [←ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
  exact ENNReal.ofReal_le_ofReal H
theorem particleLab_fixedTimeEventDominated (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (U:Set (ℤ→Bool)) (hU:MeasurableSet U):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|actualLabOccupation S a t∈U}≤(palmMeasure ρ hρ hρ1) U:=by
  let ν:=labMixtureLaw S ρ hρ hρ1 p hp
  let W:={a:LabTrajectory|a t∈U}
  have hW:MeasurableSet W:=(measurable_pi_apply t) hU
  have H:=particleLabLaw_dominated S ρ hρ hρ1 p hp
  have h:=H W
  rw [Measure.smul_apply,Measure.map_apply (labTrajectory_measurable S) hW] at h
  have he:=labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos t
  have h' := congrArg (fun m:Measure (ℤ→Bool)=>m U) he
  change (Measure.map (fun ζ:LabTrajectory=>ζ t) ν) U=(palmMeasure ρ hρ hρ1) U at h'
  rw [Measure.map_apply (measurable_pi_apply t) hU] at h'
  change ν W=_ at h'
  change ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|actualLabOccupation S a t∈U}≤ν W at h
  exact h.trans_eq h'
theorem actualHeightSpatial_tail (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (x y:ℤ) (hxy:x≤y) (t:NNReal) (l a:ℝ) (hl:0<l) (hl1:l≤1):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}≤
      ENNReal.ofReal (2*Real.exp (((y:ℝ)-x)*l^2-l*a)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let V:=Finset.Ioc x y
  let U:={η|a≤|∑r∈V,labCenteredOcc ρ η r|}
  have hU:MeasurableSet U:=measurableSet_le measurable_const (continuous_abs.measurable.comp (Finset.measurable_sum V fun r _=>labCenteredOcc_measurable ρ r))
  have he:{ω|a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}=ᵐ[μ]{ω|actualLabOccupation S ω t∈U}:=by
    filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with ω hω
    apply propext
    change (a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|)↔a≤|∑r∈V,labCenteredOcc ρ (actualLabOccupation S ω t) r|
    rw [hω x y hxy t,abs_neg]
  rw [measure_congr he]
  have H:=particleLab_fixedTimeEventDominated S hS hSym ρ hρ hρ1 p hp hpos t U hU
  apply H.trans
  have H':=labCenteredExp_absTail ρ hρ hρ1 V l a hl hl1
  have hV:(V.card:ℝ)=(y:ℝ)-x:=by
    unfold V
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hxy)
  rw [hV] at H'
  exact H'
#print axioms labCenteredExp_tail
#print axioms labCenteredExp_absTail
#print axioms particleLab_fixedTimeEventDominated
#print axioms actualHeightSpatial_tail
end
end ASEP1D
