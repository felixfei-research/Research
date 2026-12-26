import NeutralFrohlichActualLongLpRadiusDerivative

/-! The literal long field's unit spatial gradient, represented by
a measurable profile defined off and across two harmless seams.
Interior plateau removes the origin, and exterior gradient decays
like r^{-3}; each component has true finite L² mass. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NeutralFrohlichGram

def fixedLongSpatial (l:Fin 3) (z:PhysSpace):ℝ :=
  coulombPrefactor*(-2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹-
    2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2-4*cutoffSecond (‖z‖^2))*⟪physBasis l,z⟫

theorem fixed_long_spatial_measurable (l:Fin 3):Measurable (fixedLongSpatial l) := by
  unfold fixedLongSpatial
  have hN:Measurable (fun z:PhysSpace=>‖z‖^2):=(continuous_norm.pow 2).measurable
  have hχ:=actual_unit_cutoff_contDiff.continuous.measurable.comp hN
  have hχ' := (actual_unit_cutoff_contDiff.continuous_deriv le_rfl).measurable.comp hN
  have hχ'' := cutoff_second_measurable.comp hN
  have hI : Measurable (fun z:PhysSpace=>⟪physBasis l,z⟫):=(innerSL ℝ (physBasis l)).continuous.measurable
  exact ((((hχ'.const_mul _).mul hN.inv).sub (((measurable_const.sub hχ).const_mul _).mul (hN.inv.pow_const 2))).sub (hχ''.const_mul _)).const_mul _ |>.mul hI

lemma fixed_long_spatial_inner_zero (l:Fin 3) (z:PhysSpace) (hz:‖z‖≤1/8):
    fixedLongSpatial l z=0 := by
  have ht:‖z‖^2<cutoffA:=(pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_lt (by norm_num [cutoffA])
  have hleft:∀ t<cutoffA,actualUnitCutoff t=1:=fun t h=>actual_unit_cutoff_left t h.le
  simp [fixedLongSpatial,hleft _ ht,cutoff_deriv_zero_on_open_plateau _ _ 1 hleft ht,cutoff_second_inner _ ht.le]

lemma fixed_long_spatial_outer (l:Fin 3) (z:PhysSpace) (hz:1≤‖z‖):
    fixedLongSpatial l z= -2*coulombPrefactor*((‖z‖^2)⁻¹)^2*⟪physBasis l,z⟫ := by
  have ht:cutoffB<‖z‖^2:=by unfold cutoffB;nlinarith only [hz,sq_nonneg (‖z‖-1)]
  have htail:∀ t>cutoffB,actualUnitCutoff t=0:=fun t h=>actual_unit_cutoff_right t h.le
  simp [fixedLongSpatial,htail _ ht,cutoff_deriv_zero_on_open_tail _ _ 0 htail ht,cutoff_second_exterior _ ht.le]
  ring
  <;> simp

theorem fixed_long_spatial_inner_bound (l:Fin 3)(z:PhysSpace)(hz:‖z‖≤1):
    |fixedLongSpatial l z|≤coulombPrefactor*(132*cutoffMass⁻¹+16384) := by
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hD:0≤cutoffMass⁻¹:=inv_nonneg.mpr cutoff_mass_pos.le
  by_cases h0:‖z‖≤1/8
  · rw [fixed_long_spatial_inner_zero l z h0,abs_zero]
    positivity
  have hn:0<‖z‖:=(by norm_num : (0:ℝ)<1/8).trans (lt_of_not_ge h0)
  have hsq:(1/64:ℝ)≤‖z‖^2:=by
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) (le_of_lt (lt_of_not_ge h0)) 2
    norm_num at h ⊢
    exact h
  have hv:(‖z‖^2)⁻¹≤64 := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/64) hsq
  have hv0:0≤(‖z‖^2)⁻¹:=by positivity
  have hv2:((‖z‖^2)⁻¹)^2≤4096:=by
    have h:=pow_le_pow_left₀ hv0 hv 2
    norm_num at h
    simpa only [inv_pow] using h
  have hχ:|1-actualUnitCutoff (‖z‖^2)|≤2:=by
    have h:=actual_unit_cutoff_between (‖z‖^2)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hχ':|deriv actualUnitCutoff (‖z‖^2)|≤cutoffMass⁻¹:=actual_unit_cutoff_deriv_bounded _
  have hχ'':|cutoffSecond (‖z‖^2)|≤cutoffMass⁻¹:=cutoff_second_abs_bound _
  have hco:|⟪physBasis l,z⟫|≤1:=(physBasis_inner_abs l z).trans hz
  let A:ℝ := -2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹
  let B:ℝ := 2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2
  let C:ℝ := 4*cutoffSecond (‖z‖^2)
  have hA:|A|≤128*cutoffMass⁻¹:=by
    unfold A
    simp only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg hv0]
    have h:=mul_le_mul hχ' hv hv0 hD
    nlinarith only [h]
  have hB:|B|≤16384:=by
    unfold B
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (sq_nonneg ((‖z‖^2)⁻¹))]
    have h:=mul_le_mul hχ hv2 (sq_nonneg _) (by norm_num : 0≤(2:ℝ))
    nlinarith only [h]
  have hC:|C|≤4*cutoffMass⁻¹:=by
    unfold C
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
    exact mul_le_mul_of_nonneg_left hχ'' (by norm_num)
  have hABC:|A-B-C|≤132*cutoffMass⁻¹+16384:=by
    have h1:=abs_sub A B
    have h2:=abs_sub (A-B) C
    linarith only [hA,hB,hC,h1,h2]
  change |coulombPrefactor*(A-B-C)*⟪physBasis l,z⟫|≤_
  rw [abs_mul,abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hABC hc) (abs_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left hco (by positivity)).trans_eq (mul_one _)

theorem fixed_long_spatial_outer_sq_bound (l:Fin 3)(z:PhysSpace)(hz:1≤‖z‖):
    ‖fixedLongSpatial l z‖^2≤4*coulombPrefactor^2*((‖z‖^2)⁻¹)^2 := by
  have hn:0<‖z‖:=(by norm_num : (0:ℝ)<1).trans_le hz
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hn2 : 1≤‖z‖^2:=by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hz 2
  rw [fixed_long_spatial_outer l z hz,Real.norm_eq_abs]
  have hA:|-2*coulombPrefactor*((‖z‖^2)⁻¹)^2*⟪physBasis l,z⟫|≤2*coulombPrefactor*((‖z‖^2)⁻¹)^2*‖z‖ := by
    simp only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg hc,abs_of_nonneg (sq_nonneg ((‖z‖^2)⁻¹))]
    exact mul_le_mul_of_nonneg_left (physBasis_inner_abs _ _) (by positivity)
  refine (pow_le_pow_left₀ (abs_nonneg _) hA 2).trans ?_
  have hE:(2*coulombPrefactor*((‖z‖^2)⁻¹)^2*‖z‖)^2=
      4*coulombPrefactor^2*((‖z‖^2)⁻¹)^3:=by field_simp [hn.ne'];ring
  rw [hE]
  have hInv:(‖z‖^2)⁻¹≤1:=inv_le_one_of_one_le₀ hn2
  rw [pow_succ]
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hInv (show 0≤4*coulombPrefactor^2*((‖z‖^2)⁻¹)^2 by positivity)])

theorem fixed_long_spatial_sq_integrable (l:Fin 3):
    Integrable (fun z=>‖fixedLongSpatial l z‖^2) volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  let C:=coulombPrefactor*(132*cutoffMass⁻¹+16384)
  have hm:Measurable (fun z=>‖fixedLongSpatial l z‖^2):=(fixed_long_spatial_measurable l).norm.pow_const 2
  have hK:MeasurableSet K:=Metric.isClosed_closedBall.measurableSet
  have hI : IntegrableOn (fun _:PhysSpace=>C^2) K volume := integrableOn_const (isCompact_closedBall (0:PhysSpace) 1).measure_ne_top
  have h1:IntegrableOn (fun z=>‖fixedLongSpatial l z‖^2) K volume := by
    apply hI.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK] with z hz
    have h:‖z‖≤1:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fixed_long_spatial_inner_bound l z h) 2
  have h2:IntegrableOn (fun z=>‖fixedLongSpatial l z‖^2) Kᶜ volume := by
    rw [←integrable_indicator_iff hK.compl]
    apply ((physical_radial_tail_square_integrable 1 (by norm_num)).const_mul (4*coulombPrefactor^2)).mono'
      (hm.indicator hK.compl).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    by_cases hz:z∈Kᶜ
    · have h:1<‖z‖:=lt_of_not_ge (show ¬‖z‖≤1 from fun h=>hz (by simpa [K,Metric.mem_closedBall,dist_zero_right] using h))
      rw [indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),indicator_of_mem (show ‖z‖∈Ioi (1:ℝ) from h)]
      exact fixed_long_spatial_outer_sq_bound l z h.le
    · rw [indicator_of_notMem hz,norm_zero]
      have hh:‖z‖≤1:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using (show z∈K from by simpa using hz)
      rw [indicator_of_notMem (show ‖z‖∉Ioi (1:ℝ) from not_lt_of_ge hh),mul_zero]
  rw [←integrableOn_univ,←union_compl_self K,integrableOn_union]
  exact ⟨h1,h2⟩

theorem actual_fixed_long_spatial_trace (R:ℝ) (hR:0<R) (a:PhysSpace)(l:Fin 3):
    Integrable (fun y=>‖scaledShortProfile R ((R⁻¹)^3) (fixedLongSpatial l) a y‖^2) volume ∧
      (∫ y,‖scaledShortProfile R ((R⁻¹)^3) (fixedLongSpatial l) a y‖^2)=
        (R⁻¹)^3*(∫ z,‖fixedLongSpatial l z‖^2) :=
  ⟨actual_scaled_profile_sq_integrable _ _ hR _ (fixed_long_spatial_sq_integrable l) a,
    actual_short_L_derivative_sq_scale _ hR _ a⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.fixed_long_spatial_measurable
#print axioms NeutralFrohlichGram.fixed_long_spatial_inner_bound
#print axioms NeutralFrohlichGram.fixed_long_spatial_outer_sq_bound
#print axioms NeutralFrohlichGram.fixed_long_spatial_sq_integrable
#print axioms NeutralFrohlichGram.actual_fixed_long_spatial_trace
