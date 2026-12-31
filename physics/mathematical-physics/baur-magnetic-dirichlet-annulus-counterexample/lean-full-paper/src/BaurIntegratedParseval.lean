import BaurPolarFourierEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1600000

theorem baur_integral_nonnegative_series {X:Type*} [MeasurableSpace X] {μ:Measure X}
    (F:ℤ→X→ℝ) (G:X→ℝ) (hF:∀ i,AEStronglyMeasurable (F i) μ)
    (hG:Integrable G μ)
    (hP:∀ᵐ x ∂μ,(∀ i,0≤F i x) ∧ Summable (fun i=>F i x) ∧ (∑' i,F i x)=G x):
    Summable (fun i:ℤ=>∫ x,F i x ∂μ) ∧
    (∑' i:ℤ,∫ x,F i x ∂μ)=∫ x,G x ∂μ := by
  have hFpos (i:ℤ):∀ᵐ x ∂μ,0≤F i x := hP.mono fun x hx=>hx.1 i
  have hFi (i:ℤ):Integrable (F i) μ := by
    apply hG.mono' (hF i)
    filter_upwards [hP] with x hx
    rw [Real.norm_of_nonneg (hx.1 i),←hx.2.2]
    exact hx.2.1.le_tsum i (fun j _=>hx.1 j)
  have hGpos : ∀ᵐ x ∂μ,0≤G x := hP.mono fun x hx=>hx.2.2 ▸ tsum_nonneg hx.1
  have H : (∑' i:ℤ,∫⁻ x,ENNReal.ofReal (F i x) ∂μ) = ∫⁻ x,ENNReal.ofReal (G x) ∂μ := by
    rw [←lintegral_tsum (fun i=>(hF i).aemeasurable.ennreal_ofReal)]
    apply lintegral_congr_ae
    filter_upwards [hP] with x hx
    rw [←ENNReal.ofReal_tsum_of_nonneg hx.1 hx.2.1,hx.2.2]
  have hN : (∑' i:ℤ,∫⁻ x,ENNReal.ofReal (F i x) ∂μ)≠⊤ := by
    rw [H]
    exact (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hGpos).2 hG
  have hE(i:ℤ):(∫ x,F i x ∂μ)=(∫⁻ x,ENNReal.ofReal (F i x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hFpos i) (hF i)
  constructor
  · simp_rw [hE]
    exact ENNReal.summable_toReal hN
  · simp_rw [hE]
    rw [←ENNReal.tsum_toReal_eq (fun i=>(lintegral_ofReal_ne_top_iff_integrable (hF i) (hFpos i)).2 (hFi i)),H]
    exact (integral_eq_lintegral_of_nonneg_ae hGpos hG.aestronglyMeasurable).symm

theorem baur_polar_integral_rect (l u:ℝ) (hl:0≤l) (hlu:l≤u) (g:ℂ→ℝ) (hg:Continuous g):
    (∫ z in actualAnnulus l u,g z)=∫ r in l..u,r*(∫ θ,g (actualPolarPoint r θ) ∂baurCircleMeasure) := by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u),←Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target,p.1 • (actualAnnulus l u).indicator g (Complex.polarCoord.symm p))=_
  rw [Complex.polarCoord_target]
  have E : EqOn (fun p:ℝ×ℝ=>p.1 • (actualAnnulus l u).indicator g (Complex.polarCoord.symm p))
      (fun p:ℝ×ℝ=>(Ioo l u).indicator (fun r=>r*g (actualPolarPoint r p.2)) p.1)
      (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    dsimp only
    have hn:‖Complex.polarCoord.symm p‖=p.1:=by rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
    have hmem:Complex.polarCoord.symm p∈actualAnnulus l u ↔ p.1∈Ioo l u:=by
      change ‖Complex.polarCoord.symm p‖∈Ioo l u ↔ p.1∈Ioo l u
      rw [hn]
    by_cases h:p.1∈Ioo l u
    · rw [Set.indicator_of_mem (hmem.mpr h),Set.indicator_of_mem h,actual_polar_point_eq]
      rfl
    · rw [Set.indicator_of_notMem (fun hz=>h (hmem.mp hz)),Set.indicator_of_notMem h]
      simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) E]
  have hEq : (fun p:ℝ×ℝ=>(Ioo l u).indicator (fun r=>r*g (actualPolarPoint r p.2)) p.1) =
      (Ioo l u ×ˢ (Set.univ:Set ℝ)).indicator (fun p:ℝ×ℝ=>p.1*g (actualPolarPoint p.1 p.2)) := by
    funext p
    by_cases h:p.1∈Ioo l u <;> simp [h,Set.indicator_of_mem,Set.indicator_of_notMem]
  rw [hEq,setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have hset : (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Ioo l u ×ˢ (Set.univ:Set ℝ)) =
      Ioo l u ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    constructor
    · exact fun h=>⟨h.2.1,h.1.2⟩
    · exact fun h=>⟨⟨hl.trans_lt h.1.1,h.2⟩,⟨h.1,mem_univ _⟩⟩
  rw [hset]
  change (∫ p:ℝ×ℝ in Ioo l u ×ˢ Ioo (-Real.pi) Real.pi,p.1*g (actualPolarPoint p.1 p.2) ∂((volume:Measure ℝ).prod (volume:Measure ℝ))) = _
  rw [←Measure.prod_restrict]
  have hCont : Continuous (fun p:ℝ×ℝ=>p.1*g (actualPolarPoint p.1 p.2)) :=
    continuous_fst.mul (hg.comp baur_polar_point_smooth.continuous)
  have hInt : Integrable (fun p:ℝ×ℝ=>p.1*g (actualPolarPoint p.1 p.2))
      ((volume.restrict (Ioo l u)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hCont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [MeasureTheory.integral_prod _ hInt,intervalIntegral.integral_of_le hlu,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only

  rw [MeasureTheory.integral_const_mul]
  unfold baurCircleMeasure
  rw [integral_Ioc_eq_integral_Ioo]

#print axioms baur_integral_nonnegative_series
#print axioms baur_polar_integral_rect
end BaurAnnulus
