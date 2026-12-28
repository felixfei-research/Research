import LuRowlettActualPolarGradient
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

abbrev polarAnnulusRectangleMeasure:=rectangleMeasure 1 2 (-Real.pi) Real.pi

theorem actualAnnularPolarIntegral (F:ℂ→ℝ):
    (∫ w in annulus,F w)=∫ p,p.1*actualPolarPullback F p ∂polarAnnulusRectangleMeasure := by
  rw [←integral_indicator annulusMeasurable,←Complex.integral_comp_polarCoord_symm]
  let P:=Ioo (1:ℝ) 2×ˢ Ioo (-Real.pi) Real.pi
  have hs:P⊆polarCoord.target:=by
    rw [polarCoord_target]
    exact prod_mono (fun r hr=>show 0<r from by linarith [hr.1]) (subset_refl _)
  have he:∀ p∈polarCoord.target,Complex.polarCoord.symm p∈annulus ↔ p∈P:=by
    intro p hp
    have hr:0<p.1:=by rw [polarCoord_target] at hp;exact hp.1
    rw [show Complex.polarCoord.symm p∈annulus ↔ 1<‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖<2 from Iff.rfl,
      Complex.norm_polarCoord_symm,abs_of_pos hr]
    change _↔ (p.1∈Ioo 1 2 ∧ p.2∈Ioo (-Real.pi) Real.pi)
    rw [polarCoord_target] at hp
    exact ⟨fun h=>⟨h,hp.2⟩,And.left⟩
  have hI: (∫ p in polarCoord.target,p.1 • annulus.indicator F (Complex.polarCoord.symm p))=
      ∫ p in polarCoord.target,P.indicator (fun p=>p.1*actualPolarPullback F p) p :=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    by_cases h:p∈P
    · rw [indicator_of_mem ((he p hp).mpr h),indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (fun hn=>h ((he p hp).mp hn)),indicator_of_notMem h,smul_zero]
  rw [hI,integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),inter_eq_left.mpr hs]
  change (∫ p in P,p.1*actualPolarPullback F p ∂((volume:Measure ℝ).prod volume))=_
  rw [←Measure.prod_restrict]

theorem closedAnnulusCompact:IsCompact closedAnnulus:=by
  have hc:IsClosed closedAnnulus:=isClosed_le continuous_const continuous_norm |>.inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset hc (fun w hw=>by simpa [mem_closedBall] using hw.2)

theorem annulusSubsetClosedAnnulus:annulus⊆closedAnnulus:=fun _ hw=>⟨hw.1.le,hw.2.le⟩

theorem continuousAnnularMemLp (F:ℂ→ℝ) (hF:ContinuousOn F closedAnnulus):
    MemLp F 2 annulusMeasure := by
  have hC:IntegrableOn (fun w=>‖F w‖^2) closedAnnulus volume:=
    ContinuousOn.integrableOn_compact closedAnnulusCompact (hF.norm.pow 2)
  apply (integrable_norm_rpow_iff ((hF.mono annulusSubsetClosedAnnulus).aestronglyMeasurable annulusMeasurable)
    (by norm_num) (by norm_num)).1
  simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hC.mono_set annulusSubsetClosedAnnulus

theorem polarRectangleAE:∀ᵐ p∂polarAnnulusRectangleMeasure,p∈Ioo (1:ℝ) 2×ˢ Ioo (-Real.pi) Real.pi:=by
  unfold polarAnnulusRectangleMeasure rectangleMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem actualAnnularMeasurePositive:0<annulusMeasure.real univ:=by
  rw [show annulusMeasure=volume.restrict annulus from rfl,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Measure.real_def]
  exact ENNReal.toReal_pos (ne_of_gt (LuRowlettActual.open_annulus.measure_pos volume annulusNonempty)) annulusFinite

theorem polarIntegralWeightBounds (g:ℝ×ℝ→ℝ) (hg:Integrable g polarAnnulusRectangleMeasure)
    (hn:∀ᵐ p∂polarAnnulusRectangleMeasure,0≤g p) :
    Integrable (fun p=>p.1*g p) polarAnnulusRectangleMeasure ∧
    ((∫ p,g p ∂polarAnnulusRectangleMeasure)≤∫ p,p.1*g p ∂polarAnnulusRectangleMeasure) ∧
    ((∫ p,p.1*g p ∂polarAnnulusRectangleMeasure)≤2*(∫ p,g p ∂polarAnnulusRectangleMeasure)) := by
  have hm:∀ᵐ p∂polarAnnulusRectangleMeasure,1≤p.1 ∧ p.1≤2:=polarRectangleAE.mono (fun _ hp=>⟨hp.1.1.le,hp.1.2.le⟩)
  have hI:Integrable (fun p=>p.1*g p) polarAnnulusRectangleMeasure:=by
    apply (hg.const_mul 2).mono' (continuous_fst.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [hm,hn] with p hp hgp
    change ‖p.1*g p‖≤2*g p
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith [hp.1]) hgp)]
    exact mul_le_mul_of_nonneg_right hp.2 hgp
  refine ⟨hI,integral_mono_ae hg hI ?_,?_⟩
  · filter_upwards [hm,hn] with p hp hgp
    exact le_mul_of_one_le_left hgp hp.1
  · rw [←integral_const_mul]
    exact integral_mono_ae hI (hg.const_mul 2) ((hm.and hn).mono fun p hp=>mul_le_mul_of_nonneg_right hp.1.2 hp.2)

#print axioms actualAnnularPolarIntegral
#print axioms polarIntegralWeightBounds
end
end LuRowlettLogPotential
