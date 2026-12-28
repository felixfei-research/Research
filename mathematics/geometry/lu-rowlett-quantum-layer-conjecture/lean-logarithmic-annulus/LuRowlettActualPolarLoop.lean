import LuRowlettActualMetricSmoothing
open MeasureTheory Filter Set Real Metric ENNReal
open scoped ENNReal
namespace LuRowlettLogPotential
noncomputable section

def annularRadialSet : Set ℝ := Ioo 1 2
def fullAngleSet : Set ℝ := Ioo (-Real.pi) Real.pi

def polarPoint (ρ θ:ℝ) : ℂ := Complex.polarCoord.symm (ρ,θ)

def polarLoopLength (a:ℂ→ℝ) (ρ:ℝ) :=
  ∫⁻ θ in fullAngleSet,ENNReal.ofReal (ρ*Real.sqrt (a (polarPoint ρ θ)))

theorem polarPointMeasurable : Measurable (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  unfold polarPoint
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

theorem polarAnnularIntegral (a:ℂ→ℝ≥0∞) (ha:Measurable a) :
    (∫⁻ ρ in annularRadialSet,∫⁻ θ in fullAngleSet,ENNReal.ofReal ρ*a (polarPoint ρ θ)) =
    ∫⁻ w in annulus,a w := by
  let P:Set (ℝ×ℝ):=annularRadialSet ×ˢ fullAngleSet
  have hp:MeasurableSet P:=measurableSet_Ioo.prod measurableSet_Ioo
  let g:=fun p : ℝ × ℝ => ENNReal.ofReal p.1*a (polarPoint p.1 p.2)
  have hg:Measurable g:= (measurable_ofReal.comp measurable_fst).mul (ha.comp polarPointMeasurable)
  have hprod := lintegral_prod (μ:=volume.restrict annularRadialSet)
    (ν:=volume.restrict fullAngleSet) g hg.aemeasurable
  rw [←hprod,Measure.prod_restrict]
  rw [←lintegral_indicator annulusMeasurable,←Complex.lintegral_comp_polarCoord_symm]
  have hsubset:P⊆polarCoord.target:=by
    intro p hp
    rw [polarCoord_target]
    have h1:1<p.1:=hp.1.1
    exact ⟨lt_trans zero_lt_one h1,hp.2⟩
  have hI:(∫⁻ p in P,g p)=∫⁻ p in polarCoord.target,P.indicator g p := by
    rw [lintegral_indicator hp,Measure.restrict_restrict hp,Set.inter_eq_left.mpr hsubset]
  change (∫⁻ p in P,g p)=_
  rw [hI]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hpt
  have hρ:0<p.1:=by simpa [polarCoord_target] using hpt.1
  have he:Complex.polarCoord.symm p∈annulus ↔ p∈P:=by
    rw [show Complex.polarCoord.symm p∈annulus ↔ 1<‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖<2 from Iff.rfl,
      Complex.norm_polarCoord_symm,abs_of_pos hρ]
    exact ⟨fun h=>⟨h,hpt.2⟩,fun h=>h.1⟩
  by_cases h:p∈P
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h)]; rfl
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show Complex.polarCoord.symm p∉annulus from fun hn=>h (he.mp hn))]; simp

#print axioms polarAnnularIntegral
end
end LuRowlettLogPotential
