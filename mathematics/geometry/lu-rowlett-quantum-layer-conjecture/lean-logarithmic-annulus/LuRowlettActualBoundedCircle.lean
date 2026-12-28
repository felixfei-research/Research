import LuRowlettActualPolarLoop
open MeasureTheory Filter Set Real Metric ENNReal
open scoped ENNReal
namespace LuRowlettLogPotential
noncomputable section

def annularMass (a:ℂ→ℝ) := ∫⁻ w in annulus,ENNReal.ofReal (a w)

theorem polarLoopAverage (a:ℂ→ℝ) (ha:Measurable a) (hn:∀ w,0≤a w) :
    (∫⁻ ρ in annularRadialSet,polarLoopLength a ρ)≤
    annularMass a+volume annulus := by
  have hm:Measurable (fun w=>ENNReal.ofReal (Real.sqrt (a w))):=
    measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ha)
  have he:(∫⁻ ρ in annularRadialSet,polarLoopLength a ρ)=
      ∫⁻ w in annulus,ENNReal.ofReal (Real.sqrt (a w)):=by
    rw [←polarAnnularIntegral _ hm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet annularRadialSet from measurableSet_Ioo)] with ρ hρ
    unfold polarLoopLength
    apply lintegral_congr
    intro θ
    rw [ENNReal.ofReal_mul (show 0≤ρ from (zero_lt_one.trans hρ.1).le)]
  rw [he]
  calc
    _≤∫⁻ w in annulus,ENNReal.ofReal (a w)+1:=by
      apply lintegral_mono
      intro w
      have hs:Real.sqrt (a w)≤a w+1:=(Real.sqrt_le_iff).2 ⟨add_nonneg (hn w) zero_le_one,by nlinarith [sq_nonneg (a w)]⟩
      exact (ENNReal.ofReal_le_ofReal hs).trans_eq (by rw [ENNReal.ofReal_add (hn w) zero_le_one,ENNReal.ofReal_one])
    _=_:=by rw [lintegral_add_left (show Measurable (fun w=>ENNReal.ofReal (a w)) from measurable_ofReal.comp ha),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,annularMass]

theorem boundedPolarCircle (a:ℂ→ℝ) (ha:Measurable a) (hn:∀ w,0≤a w)
    (M:ℝ≥0∞) (hM:M<⊤) (hbound:annularMass a+volume annulus≤M) :
    ∃ ρ∈annularRadialSet,polarLoopLength a ρ≤M+1 := by
  by_contra! hall
  have hlo:(M+1)≤∫⁻ ρ in annularRadialSet,polarLoopLength a ρ:=by
    have hconst:(∫⁻ ρ in annularRadialSet,M+1)=M+1:=by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,annularRadialSet,Real.volume_Ioo]
      norm_num
    rw [←hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet annularRadialSet from measurableSet_Ioo)] with ρ hρ
    exact (hall ρ hρ).le
  have hbad:M+1≤M:=hlo.trans ((polarLoopAverage a ha hn).trans hbound)
  exact (not_le_of_gt (ENNReal.lt_add_right hM.ne (by simp))) hbad

#print axioms polarLoopAverage
#print axioms boundedPolarCircle
end
end LuRowlettLogPotential
