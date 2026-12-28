import LuRowlettActualAnnularAnalyticContradiction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Uniform line-segment difference bound on a bounded real interval. -/
theorem actualIntervalDifferenceSquareBound (g d:ℝ→ℝ) (a b:ℝ) (hab:a≤b)
    (hd:ContinuousOn d (Icc a b))
    (hder:∀ x∈Icc a b,HasDerivAt g (d x) x)
    (x y:ℝ) (hx:x∈Icc a b) (hy:y∈Icc a b):
    ‖g x-g y‖^2≤(b-a)*(∫ t in Ioo a b,‖d t‖^2) := by
  let m:Measure ℝ:=volume.restrict (Ioo a b)
  letI:IsFiniteMeasure m:=⟨by simp [m,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioo]⟩
  have hdC:MemLp d 2 (volume.restrict (Icc a b)):=by
    have hi:IntegrableOn (fun t=>‖d t‖^2) (Icc a b) volume:=
      ContinuousOn.integrableOn_compact isCompact_Icc (hd.norm.pow 2)
    apply (integrable_norm_rpow_iff (hd.aestronglyMeasurable measurableSet_Icc) (by norm_num) (by norm_num)).1
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hi
  have hdM:MemLp d 2 m:=hdC.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hC:=cauchyIntegralProducts (m:=m) (fun _=>1) d (memLp_const 1) hdM
  have hmass:(∫ t,(1:ℝ)^2 ∂m)=b-a:=by
    rw [one_pow,integral_const,smul_eq_mul,mul_one,show m=volume.restrict (Ioo a b) from rfl,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Ioo_of_le hab]
  rw [hmass] at hC
  simp only [one_mul] at hC
  have hline:∀ u v,u∈Icc a b→v∈Icc a b→u≤v→|g v-g u|≤∫ t in Ioo a b,|d t|:=by
    intro u v hu hv huv
    have hs:Icc u v⊆Icc a b:=Icc_subset_Icc hu.1 hv.2
    have hI:IntervalIntegrable d volume u v:=(hd.mono hs).intervalIntegrable_of_Icc huv
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=g) (f':=d) (fun t ht=>hder t (hs (by simpa [uIcc_of_le huv] using ht))) hI
    rw [←hFTC]
    calc
      _≤∫ t in u..v,|d t|:=intervalIntegral.abs_integral_le_integral_abs huv
      _=∫ t in Ioo u v,|d t|:=by rw [intervalIntegral.integral_of_le huv,integral_Ioc_eq_integral_Ioo]
      _≤_:=integral_mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hu.1 hv.2) le_rfl)
        (Eventually.of_forall fun _=>abs_nonneg _) (hdM.integrable (by norm_num)).abs
  have hxy:|g x-g y|≤∫ t in Ioo a b,|d t|:=by
    rcases le_total x y with hxy|hyx
    · rw [abs_sub_comm];exact hline x y hx hy hxy
    · exact hline y x hy hx hyx
  have hDb:|g x-g y|≤Real.sqrt (b-a)*Real.sqrt (∫ t in Ioo a b,d t^2):=hxy.trans hC
  have hSq:|g x-g y|^2≤(Real.sqrt (b-a)*Real.sqrt (∫ t in Ioo a b,d t^2))^2:=
    pow_le_pow_left₀ (abs_nonneg _) hDb 2
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] at hSq
  simpa [Real.norm_eq_abs,sq_abs] using hSq

#print axioms actualIntervalDifferenceSquareBound
end
end LuRowlettLogPotential
