import LuRowlettActualFarLimit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def normalizedLogKernel (r:ℝ) (w ζ:ℂ) :=
  Real.log ‖(r:ℂ)*w-ζ‖ - Real.log (max r ‖ζ‖)

theorem normalizedLogKernelSplit (r:ℝ) (hr:0<r) (w ζ:ℂ) (hw:w∈annulus)
    (hne:(r:ℂ)*w≠ζ) :
    normalizedLogKernel r w ζ =
      (if ‖ζ‖≤4*r then nearKernel w (scaleNear r ζ) else 0) + farKernel r w ζ := by
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hn:‖(r:ℂ)*w-ζ‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  unfold normalizedLogKernel
  by_cases h:4*r<‖ζ‖
  · have hζ:ζ≠0:=norm_ne_zero_iff.mp (ne_of_gt (by linarith))
    have hfar:¬‖ζ‖≤4*r:=not_le.mpr h
    rw [if_neg hfar,zero_add,farKernel,if_pos h,max_eq_right (by linarith)]
    have he:1-(r:ℂ)*w/ζ= -((r:ℂ)*w-ζ)/ζ:=by field_simp; ring
    rw [he,norm_div,norm_neg,Real.log_div hn (norm_ne_zero_iff.mpr hζ)]
  · have hb:‖ζ‖≤4*r:=le_of_not_gt h
    rw [if_pos hb,farKernel,if_neg h,add_zero]
    unfold nearKernel scaleNear
    have he:w-ζ/(r:ℂ)=((r:ℂ)*w-ζ)/(r:ℂ):=by field_simp
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Real.log_div hn hr.ne']
    have hm:max 1 (‖ζ‖/r)=max r ‖ζ‖/r:=by
      rw [div_eq_mul_inv,div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_nonneg.mpr hr.le),mul_inv_cancel₀ hr.ne']
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hm,Real.log_div (ne_of_gt (lt_max_of_lt_left hr)) hr.ne']
    ring

theorem normalizedLogKernelMeasurable (r:ℝ) : Measurable (fun p : ℂ × ℂ =>normalizedLogKernel r p.1 p.2) := by
  unfold normalizedLogKernel; fun_prop

theorem normalizedLogKernelSplitAE (r:ℝ) (hr:0<r) (μ:Measure ℂ) [IsFiniteMeasure μ] :
    ∀ᵐ w∂annulusMeasure,∀ᵐ ζ∂μ,
    normalizedLogKernel r w ζ =
      (if ‖ζ‖≤4*r then nearKernel w (scaleNear r ζ) else 0) + farKernel r w ζ := by
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hneq:∀ᵐ ζ∂μ,∀ᵐ w∂annulusMeasure,(r:ℂ)*w≠ζ:=by
    apply Eventually.of_forall
    intro ζ
    rw [ae_iff]
    have he:{a:ℂ|¬(r:ℂ)*a≠ζ}={ζ/(r:ℂ)}:=by
      ext x; simp only [mem_setOf_eq,not_ne_iff,mem_singleton_iff]
      rw [eq_div_iff hrC,mul_comm]
    rw [he]
    exact (le_antisymm ((Measure.restrict_le_self (μ:=volume)) _ |>.trans_eq (measure_singleton _)) (zero_le _))
  let G:Set (ℂ × ℂ):={p | (r:ℂ)*p.1=p.2}
  have hmeas:MeasurableSet G:=(isClosed_eq (continuous_const.mul continuous_fst) continuous_snd).measurableSet
  have hnull:(annulusMeasure.prod μ) G=0:=by
    rw [Measure.prod_apply_symm hmeas]
    refine (lintegral_congr_ae (f:=fun ζ=>annulusMeasure ((fun w=>(w,ζ)) ⁻¹' G)) (g:=fun _=>0) ?_).trans ?_
    · filter_upwards [hneq] with ζ hζ
      rw [ae_iff] at hζ
      simpa [G] using hζ
    · simp
  have hflip:∀ᵐ w∂annulusMeasure,∀ᵐ ζ∂μ,(r:ℂ)*w≠ζ:=by
    have hh: (fun w=>μ (Prod.mk w ⁻¹' G)) =ᶠ[ae annulusMeasure] 0 := (Measure.measure_prod_null hmeas).mp hnull
    filter_upwards [hh] with w hw
    rw [ae_iff]
    simpa [G] using hw
  filter_upwards [ae_restrict_mem annulusMeasurable,hflip] with w hw hh
  filter_upwards [hh] with ζ hz
  exact normalizedLogKernelSplit r hr w ζ hw hz

#print axioms normalizedLogKernelSplitAE
end
end LuRowlettLogPotential
