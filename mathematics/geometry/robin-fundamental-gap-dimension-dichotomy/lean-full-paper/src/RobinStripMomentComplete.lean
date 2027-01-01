import RobinStripMomentApprox
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
set_option maxHeartbeats 1700000
theorem strip_cos_deriv (k y:ℝ):deriv (stripCos k) y= -k*sin (k*(y-1/2)):=by
  unfold stripCos
  have H:=(((hasDerivAt_id y).sub_const (1/2)).const_mul k).cos
  exact H.deriv.trans (by simp only [id_eq,mul_one];ring)
theorem strip_moment_full (J:Set ℝ) (hJ:IsOpen J) (A B:ℝ→ℝ) (k:ℝ) (P Q:ℝ×ℝ→ℝ)
    (hP:Measurable P) (hp:MemLp P 2 volume) (hQ:Measurable Q) (hq:MemLp Q 2 volume)
    (hA:MemLp A 2 volume) (hB:MemLp B 2 volume)
    (hW:IntervalWeakDerivative J A B) (h:StripMomentTests J A (stripCosCut k) P Q)
    {ψ:ℝ→ℝ} (hψ:ContDiff ℝ ∞ ψ) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,ψ y*P (x,y))=(∫ y in Ioo (0:ℝ) 1,ψ y*stripCos k y)*B x ∧
      (∫ y in Ioo (0:ℝ) 1,ψ y*Q (x,y))=(∫ y in Ioo (0:ℝ) 1,ψ y*deriv (stripCos k) y)*A x := by
  let η (n:ℕ) (y:ℝ):=stripCutoff n y*ψ y
  have hη (n:ℕ):ContDiff ℝ ∞ (η n):=(strip_cutoff_properties n).1.mul hψ
  have hηc (n:ℕ):HasCompactSupport (η n):=(strip_cutoff_properties n).2.1.mul_right
  have hηS (n:ℕ):tsupport (η n)⊆Ioo (0:ℝ) 1:=by
    apply (show tsupport (η n)⊆tsupport (stripCutoff n) from closure_mono (fun y hy=>left_ne_zero_of_mul hy)).trans
    exact (strip_cutoff_properties n).2.2.1
  have H:=ae_all_iff.mpr (fun n=>strip_moment_weak_id J hJ A B (stripCosCut k) P Q hP hp hQ hq hA hB hW h (hη n) (hηc n) (hηS n))
  have hχ:ContDiff ℝ ∞ (stripCos k):=by unfold stripCos;fun_prop
  have hIBP (n:ℕ):-(∫ y,deriv (η n) y*stripCosCut k y)=∫ y,η n y*((Ioo (0:ℝ) 1).indicator (deriv (stripCos k)) y):=
    strip_smooth_ibp ((hη n).of_le (by simp)) (hχ.of_le (by simp)) (hηS n)
  have hPC (n:ℕ):(∫ y,η n y*stripCosCut k y)=∫ y,stripCutoff n y*(ψ y*stripCos k y):=by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy:y∈Ioo (0:ℝ) 1
      · simp [η,stripCosCut,hy];ring
      · have hz:stripCutoff n y=0:=Function.notMem_support.mp (fun h=>hy ((strip_cutoff_properties n).2.2.1 (subset_tsupport _ h)))
        simp [η,stripCosCut,hy,hz]
  have hQC (n:ℕ):(∫ y,η n y*((Ioo (0:ℝ) 1).indicator (deriv (stripCos k)) y))=
      ∫ y,stripCutoff n y*(ψ y*deriv (stripCos k) y):=by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy:y∈Ioo (0:ℝ) 1
      · simp [η,hy];ring
      · have hz:stripCutoff n y=0:=Function.notMem_support.mp (fun h=>hy ((strip_cutoff_properties n).2.2.1 (subset_tsupport _ h)))
        simp [η,hy,hz]
  have hIψ:MemLp ψ 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
    obtain ⟨C,hC⟩:= (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hψ.continuous.continuousOn
    apply MemLp.of_bound hψ.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hC y (Ioo_subset_Icc_self hy)
  have hIχ:IntegrableOn (fun y=>ψ y*stripCos k y) (Ioo (0:ℝ) 1) volume:=
    (hψ.continuous.mul hχ.continuous).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hIχ':IntegrableOn (fun y=>ψ y*deriv (stripCos k) y) (Ioo (0:ℝ) 1) volume:=
    (hψ.continuous.mul (hχ.continuous_deriv (by simp))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  filter_upwards [H,hp.integrable_sq.prod_right_ae,hq.integrable_sq.prod_right_ae] with x hx hPx hQx hJx
  have hPL:MemLp (fun y=>P (x,y)) 2 volume:=(memLp_two_iff_integrable_sq (hP.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hPx
  have hQL:MemLp (fun y=>Q (x,y)) 2 volume:=(memLp_two_iff_integrable_sq (hQ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hQx
  have hPI:IntegrableOn (fun y=>ψ y*P (x,y)) (Ioo (0:ℝ) 1) volume:=hIψ.integrable_mul (hPL.restrict _)
  have hQI:IntegrableOn (fun y=>ψ y*Q (x,y)) (Ioo (0:ℝ) 1) volume:=hIψ.integrable_mul (hQL.restrict _)
  have hL1:=strip_cutoff_integral_limit hPI
  have hL2:=strip_cutoff_integral_limit hQI
  have hR1:=(strip_cutoff_integral_limit hIχ).mul_const (B x)
  have hR2:=(strip_cutoff_integral_limit hIχ').mul_const (A x)
  have hE1 (n:ℕ):(∫ t,stripCutoff n t*(ψ t*P (x,t)))=(∫ t,stripCutoff n t*(ψ t*stripCos k t))*B x:=by
    have hh:=(hx n hJx).1
    rw [hPC] at hh
    change (∫ t,η n t*P (x,t))=_ at hh
    rw [←hh]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by unfold η;ring
  have hE2 (n:ℕ):(∫ t,stripCutoff n t*(ψ t*Q (x,t)))=(∫ t,stripCutoff n t*(ψ t*deriv (stripCos k) t))*A x:=by
    have hh:=(hx n hJx).2
    rw [hIBP,hQC] at hh
    change (∫ t,η n t*Q (x,t))=_ at hh
    rw [←hh]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by unfold η;ring
  exact ⟨tendsto_nhds_unique hL1 (hR1.congr (fun n=>(hE1 n).symm)),tendsto_nhds_unique hL2 (hR2.congr (fun n=>(hE2 n).symm))⟩
#print axioms strip_cos_deriv
#print axioms strip_moment_full
end RobinFull
