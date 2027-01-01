import RobinStripMomentComplete
import RobinStripCosMoments
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
set_option maxHeartbeats 1300000
theorem strip_physical_moments (J:Set ℝ) (hJ:IsOpen J) (A B:ℝ→ℝ) (a k:ℝ) (X Y:ℝ×ℝ→ℝ)
    (hX:Measurable X) (hx:MemLp X 2 volume) (hY:Measurable Y) (hy:MemLp Y 2 volume)
    (hA:MemLp A 2 volume) (hB:MemLp B 2 volume)
    (hW:IntervalWeakDerivative J A B)
    (h:StripMomentTests J A (stripCosCut k) (fun p=>X p+a*Y p) Y) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,stripCos k y*X (x,y))=stripCosMass k*B x ∧
      (∫ y in Ioo (0:ℝ) 1,deriv (stripCos k) y*X (x,y))=
        -a*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos k) y)^2)*A x ∧
      (∫ y in Ioo (0:ℝ) 1,(2*y-1)*Y (x,y))=
        (2*cos (k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos k y))*A x := by
  let P (p:ℝ×ℝ):=X p+a*Y p
  have hP:Measurable P:=hX.add (measurable_const.mul hY)
  have hp:MemLp P 2 volume:=hx.add (hy.const_mul a)
  have hχ:=strip_cos_smooth k
  have hD:ContDiff ℝ ∞ (deriv (stripCos k)):=by
    rw [show deriv (stripCos k)=(fun y=> -k*sin (k*(y-1/2))) from funext (strip_cos_deriv k)]
    fun_prop
  have hE:ContDiff ℝ ∞ (fun y:ℝ=>2*y-1):=by fun_prop
  have H1:=strip_moment_full J hJ A B k P Y hP hp hY hy hA hB hW h hχ
  have H2:=strip_moment_full J hJ A B k P Y hP hp hY hy hA hB hW h hD
  have H3:=strip_moment_full J hJ A B k P Y hP hp hY hy hA hB hW h hE
  filter_upwards [H1,H2,H3,hx.integrable_sq.prod_right_ae,hy.integrable_sq.prod_right_ae] with x h1 h2 h3 hXsq hYsq hxJ
  have h1':=(h1 hxJ)
  have h2':=(h2 hxJ)
  have h3':=(h3 hxJ).2
  have hXL:MemLp (fun y=>X (x,y)) 2 volume:=(memLp_two_iff_integrable_sq (hX.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hXsq
  have hYL:MemLp (fun y=>Y (x,y)) 2 volume:=(memLp_two_iff_integrable_sq (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hYsq
  have hSplit (ψ:ℝ→ℝ) (hψ:Continuous ψ):
      (∫ y in Ioo (0:ℝ) 1,ψ y*P (x,y))=(∫ y in Ioo (0:ℝ) 1,ψ y*X (x,y))+a*(∫ y in Ioo (0:ℝ) 1,ψ y*Y (x,y)):=by
    have hL:MemLp ψ 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
      obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hψ.continuousOn
      apply MemLp.of_bound hψ.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hC y (Ioo_subset_Icc_self hy)
    have hI1:Integrable (fun y=>ψ y*X (x,y)) (volume.restrict (Ioo (0:ℝ) 1)):=hL.integrable_mul (hXL.restrict _)
    have hI2:Integrable (fun y=>ψ y*Y (x,y)) (volume.restrict (Ioo (0:ℝ) 1)):=hL.integrable_mul (hYL.restrict _)
    rw [←integral_const_mul,←integral_add hI1 (hI2.const_mul a)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by unfold P;ring
  have h0:=strip_cos_cross_zero k
  have h0':(∫ y in Ioo (0:ℝ) 1,deriv (stripCos k) y*stripCos k y)=0:=by simpa only [mul_comm] using h0
  have hχMass:(∫ y in Ioo (0:ℝ) 1,stripCos k y*stripCos k y)=stripCosMass k:=by
    unfold stripCosMass;apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
  have hχD:(∫ y in Ioo (0:ℝ) 1,deriv (stripCos k) y*deriv (stripCos k) y)=(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos k) y)^2):=by
    apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
  rcases h1' with ⟨h11,h12⟩
  rcases h2' with ⟨h21,h22⟩
  rw [hSplit _ hχ.continuous,hχMass] at h11
  rw [h0,zero_mul] at h12
  rw [hSplit _ hD.continuous,h0',zero_mul] at h21
  rw [hχD] at h22
  rw [strip_cos_endpoint_moment] at h3'
  exact ⟨by rw [h12,mul_zero,add_zero] at h11;exact h11,by rw [h22] at h21;linarith [h21],h3'⟩
#print axioms strip_physical_moments
end RobinFull
