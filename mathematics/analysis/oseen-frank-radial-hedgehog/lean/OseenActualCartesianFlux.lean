import OseenActualCartesianWeight
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability
def nearZero (f:V→ℝ) : Prop := f =ᶠ[nhds 0] (fun _=>0)

theorem weight_smooth_at (i:Fin 3) (x:V) (hx:x≠0) :
    ContDiffAt ℝ 1 (fun y=>weight y i) x := by
  unfold weight
  have hp : ContDiff ℝ 1 (fun y:V=>y i) := by fun_prop
  exact hp.contDiffAt.div
    ((r2_contDiff.of_le (by norm_num)).contDiffAt) (r2_pos x hx).ne'

theorem weightedProduct_smooth (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f) (i:Fin 3) :
    ContDiff ℝ 1 (fun y=>f y*weight y i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h0] with y hy
    change f y=0 at hy
    simp [hy]
  · exact hf.contDiffAt.mul (weight_smooth_at i x hx)

theorem weightedProduct_pd (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f)
    (i j:Fin 3) (x:V) :
    pd (fun y=>f y*weight y i) j x =
      pd f j x*weight x i+f x*pd (fun y=>weight y i) j x := by
  by_cases hx:x=0
  · subst x
    have hz := Filter.EventuallyEq.eq_of_nhds h0
    have hpd : pd f j 0=0 := by
      unfold pd
      rw [h0.fderiv_eq]
      simp
    have hg : (fun y=>f y*weight y i)=ᶠ[nhds (0:V)] (fun _=>0) := by
      filter_upwards [h0] with y hy
      change f y=0 at hy
      simp [hy]
    unfold pd
    rw [hg.fderiv_eq,h0.fderiv_eq]
    simp [hz]
  · have hd := (hf.differentiable (by norm_num) x).hasFDerivAt
    have hw := ((weight_smooth_at i x hx).differentiableAt (by norm_num)).hasFDerivAt
    have hp:=hd.mul hw
    unfold pd
    rw [show fderiv ℝ (fun y=>f y*weight y i) x = _ from hp.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

theorem actual_pd_integral_zero (f:V→ℝ) (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f) (j:Fin 3) :
    (∫ x,pd f j x)=0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : V=>(1:ℝ)) (g:=f) (v:=basis j)
    (by simp) (by simpa [pd] using (pd_cont f hf j).integrable_of_hasCompactSupport (pd_support f hc j))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) (hf.differentiable (by norm_num))
  simpa [pd] using h

theorem actual_flux_sum (f:V→ℝ) (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f) (h0:nearZero f) :
    (∫ x,∑ i:Fin 3,pd (fun y=>f y*weight y i) i x)=0 := by
  have hs (i:Fin 3) := weightedProduct_smooth f hf h0 i
  have hc' (i:Fin 3) : HasCompactSupport (fun y=>f y*weight y i) :=
    HasCompactSupport.mul_right (f':=fun y=>weight y i) hc
  rw [integral_finset_sum _ (fun i _=>(pd_cont _ (hs i) i).integrable_of_hasCompactSupport (pd_support _ (hc' i) i))]
  simp only [actual_pd_integral_zero _ (hs _) (hc' _),Finset.sum_const_zero]

theorem flux_pointwise (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f) (x:V) :
    (∑ i:Fin 3,pd (fun y=>f y*weight y i) i x) =
      dot (fun i=>pd f i x) (weight x)+f x/r2 x := by
  by_cases hx:x=0
  · subst x
    have hz := Filter.EventuallyEq.eq_of_nhds h0
    have hpd (i:Fin 3) : pd f i 0=0 := by unfold pd;rw [h0.fderiv_eq];simp
    simp_rw [weightedProduct_pd f hf h0,hpd]
    simp [hz,dot]
  · simp_rw [weightedProduct_pd f hf h0]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,weight_div x hx]
    simp [dot,Fin.sum_univ_three,div_eq_mul_inv]

theorem actual_radial_flux_IBP (f:V→ℝ) (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f) (h0:nearZero f) :
    (∫ x,dot (fun i=>pd f i x) (weight x)+f x/r2 x)=0 := by
  simp_rw [←flux_pointwise f hf h0]
  exact actual_flux_sum f hf hc h0

#print axioms actual_radial_flux_IBP
end OseenStability
