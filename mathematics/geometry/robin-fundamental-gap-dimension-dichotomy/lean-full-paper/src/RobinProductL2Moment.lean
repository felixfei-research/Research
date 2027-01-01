import RobinLpAbsCauchy
import RobinStripProfileL2
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1600000
def productMoment (P:ℝ×ℝ→ℝ) (η:ℝ→ℝ) (x:ℝ):=∫ y,η y*P (x,y)
theorem product_moment_measurable {P:ℝ×ℝ→ℝ} {η:ℝ→ℝ} (hP:Measurable P) (hη:Measurable η):
    Measurable (productMoment P η):=
  (((hη.comp measurable_snd).mul hP).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
theorem memLp_integral_mul_bound {f g:ℝ→ℝ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume):
    (∫ y,f y*g y)^2≤(∫ y,(f y)^2)*(∫ y,(g y)^2) := by
  let F:=hf.toLp f
  let G:=hg.toLp g
  have H:=abs_real_inner_le_norm F G
  have he:⟪F,G⟫_ℝ=∫ y,f y*g y:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with y hy hz
    change F y=f y at hy
    change G y=g y at hz
    rw [hy,hz]
    simp [RCLike.inner_apply,mul_comm]
  have hF:‖F‖^2=∫ y,(f y)^2:=by
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    change F y=f y at hy
    rw [hy]
  have hG:‖G‖^2=∫ y,(g y)^2:=by
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    change G y=g y at hy
    rw [hy]
  rw [←hF,←hG,←mul_pow,←he,←sq_abs ⟪F,G⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _) H 2
theorem product_moment_memLp {P:ℝ×ℝ→ℝ} {η:ℝ→ℝ}
    (hP:Measurable P) (hp:Integrable (fun p=>P p^2) (volume:Measure (ℝ×ℝ)))
    (hη:Measurable η) (he:MemLp η 2 volume):
    MemLp (productMoment P η) 2 volume := by
  apply (memLp_two_iff_integrable_sq (product_moment_measurable hP hη).aestronglyMeasurable).2
  have H:=hp.integral_prod_left
  apply (H.const_mul (∫ y,(η y)^2)).mono' ((product_moment_measurable hP hη).pow_const 2).aestronglyMeasurable
  filter_upwards [hp.prod_right_ae] with x hx
  have hL:MemLp (fun y=>P (x,y)) 2 volume:=(memLp_two_iff_integrable_sq (hP.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact memLp_integral_mul_bound he hL
theorem product_moment_pairing {P:ℝ×ℝ→ℝ} {η g:ℝ→ℝ}
    (hP:Measurable P) (hp:MemLp P 2 (volume:Measure (ℝ×ℝ)))
    (hη:Measurable η) (he:MemLp η 2 volume) (hg:Measurable g) (hG:MemLp g 2 volume):
    (∫ p:ℝ×ℝ,g p.1*η p.2*P p)=∫ x,g x*productMoment P η x := by
  have hF:Measurable (fun p:ℝ×ℝ=>g p.1*η p.2):=(hg.comp measurable_fst).mul (hη.comp measurable_snd)
  have hL:MemLp (fun p:ℝ×ℝ=>g p.1*η p.2) 2 volume:=by
    apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    have H:=hG.integrable_sq.prod_mul he.integrable_sq
    exact H.congr (ae_of_all _ fun p=>by change g p.1^2*η p.2^2=(g p.1*η p.2)^2;ring)
  have hI:Integrable (fun p:ℝ×ℝ=>g p.1*η p.2*P p) volume:=hL.integrable_mul hp
  change (∫ p:ℝ×ℝ,g p.1*η p.2*P p ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod _ hI]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by change (∫ y,g x*η y*P (x,y))=g x*(∫ y,η y*P (x,y));rw [←integral_const_mul];apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
#print axioms product_moment_measurable
#print axioms memLp_integral_mul_bound
#print axioms product_moment_memLp
#print axioms product_moment_pairing
end RobinFull
