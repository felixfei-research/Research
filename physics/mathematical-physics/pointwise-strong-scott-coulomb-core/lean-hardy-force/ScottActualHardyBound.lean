import ScottActualHardySmooth

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem hardy_gradSq_continuous (G:Space→V)(hG:ContDiff ℝ 1 G):
    Continuous (realGradientSq G) :=by
  apply continuous_finset_sum
  intro i hi
  exact (((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2

theorem hardy_gradSq_support (G:Space→V)(hS:HasCompactSupport G):
    HasCompactSupport (realGradientSq G) :=by
  apply hS.mono'
  intro x hx
  by_contra hz
  apply hx
  unfold realGradientSq
  apply Finset.sum_eq_zero
  intro i hi
  have hdz:realDirDeriv G (tagBasis i) x=0:=by
    have hd:fderiv ℝ G x=0:=by
      by_contra hn
      exact hz ((tsupport_fderiv_subset ℝ) (subset_tsupport _ hn))
    simp [realDirDeriv,hd]
  simp [hdz]


theorem hardy_gradSq_nonneg (G:Space→V)(x:Space):0≤realGradientSq G x :=
  Finset.sum_nonneg (fun i _=>sq_nonneg _)

theorem hardy_pointwise_cross (G:Space→V)(τ:ℝ)(hτ:0<τ)(c x:Space):
    -(∑ i:Fin 3,hardyField τ c (tagBasis i) x*⟪G x,realDirDeriv G (tagBasis i) x⟫_ℝ)
      ≤ (‖G x‖/coulombR τ c x)*Real.sqrt (realGradientSq G x) :=by
  let f:Fin 3→ℝ:=fun i=> -(hardyField τ c (tagBasis i) x)
  let g:Fin 3→ℝ:=fun i=>⟪G x,realDirDeriv G (tagBasis i) x⟫_ℝ
  have hf:∑ i:Fin 3,(f i)^2≤1/(coulombR τ c x)^2:=by
    simpa [f] using hardy_field_sq_bound hτ c x
  have hg:∑ i:Fin 3,(g i)^2≤‖G x‖^2*realGradientSq G x:=by
    unfold realGradientSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h:=abs_real_inner_le_norm (G x) (realDirDeriv G (tagBasis i) x)
    rw [←mul_pow]
    apply sq_le_sq'
    · linarith [(abs_le.mp h).1]
    · exact (abs_le.mp h).2
  have hf2:=Real.sqrt_le_sqrt hf
  have hg2:=Real.sqrt_le_sqrt hg
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,Real.sqrt_sq (coulombR_pos hτ c x).le] at hf2
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hg2
  calc
    _=∑ i:Fin 3,f i*g i:=by simp [f,g,Finset.sum_neg_distrib]
    _≤Real.sqrt (∑ i:Fin 3,f i^2)*Real.sqrt (∑ i:Fin 3,g i^2):=
      Real.sum_mul_le_sqrt_mul_sqrt _ f g
    _≤(1/coulombR τ c x)*(‖G x‖*Real.sqrt (realGradientSq G x)):=
      mul_le_mul hf2 hg2 (Real.sqrt_nonneg _) (one_div_nonneg.mpr (coulombR_pos hτ c x).le)
    _=_:=by ring


theorem hardy_sqrt_bound (A B:ℝ)(hA0:0≤A)(hB0:0≤B)
    (hAB:A≤2*Real.sqrt A*Real.sqrt B):A≤4*B:=by
  have ha' := Real.sq_sqrt hA0
  have hb' := Real.sq_sqrt hB0
  have hsA:=Real.sqrt_nonneg A
  have hsB:=Real.sqrt_nonneg B
  have hlt:Real.sqrt A≤2*Real.sqrt B:=by
    by_contra! h
    have hp:0<Real.sqrt A:=by linarith
    have :=mul_lt_mul_of_pos_left h hp
    nlinarith
  have hh:=mul_le_mul hlt hlt hsA (by positivity : 0≤2*Real.sqrt B)
  nlinarith

set_option maxHeartbeats 800000 in
theorem actual_translated_smooth_hardy (G:Space→V)(hG:ContDiff ℝ 1 G)
    (hS:HasCompactSupport G)(τ:ℝ)(hτ:0<τ)(c:Space):
    (∫ x:Space,‖G x‖^2/(coulombR τ c x)^2) ≤ 4*(∫ x:Space,realGradientSq G x) :=by
  let a:Space→ℝ:=fun x=>‖G x‖/coulombR τ c x
  let d:Space→ℝ:=fun x=>Real.sqrt (realGradientSq G x)
  let u:Fin 3→Space→ℝ:=fun i x=>
      realDirDeriv (hardyField τ c (tagBasis i)) (tagBasis i) x*‖G x‖^2
  let v:Fin 3→Space→ℝ:=fun i x=>
      hardyField τ c (tagBasis i) x*⟪G x,realDirDeriv G (tagBasis i) x⟫_ℝ
  have ha0:∀ x,0≤a x:=fun x=>div_nonneg (norm_nonneg _) (coulombR_pos hτ c x).le
  have hd0:∀ x,0≤d x:=fun x=>Real.sqrt_nonneg _
  have ha:Continuous a:= hG.continuous.norm.div (coulombR_contDiff hτ c).continuous
    (fun x=>(coulombR_pos hτ c x).ne')
  have hd:Continuous d:=(hardy_gradSq_continuous G hG).sqrt
  have haS:HasCompactSupport a:=hS.mono' (fun x hx=>subset_tsupport _ (by
    intro hz
    exact hx (by simp [a,hz])))
  have hdS:HasCompactSupport d:=(hardy_gradSq_support G hS).mono' (fun x hx=>subset_tsupport _ (by
    intro hz
    exact hx (by simp [d,hz])))
  have ha2:Integrable (fun x=>a x^2):=(ha.pow 2).integrable_of_hasCompactSupport
    (haS.mono' (fun x hx=>subset_tsupport _ (by intro hz;exact hx (by simp [hz]))))
  have hd2:Integrable (fun x=>d x^2):=(hd.pow 2).integrable_of_hasCompactSupport
    (hdS.mono' (fun x hx=>subset_tsupport _ (by intro hz;exact hx (by simp [hz]))))
  have hau:∀ i,Integrable (u i):=by
    intro i
    have hu:Continuous (u i):=
      (((hardyField_contDiff hτ c (tagBasis i)).continuous_fderiv (by norm_num)).clm_apply
       continuous_const).mul (hG.continuous.norm.pow 2)
    exact hu.integrable_of_hasCompactSupport (hS.mono' (fun x hx=>subset_tsupport _ (by
      intro hz;exact hx (by simp [u,hz]))))
  have hav:∀ i,Integrable (v i):=by
    intro i
    have hv:Continuous (v i):=(hardyField_contDiff hτ c (tagBasis i)).continuous.mul
      (hG.continuous.inner ((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    exact hv.integrable_of_hasCompactSupport (hS.mono' (fun x hx=>subset_tsupport _ (by
      intro hz;exact hx (by simp [v,hz]))))
  have huInt:Integrable (fun x=>∑ i:Fin 3,u i x):=
    integrable_finset_sum _ (fun i _=>hau i)
  have hvInt:Integrable (fun x=>-(∑ i:Fin 3,v i x)):=
    (integrable_finset_sum _ (fun i _=>hav i)).neg
  have hadd:Integrable (fun x=>a x*d x):=(ha.mul hd).integrable_of_hasCompactSupport
    haS.mul_right
  have h1:(∫ x:Space,a x^2)≤∫ x:Space,∑ i:Fin 3,u i x:=by
    apply integral_mono ha2 huInt
    intro x
    have h:=mul_le_mul_of_nonneg_right (hardy_field_div_lower hτ c x) (sq_nonneg ‖G x‖)
    rw [Finset.sum_mul] at h
    simpa [a,u,div_pow,one_div,mul_comm] using h
  have h2:(∫ x:Space,∑ i:Fin 3,u i x)=2*(∫ x:Space,-(∑ i:Fin 3,v i x)):=by
    rw [integral_finset_sum _ (fun i _=>hau i),integral_neg,integral_finset_sum _ (fun i _=>hav i)]
    rw [←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h:=hardy_smooth_cutoff_IBP G hG hS hτ c (tagBasis i)
    exact h.trans (by ring)
  have h3:(∫ x:Space,-(∑ i:Fin 3,v i x))≤∫ x:Space,a x*d x:=
    integral_mono hvInt hadd (fun x=>hardy_pointwise_cross G τ hτ c x)
  have h4:=real_L2_product_bound a d (ha.memLp_of_hasCompactSupport haS)
    (hd.memLp_of_hasCompactSupport hdS) ha0 hd0
  let A:=∫ x:Space,a x^2
  let B:=∫ x:Space,d x^2
  have hA0:0≤A:=integral_nonneg (fun x=>sq_nonneg _)
  have hB0:0≤B:=integral_nonneg (fun x=>sq_nonneg _)
  have hAB:A≤2*Real.sqrt A*Real.sqrt B:=by
    dsimp [A,B]
    linarith
  have hAB':A≤4*B:=hardy_sqrt_bound A B hA0 hB0 hAB
  have haeq:∀ x:Space,a x^2=‖G x‖^2/(coulombR τ c x)^2:=fun x=>div_pow _ _ _
  have hdeq:∀ x:Space,d x^2=realGradientSq G x:=fun x=>Real.sq_sqrt (hardy_gradSq_nonneg G x)
  simpa only [A,B,haeq,hdeq] using hAB'

end
end ScottFourier
#print axioms ScottFourier.actual_translated_smooth_hardy
