import OseenActualPointwiseHessian
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability

theorem pd_invRadius (x:V) (hx:x≠0) (j:Fin 3) :
    pd (fun y=>1/radius y) j x= -radial x j/(radius x)^2 := by
  have hh:=(hasDerivAt_inv (radius_pos x hx).ne').comp_hasFDerivAt x (radius_hasFDeriv x hx)
  unfold pd
  simp only [one_div]
  rw [show fderiv ℝ (fun y=> (radius y)⁻¹) x=_ from hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [←pd,pd_r2]
  unfold radial
  field_simp [(radius_pos x hx).ne']
  <;> ring

theorem inverseRadius_smooth_at (x:V) (hx:x≠0) :
    ContDiffAt ℝ 1 (fun y=>1/radius y) x := by
  have hr : ContDiffAt ℝ 1 radius x :=
    ((r2_contDiff.of_le (by norm_num)).contDiffAt).sqrt (r2_pos x hx).ne'
  exact contDiffAt_const.div hr (radius_pos x hx).ne'

theorem radialQuotient_smooth (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f) :
    ContDiff ℝ 1 (radialQuotient f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h0] with y hy
    change f y=0 at hy
    simp [radialQuotient,hy]
  · have hh:=hf.contDiffAt.mul (inverseRadius_smooth_at x hx)
    simpa [radialQuotient,div_eq_mul_inv] using hh

theorem pd_radialQuotient (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f) (x:V) (j:Fin 3) (hx:x≠0) :
    pd (radialQuotient f) j x= pd f j x/radius x-f x*radial x j/(radius x)^2 := by
  have hd:=(hf.differentiable (by norm_num) x).hasFDerivAt
  have hr:=((inverseRadius_smooth_at x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hh:=hd.mul hr
  unfold pd radialQuotient
  have he:(fun y=>f y/radius y)=f*(fun y=>1/radius y) := by funext y;simp [div_eq_mul_inv]
  rw [he,hh.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hp:=pd_invRadius x hx j
  unfold pd at hp
  rw [hp]
  ring

theorem actual_firstDensity_integral_zero (v:V→V) (h:tangentCore v) :
    (∫ x,D v x/radius x)=0 := by
  have hp (i:Fin 3):ContDiff ℝ 1 (radialQuotient (fun y=>v y i)):=
    radialQuotient_smooth _ ((h.1.1 i).of_le (by norm_num)) (h.1.2.2 i)
  have hc (i:Fin 3):HasCompactSupport (radialQuotient (fun y=>v y i)):=
    radialQuotient_support _ (h.1.2.1 i)
  have he (x:V) : (∑ i:Fin 3,pd (radialQuotient (fun y=>v y i)) i x)=D v x/radius x := by
    by_cases hx:x=0
    · subst x
      simp [radius,r2,dot]
      apply Finset.sum_eq_zero
      intro i hi
      have h0 : radialQuotient (fun y=>v y i)=ᶠ[nhds (0:V)] (fun _=>0) := by
        filter_upwards [h.1.2.2 i] with y hy
        change v y i=0 at hy
        simp [radialQuotient,hy]
      unfold pd;rw [h0.fderiv_eq];simp
    · simp_rw [pd_radialQuotient _ ((h.1.1 _).of_le (by norm_num)) (h.1.2.2 _) x _ hx]
      simp [Fin.sum_univ_three,D,tr,jet,div_eq_mul_inv]
      have ht:=h.2 x
      unfold dot at ht
      linear_combination -((radius x)^2)⁻¹*ht
  simp_rw [←he]
  rw [integral_finset_sum _ (fun i _=>(pd_cont _ (hp i) i).integrable_of_hasCompactSupport (pd_support _ (hc i) i))]
  simp only [actual_pd_integral_zero _ (hp _) (hc _),Finset.sum_const_zero]

theorem splaySecond_integral (v:V→V) (h:tangentCore v) :
    (∫ x,splaySecond v x)=(∫ x,(D v x)^2)-2*(∫ x,dot (Z v x) (Z v x)) := by
  have hD:=D_sq_integrable v h.1
  have hZ:=dotZZ_integrable v h.1
  have hWZ:=dotWZ_integrable v h.1
  have hh:=actual_vector_hardy_cross v h.1
  unfold splaySecond
  calc
    _ = (∫ x,(D v x)^2-4*dot (Z v x) (Z v x))-(∫ x,4*dot (W v x) (Z v x)) :=
      integral_sub (hD.sub (hZ.const_mul 4)) (hWZ.const_mul 4)
    _ = (∫ x,(D v x)^2)-4*(∫ x,dot (Z v x) (Z v x))-4*(∫ x,dot (W v x) (Z v x)) := by
      rw [integral_sub hD (hZ.const_mul 4),integral_const_mul,integral_const_mul]
    _ = _ := by linarith

theorem actual_secondDensity_integral (k:V) (v:V→V) (h:tangentCore v) :
    (∫ x,secondDensity k v x)=2*Q k v := by
  have hD:=D_sq_integrable v h.1
  have hZ:=dotZZ_integrable v h.1
  have hWZ:=dotWZ_integrable v h.1
  have hC:=C_sq_integrable v h.1
  have hs:Integrable (splaySecond v) := (hD.sub (hZ.const_mul 4)).sub (hWZ.const_mul 4)
  have hW := dot_integrable (fun x i=>W v x i+Z v x i) (fun x i=>W v x i+Z v x i)
    (fun i=>(W_cont v h.1 i).add (Z_cont v h.1 i)) (fun i=>(W_cont v h.1 i).add (Z_cont v h.1 i))
    (fun i=>(W_support v h.1 i).add (Z_support v h.1 i))
  have hB:Integrable (B v) := hW.congr (Filter.Eventually.of_forall (fun x=>by
    by_cases hx:x=0
    · subst x;simp [B,W,Z,radialQuotient,jet_zero v h.1,v_zero v h.1,dot,matVec,curl,cross]
    · exact (actual_bend_pointwise v h x hx).symm))
  unfold secondDensity Q
  calc
    _ = (∫ x,2*k 0*splaySecond v x+2*k 1*(C v x)^2)+(∫ x,2*k 2*B v x) :=
      integral_add ((hs.const_mul (2*k 0)).add (hC.const_mul (2*k 1))) (hB.const_mul (2*k 2))
    _ = _ := by
      rw [integral_add (hs.const_mul (2*k 0)) (hC.const_mul (2*k 1)),
        integral_const_mul,integral_const_mul,integral_const_mul,splaySecond_integral v h]
      ring
#print axioms actual_firstDensity_integral_zero
#print axioms actual_secondDensity_integral
end OseenStability
