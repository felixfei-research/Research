import RobinCapsuleFullMassBound
import RobinCapsuleStripPhysicalBounds
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2600000
theorem cap_young_sq {δ:ℝ} (hδ:0<δ) (x y:ℝ):x^2≤(1+δ)*y^2+(1+1/δ)*(x-y)^2 := by
  have H:0≤(δ*y-(x-y))^2:=sq_nonneg _
  apply le_of_mul_le_mul_right _ hδ
  rw [add_mul,mul_assoc _ _ δ,show (1+1/δ)*((x-y)^2)*δ=(δ+1)*(x-y)^2 by field_simp]
  nlinarith
theorem cap_end_comparison (d:ℕ) {D ε δ:ℝ} (hε:0<ε) (hD:ε<D/2) (hδ:0<δ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let a:=D/2-ε
    let p:=capCrossMean d ε f
    let S:=∫ y in ball (0:CrossSection d) 1,(capStripRemainder d ε f (-a,y))^2+(capStripRemainder d ε f (a,y))^2
    capBulk d*(p (-a)^2+p a^2)≤(1+δ)*capEndMass d D ε f+(1+1/δ)*(2*S+2*ε*capNormGrad d D ε f) := by
  dsimp only
  let a:=D/2-ε
  let p:=capCrossMean d ε f
  let G:=f∘capCrossPull d ε
  let l:=fun y:CrossSection d=>G (-(a+ε*halfHeight y),y)
  let r:=fun y:CrossSection d=>G (a+ε*halfHeight y,y)
  let S:=fun y:CrossSection d=>(G (-a,y)-p (-a))^2+(G (a,y)-p a)^2
  let T:=fun y:CrossSection d=>(l y-G (-a,y))^2+(r y-G (a,y))^2
  let H:=fun y:CrossSection d=>halfHeight y*(l y^2+r y^2)
  have hG:Continuous G:=hf.continuous.comp (cap_cross_pull_continuous d ε)
  have ht:Continuous (halfHeight:CrossSection d→ℝ):=by unfold halfHeight;fun_prop
  have hl:Continuous l:=hG.comp ((continuous_const.add (continuous_const.mul ht)).neg.prodMk continuous_id)
  have hr:Continuous r:=hG.comp ((continuous_const.add (continuous_const.mul ht)).prodMk continuous_id)
  have hS:Continuous S:=((hG.comp (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2 |>.add (((hG.comp (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2)
  have hT:Continuous T:=((hl.sub (hG.comp (continuous_const.prodMk continuous_id))).pow 2).add ((hr.sub (hG.comp (continuous_const.prodMk continuous_id))).pow 2)
  have hH:Continuous H:=ht.mul ((hl.pow 2).add (hr.pow 2))
  have hI (F:CrossSection d→ℝ) (hF:Continuous F):IntegrableOn F (ball 0 1) volume:=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:CrossSection d) 1) hF.continuousOn).mono_set ball_subset_closedBall
  have h1:(∫ y in ball (0:CrossSection d) 1,halfHeight y*(p (-a)^2+p a^2))≤
      ∫ y in ball (0:CrossSection d) 1,(1+δ)*H y+(1+1/δ)*(2*S y+2*T y) := by
    apply integral_mono_ae (hI _ (ht.mul continuous_const)) (hI _ ((continuous_const.mul hH).add (continuous_const.mul ((continuous_const.mul hS).add (continuous_const.mul hT)))))
    exact ae_of_all _ fun y=>by
      have hL:=cap_young_sq hδ (p (-a)) (l y)
      have hR:=cap_young_sq hδ (p a) (r y)
      have hD1:(p (-a)-l y)^2≤2*(G (-a,y)-p (-a))^2+2*(l y-G (-a,y))^2:=by nlinarith [sq_nonneg (p (-a)+l y-2*G (-a,y))]
      have hD2:(p a-r y)^2≤2*(G (a,y)-p a)^2+2*(r y-G (a,y))^2:=by nlinarith [sq_nonneg (p a+r y-2*G (a,y))]
      have hδ':0≤1+1/δ:=by positivity
      have hD3:=mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) hδ'
      have hA:p (-a)^2+p a^2≤(1+δ)*(l y^2+r y^2)+(1+1/δ)*(2*S y+2*T y):=by unfold S T;linarith
      have h0:0≤halfHeight y:=sqrt_nonneg _
      have hB:=mul_le_mul_of_nonneg_left hA h0
      have ht0:0≤(1+1/δ)*(2*S y+2*T y):=by unfold S T;positivity
      have hC:=mul_le_of_le_one_left ht0 (height_le_one y)
      change halfHeight y*(p (-a)^2+p a^2)≤(1+δ)*H y+(1+1/δ)*(2*S y+2*T y)
      unfold H
      linarith
  rw [integral_mul_const,←cap_bulk_real_slice,
    integral_add ((hI H hH).const_mul _) ((hI _ ((continuous_const.mul hS).add (continuous_const.mul hT))).const_mul _),
    integral_const_mul,integral_const_mul,
    integral_add ((hI S hS).const_mul _) ((hI T hT).const_mul _),integral_const_mul,integral_const_mul] at h1
  have hDiff:=cap_full_end_diff_bound d hε hD hf
  change (∫ y in ball (0:CrossSection d) 1,T y)≤ε*capNormGrad d D ε f at hDiff
  have hEnd:capEndMass d D ε f=∫ y in ball (0:CrossSection d) 1,H y:=by unfold capEndMass H l r G a;simp only [Function.comp_apply,add_comm]
  rw [hEnd]
  change capBulk d*(p (-a)^2+p a^2)≤(1+δ)*(∫ y in ball (0:CrossSection d) 1,H y)+(1+1/δ)*(2*(∫ y in ball (0:CrossSection d) 1,S y)+2*ε*capNormGrad d D ε f)
  have H':=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiff (by norm_num:0≤(2:ℝ))) (by positivity:0≤1+1/δ))
  linarith
#print axioms cap_young_sq
#print axioms cap_end_comparison
end RobinFull
