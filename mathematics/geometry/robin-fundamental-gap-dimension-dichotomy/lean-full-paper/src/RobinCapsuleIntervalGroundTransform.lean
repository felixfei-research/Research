import RobinCapsuleIntervalForm
import RobinCapsuleScalarCS
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 2400000
theorem cap_scalar_ground_transform {l r:ℝ} (hlr:l<r) {φ p:ℝ→ℝ} (hφ:ContDiff ℝ 2 φ)
    (hpos:∀ x∈Icc l r,0<φ x) (hp:ContDiff ℝ 1 p):
    let D:=fun x=>deriv φ x/φ x
    (∫ x in Ioo l r,(deriv p x)^2)=
      (∫ x in Ioo l r,(deriv p x-D x*p x)^2)+(∫ x in Ioo l r,-(deriv (deriv φ) x)/φ x*p x^2)+
        D r*p r^2-D l*p l^2 := by
  dsimp only
  let D:=fun x=>deriv φ x/φ x
  let R:=fun x=>deriv (deriv φ) x/φ x
  have hφ1:ContDiff ℝ 1 (deriv φ):=by
    have H:=contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) φ from hφ)
    exact H.2.2
  have hD:ContinuousOn D (Icc l r):=hφ1.continuous.continuousOn.div hφ.continuous.continuousOn (fun x hx=>(hpos x hx).ne')
  have hR:ContinuousOn R (Icc l r):=(hφ1.continuous_deriv (by simp)).continuousOn.div hφ.continuous.continuousOn (fun x hx=>(hpos x hx).ne')
  have hD' (x:ℝ) (hx:x∈Icc l r):HasDerivAt D (R x-(D x)^2) x:=by
    have H:=((hφ1.differentiable (by simp) x).hasDerivAt.div ((hφ.differentiable (by norm_num) x).hasDerivAt) (hpos x hx).ne')
    convert H using 1
    unfold R D
    field_simp [(hpos x hx).ne']
  let G:=fun x=>D x*p x^2
  let H:=fun x=>(R x-(D x)^2)*p x^2+2*D x*p x*deriv p x
  have hP:Continuous (deriv p):=hp.continuous_deriv (by simp)
  have hH:ContinuousOn H (Icc l r):=(((hR.sub (hD.pow 2)).mul (hp.continuous.pow 2).continuousOn).add
    (((continuousOn_const.mul hD).mul hp.continuous.continuousOn).mul hP.continuousOn))
  have hG (x:ℝ) (hx:x∈Icc l r):HasDerivAt G (H x) x:=by
    convert (hD' x hx).mul (((hp.differentiable (by simp) x).hasDerivAt).pow 2) using 1
    unfold H
    simp only [Pi.pow_apply]
    ring
  have hF:(∫ x in Ioo l r,H x)=G r-G l:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlr.le]
    have hI:IntervalIntegrable (deriv G) volume l r:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hlr.le]
      exact hH.congr (fun x hx=>(hG x hx).deriv)
    rw [←intervalIntegral.integral_deriv_eq_sub (fun x hx=>(hG x (by simpa [uIcc_of_le hlr.le] using hx)).differentiableAt) hI]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (hG x (by simpa [uIcc_of_le hlr.le] using hx)).deriv.symm
  have hI (f:ℝ→ℝ) (hf:ContinuousOn f (Icc l r)):IntegrableOn f (Ioo l r) volume:=hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1:ContinuousOn (fun x=>(deriv p x-D x*p x)^2) (Icc l r):=(hP.continuousOn.sub (hD.mul hp.continuous.continuousOn)).pow 2
  have h2:ContinuousOn (fun x=> -R x*p x^2) (Icc l r):=hR.neg.mul (hp.continuous.pow 2).continuousOn
  have H1:(∫ x in Ioo l r,(deriv p x-D x*p x)^2)+(∫ x in Ioo l r,-R x*p x^2)+(∫ x in Ioo l r,H x)=∫ x in Ioo l r,(deriv p x)^2:=by
    rw [←integral_add (hI _ h1) (hI _ h2)]
    have h12:IntegrableOn (fun x=>(deriv p x-D x*p x)^2+-R x*p x^2) (Ioo l r):=(hI _ h1).add (hI _ h2)
    rw [←integral_add h12 (hI _ hH)]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold H;ring
  rw [hF] at H1
  have E:(fun x=>-R x*p x^2)=(fun x=>-deriv (deriv φ) x/φ x*p x^2):=by funext x;unfold R;rw [neg_div]
  rw [E] at H1
  unfold D G at H1
  linarith
theorem cap_scalar_ground_lower {l r bl br:ℝ} (hlr:l<r) {φ p:ℝ→ℝ} (hφ:ContDiff ℝ 2 φ)
    (hpos:∀ x∈Icc l r,0<φ x) (hp:ContDiff ℝ 1 p)
    (hLeft:0≤(bl-deriv φ l/φ l)*p l^2) (hRight:0≤(br+deriv φ r/φ r)*p r^2):
    (∫ x in Ioo l r,-(deriv (deriv φ) x)/φ x*p x^2)≤
      (∫ x in Ioo l r,(deriv p x)^2)+bl*p l^2+br*p r^2 := by
  have H:=cap_scalar_ground_transform hlr hφ hpos hp
  dsimp only at H
  have h0:0≤∫ x in Ioo l r,(deriv p x-deriv φ x/φ x*p x)^2:=integral_nonneg fun _=>sq_nonneg _
  linarith
#print axioms cap_scalar_ground_transform
#print axioms cap_scalar_ground_lower
end RobinFull
