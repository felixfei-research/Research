import ChasmanRadialScalarAnnihilator

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 800000

structure PlateScalarTest where
  f:ℝ→ℝ
  smooth:ContDiff ℝ plateSmoothOrder f
  compact:HasCompactSupport f
  inside:tsupport f⊆Ioo (0:ℝ) 1

lemma PlateScalarTest.local_bounds (T:PlateScalarTest):
    ∃a b:ℝ,0<a∧a≤b∧b<1∧tsupport T.f⊆Icc a b:=by
  by_cases h:(tsupport T.f).Nonempty
  · let a:=sInf (tsupport T.f)
    let b:=sSup (tsupport T.f)
    have hA:a∈tsupport T.f:=T.compact.sInf_mem h
    have hB:b∈tsupport T.f:=T.compact.sSup_mem h
    exact ⟨a,b,(T.inside hA).1,csInf_le T.compact.bddBelow hB,(T.inside hB).2,
      fun x hx=>⟨csInf_le T.compact.bddBelow hx,le_csSup T.compact.bddAbove hx⟩⟩
  · exact ⟨1/4,3/4,by norm_num,by norm_num,by norm_num,by simp [Set.not_nonempty_iff_eq_empty.mp h]⟩

lemma plate_scalar_test_zero_outside {T:PlateScalarTest}{x:ℝ}(hx:x∉Ioo (0:ℝ) 1):T.f x=0:=by
  by_contra H
  exact hx (T.inside (subset_tsupport _ H))

lemma plate_scalar_test_deriv_support (T:PlateScalarTest):tsupport (deriv T.f)⊆tsupport T.f:=
  closure_minimal support_deriv_subset isClosed_closure

def PlateScalarTest.derivative (T:PlateScalarTest):PlateScalarTest where
  f:=deriv T.f
  smooth:=plate_smooth_deriv T.smooth
  compact:=T.compact.deriv
  inside:=(plate_scalar_test_deriv_support T).trans T.inside

lemma plate_scalar_interval_integral_eq (T:PlateScalarTest):
    (∫x in Ioc (0:ℝ) 1,T.f x)=∫x,T.f x:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact plate_scalar_test_zero_outside (fun H=>hx ⟨H.1,H.2.le⟩)

lemma plate_scalar_derivative_integral_zero (T:PlateScalarTest):
    (∫x in Ioc (0:ℝ) 1,deriv T.f x)=0:=by
  rw [←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _=>((T.smooth.differentiable plate_smooth_order_one) x).hasDerivAt)
      ((plate_smooth_deriv T.smooth).continuous.intervalIntegrable _ _)]
  rw [plate_scalar_test_zero_outside (T:=T) (by simp),plate_scalar_test_zero_outside (T:=T) (by simp),sub_zero]

def plateScalarPrimitive (f:ℝ→ℝ)(x:ℝ):ℝ:=∫r in (0:ℝ)..x,f r

lemma plate_scalar_primitive_deriv {f:ℝ→ℝ}(hf:Continuous f)(x:ℝ):
    HasDerivAt (plateScalarPrimitive f) (f x) x:=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma plate_scalar_primitive_smooth {f:ℝ→ℝ}(hf:ContDiff ℝ plateSmoothOrder f):
    ContDiff ℝ plateSmoothOrder (plateScalarPrimitive f):=by
  have D:∀x,HasDerivAt (plateScalarPrimitive f) (f x) x:=plate_scalar_primitive_deriv hf.continuous
  have hD:Differentiable ℝ (plateScalarPrimitive f):=fun x=>(D x).differentiableAt
  have E:deriv (plateScalarPrimitive f)=f:=funext (fun x=>(D x).deriv)
  apply contDiff_infty.mpr
  intro n
  cases n with
  | zero=>exact contDiff_zero.mpr hD.continuous
  | succ n=>
    have H:(↑(n+1):WithTop ℕ∞)=(n:WithTop ℕ∞)+1:=by exact_mod_cast rfl
    rw [H]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hD,?_,?_⟩
    · intro he;norm_cast at he
    · rw [E]
      exact contDiff_infty.mp hf n

lemma plate_scalar_primitive_zero_left (T:PlateScalarTest){a x:ℝ}(ha:0<a)
    (hS:tsupport T.f⊆Icc a 1)(hx:x<a):plateScalarPrimitive T.f x=0:=by
  unfold plateScalarPrimitive
  have E:EqOn T.f (fun _=>0) (uIcc (0:ℝ) x):=by
    intro r hr
    have H:r≤max 0 x:=hr.2
    have hlt:r<a:=H.trans_lt (max_lt ha hx)
    by_contra h
    exact (not_le_of_gt hlt) (hS (subset_tsupport _ h)).1
  rw [intervalIntegral.integral_congr E]
  simp

lemma plate_scalar_primitive_zero_right (T:PlateScalarTest){b x:ℝ}(hb:b<1)
    (hS:tsupport T.f⊆Icc 0 b)(hx:b<x)(hZero:(∫r in Ioc (0:ℝ) 1,T.f r)=0):
    plateScalarPrimitive T.f x=0:=by
  unfold plateScalarPrimitive
  have h1:∫r in (0:ℝ)..1,T.f r=0:=by
    rw [intervalIntegral.integral_of_le (by norm_num),hZero]
  have E:EqOn T.f (fun _=>0) (uIcc (1:ℝ) x):=by
    intro r hr
    have H:min 1 x≤r:=hr.1
    have hlt:b<r:=(lt_min hb hx).trans_le H
    by_contra h
    exact (not_le_of_gt hlt) (hS (subset_tsupport _ h)).2
  have h2:∫r in (1:ℝ)..x,T.f r=0:=by rw [intervalIntegral.integral_congr E];simp
  rw [←intervalIntegral.integral_add_adjacent_intervals (T.smooth.continuous.intervalIntegrable 0 1)
    (T.smooth.continuous.intervalIntegrable 1 x),h1,h2,add_zero]

/-- Every smooth compact test of integral zero is exactly the derivative
of another smooth compact test on the same open interval. -/
theorem plate_scalar_zero_mean_primitive (T:PlateScalarTest)
    (hZ:(∫r in Ioc (0:ℝ) 1,T.f r)=0):∃P:PlateScalarTest,deriv P.f=T.f:=by
  obtain ⟨a,b,ha,hab,hb,hS⟩:=T.local_bounds
  have hSL:tsupport T.f⊆Icc a 1:=fun _ hx=>⟨(hS hx).1,(hS hx).2.trans hb.le⟩
  have hSR:tsupport T.f⊆Icc 0 b:=fun _ hx=>⟨ha.le.trans (hS hx).1,(hS hx).2⟩
  have hP:tsupport (plateScalarPrimitive T.f)⊆Icc a b:=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra H
    have E:x<a∨b<x:=by by_contra! he;exact H ⟨he.1,he.2⟩
    rcases E with h|h
    · exact hx (plate_scalar_primitive_zero_left T ha hSL h)
    · exact hx (plate_scalar_primitive_zero_right T hb hSR h hZ)
  let P:PlateScalarTest:=⟨plateScalarPrimitive T.f,plate_scalar_primitive_smooth T.smooth,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hP),
    hP.trans (fun x hx=>⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩)⟩
  exact ⟨P,funext (fun x=>(plate_scalar_primitive_deriv T.smooth.continuous x).deriv)⟩

/-- A smooth compact integral-one scalar bump lies strictly inside the
physical radial interval. -/
theorem plate_scalar_normalized_test:∃T:PlateScalarTest,(∫r in Ioc (0:ℝ) 1,T.f r)=1∧∀r,0≤T.f r:=by
  let b:ContDiffBump (1/2:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
  have hS:tsupport (b.normed volume)⊆Icc (1/4:ℝ) (3/4):=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq] at hx
    change |x-1/2|<1/4 at hx
    have E:=abs_lt.mp hx
    exact ⟨by linarith [E.1],by linarith [E.2]⟩
  let T:PlateScalarTest:=⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    hS.trans (fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)⟩
  refine ⟨T,?_,b.nonneg_normed⟩
  rw [plate_scalar_interval_integral_eq T]
  exact b.integral_normed

#print axioms plate_scalar_derivative_integral_zero
#print axioms plate_scalar_zero_mean_primitive
#print axioms plate_scalar_normalized_test
end
end ChasmanFreePlate
