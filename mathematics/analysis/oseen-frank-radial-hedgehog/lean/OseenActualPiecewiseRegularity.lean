import OseenActualTimeSchedule
import OseenActualChartGeometry
open Set Filter Real
noncomputable section
namespace OseenRecovery

theorem continuousIfLe (f g : ℝ→ℝ) (a:ℝ) (hf:Continuous f) (hg:Continuous g)
    (he:f a=g a) : Continuous (fun x=>if x≤a then f x else g x) := by
  apply Continuous.if _ hf hg
  intro x hx
  have hh : frontier {x:ℝ | x≤a}={a} := frontier_Iic
  rw [hh,mem_singleton_iff] at hx
  subst x; exact he

theorem continuousIfLt (f g : ℝ→ℝ) (a:ℝ) (hf:Continuous f) (hg:Continuous g)
    (he:f a=g a) : Continuous (fun x=>if x<a then f x else g x) := by
  apply Continuous.if _ hf hg
  intro x hx
  have hh : frontier {x:ℝ | x<a}={a} := frontier_Iio
  rw [hh,mem_singleton_iff] at hx
  subst x; exact he

theorem taper_continuous (l0 l r r0:ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0) : Continuous (taper l0 l r r0) := by
  have hl : l-l0≠0 := sub_ne_zero.mpr h1.ne'
  have hr : r0-r≠0 := sub_ne_zero.mpr h3.ne'
  unfold taper
  apply continuousIfLe _ _ _ continuous_const
  · apply continuousIfLt _ _ _ (by fun_prop)
    · apply continuousIfLe _ _ _ continuous_const
      · apply continuousIfLt _ _ _ (by fun_prop) continuous_const
        simp
      · simp [h3,hr]
    · simp [hl,h2.le]
  · simp [h1]

theorem taper_derivative (l0 l r r0 θ:ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0)
    (h0:θ≠l0) (hl:θ≠l) (hr:θ≠r) (h4:θ≠r0) :
    HasDerivAt (taper l0 l r r0) (taperSlope l0 l r r0 θ) θ := by
  by_cases hθ0:θ<l0
  · have hs : taperSlope l0 l r r0 θ=0 := by simp [taperSlope,not_lt.mpr hθ0.le,not_lt.mpr (hθ0.le.trans (h1.le.trans h2.le))]
    rw [hs]
    apply (hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hθ0] with x hx
    simp [taper,le_of_lt (show x<l0 from hx)]
  · have h0θ:l0<θ := lt_of_le_of_ne (le_of_not_gt hθ0) (Ne.symm h0)
    by_cases hθl:θ<l
    · have hs : taperSlope l0 l r r0 θ=1/(l-l0) := by simp [taperSlope,h0θ,hθl]
      rw [hs]
      have hd : HasDerivAt (fun x : ℝ=>(x-l0)/(l-l0)) (1/(l-l0)) θ :=
        ((hasDerivAt_id θ).sub_const l0).div_const (l-l0)
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds h0θ hθl] with x hx
      simp [taper,not_le.mpr hx.1,hx.2]
    · have hlθ:l<θ := lt_of_le_of_ne (le_of_not_gt hθl) (Ne.symm hl)
      by_cases hθr:θ<r
      · have hs : taperSlope l0 l r r0 θ=0 := by simp [taperSlope,not_lt.mpr hlθ.le,not_lt.mpr hθr.le]
        rw [hs]
        apply (hasDerivAt_const θ (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hlθ hθr] with x hx
        simp [taper,not_le.mpr (h1.trans hx.1),not_lt.mpr hx.1.le,hx.2.le]
      · have hrθ:r<θ := lt_of_le_of_ne (le_of_not_gt hθr) (Ne.symm hr)
        by_cases hθ4:θ<r0
        · have hs : taperSlope l0 l r r0 θ= -1/(r0-r) := by simp [taperSlope,not_lt.mpr hlθ.le,hrθ,hθ4]
          rw [hs]
          have hd : HasDerivAt (fun x:ℝ=>(r0-x)/(r0-r)) (-1/(r0-r)) θ := by
            convert ((hasDerivAt_const θ r0).sub (hasDerivAt_id θ)).div_const (r0-r) using 1; norm_num
          apply hd.congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds hrθ hθ4] with x hx
          simp [taper,not_le.mpr (h1.trans (h2.trans hx.1)),not_lt.mpr (h2.trans hx.1).le,not_le.mpr hx.1,hx.2]
        · have hr0θ:r0<θ := lt_of_le_of_ne (le_of_not_gt hθ4) (Ne.symm h4)
          have hs : taperSlope l0 l r r0 θ=0 := by simp [taperSlope,not_lt.mpr hlθ.le,not_lt.mpr hr0θ.le]
          rw [hs]
          apply (hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hr0θ] with x hx
          have hx' : r0<x := hx
          simp [taper,not_le.mpr (h1.trans (h2.trans (h3.trans hx'))),not_lt.mpr (h2.trans (h3.trans hx')).le,not_le.mpr (h3.trans hx'),not_lt.mpr hx'.le]

theorem scheduleA_continuous (T:ℝ) (hT:32<T) : Continuous (scheduleA T) := by
  unfold scheduleA
  apply continuousIfLe _ _ _ continuous_const
  · apply continuousIfLe _ _ _ (by unfold firstA; fun_prop)
    · apply continuousIfLe _ _ _ (by unfold middleA; fun_prop) continuous_const
      simp [middleA]
    · simp [firstA,middleA,hT.le]
  · simp [firstA]

theorem scheduleB_continuous (T γ:ℝ) (hT:32<T) (hγ:0<γ) : Continuous (scheduleB T γ) := by
  unfold scheduleB
  apply continuousIfLe _ _ _ continuous_const
  · apply continuousIfLe _ _ _ (by unfold firstB firstA; fun_prop)
    · apply continuousIfLe _ _ _ (by unfold middleB middleA; fun_prop)
      · apply continuousIfLe _ _ _ (by unfold transitionB; fun_prop) continuous_const
        unfold transitionB; field_simp [hγ.ne'] <;> ring
      · simp [middleB,middleA,transitionB,show T≤T+γ by linarith] <;> norm_num
    · simp [firstB,firstA,middleB,middleA,hT.le]
  · simp [firstB,firstA]

theorem scheduleDerivatives (T γ t:ℝ) (hT:32<T) (hγ:0<γ) (ht:0<t)
    (h32:t≠32) (htT:t≠T) (htγ:t≠T+γ) :
    HasDerivAt (scheduleA T) (scheduleD T t) t ∧
      HasDerivAt (scheduleB T γ) (scheduleBp T γ t) t := by
  by_cases hlt:t<32
  · have hd : scheduleD T t=firstD T t := by simp [scheduleD,not_le.mpr ht,hlt.le]
    have hb : scheduleBp T γ t=(5/4)*firstA T t*firstD T t := by simp [scheduleBp,not_le.mpr ht,hlt.le]
    rw [hd,hb]
    constructor
    · apply (firstA_derivative T t).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht hlt] with x hx; simp [scheduleA,not_le.mpr hx.1,hx.2.le]
    · have hB : HasDerivAt (firstB T) ((5/4)*firstA T t*firstD T t) t := by
        convert (((firstA_derivative T t).pow 2).const_mul 5).div_const 8 using 1
        simp; ring
      apply hB.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht hlt] with x hx; simp [scheduleB,not_le.mpr hx.1,hx.2.le]
  · have h32t:32<t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h32)
    by_cases htT':t<T
    · have hd : scheduleD T t=middleD T t := by simp [scheduleD,not_le.mpr ht,not_le.mpr h32t,htT'.le]
      have hb : scheduleBp T γ t=(5/4)*middleA T t*middleD T t := by simp [scheduleBp,not_le.mpr ht,not_le.mpr h32t,htT'.le]
      rw [hd,hb]
      constructor
      · apply (middleA_derivative T t).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h32t htT'] with x hx; simp [scheduleA,not_le.mpr (lt_trans (by norm_num : (0:ℝ)<32) hx.1),not_le.mpr hx.1,hx.2.le]
      · have hB : HasDerivAt (middleB T) ((5/4)*middleA T t*middleD T t) t := by
          convert (((middleA_derivative T t).pow 2).const_mul 5).div_const 8 using 1
          simp; ring
        apply hB.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h32t htT'] with x hx; simp [scheduleB,not_le.mpr (lt_trans (by norm_num : (0:ℝ)<32) hx.1),not_le.mpr hx.1,hx.2.le]
    · have hTt:T<t := lt_of_le_of_ne (le_of_not_gt htT') (Ne.symm htT)
      have hd : scheduleD T t=0 := by simp [scheduleD,not_le.mpr ht,not_le.mpr h32t,not_le.mpr hTt]
      rw [hd]
      constructor
      · apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hTt] with x hx
        have hx' : T<x:=hx
        simp [scheduleA,not_le.mpr (lt_trans (by linarith : 0<T) hx'),not_le.mpr (hT.trans hx'),not_le.mpr hx']
      · by_cases hlt':t<T+γ
        · have hb : scheduleBp T γ t= -1/(16*γ) := by simp [scheduleBp,not_le.mpr ht,not_le.mpr h32t,not_le.mpr hTt,hlt'.le]
          rw [hb]
          apply (transitionB_derivative T γ t).congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds hTt hlt'] with x hx
          simp [scheduleB,not_le.mpr (lt_trans (by linarith : 0<T) hx.1),not_le.mpr (hT.trans hx.1),not_le.mpr hx.1,hx.2.le]
        · have hγt:T+γ<t := lt_of_le_of_ne (le_of_not_gt hlt') (Ne.symm htγ)
          have hb : scheduleBp T γ t=0 := by simp [scheduleBp,not_le.mpr ht,not_le.mpr h32t,not_le.mpr hTt,not_le.mpr hγt]
          rw [hb]
          apply (hasDerivAt_const t (9/16:ℝ)).congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hγt] with x hx
          have hx' : T+γ<x:=hx
          have hxT : T<x := (by linarith : T<T+γ).trans hx'
          simp [scheduleB,not_le.mpr (lt_trans (by linarith : 0<T) hxT),not_le.mpr (hT.trans hxT),not_le.mpr hxT,not_le.mpr hx']

#print axioms taper_continuous
#print axioms taper_derivative
#print axioms scheduleA_continuous
#print axioms scheduleB_continuous
#print axioms scheduleDerivatives
end OseenRecovery
