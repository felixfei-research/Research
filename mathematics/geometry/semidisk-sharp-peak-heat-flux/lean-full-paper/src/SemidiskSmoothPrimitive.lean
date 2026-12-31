import SemidiskAngularSmoothWronskian
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def compactPrimitive (F:ℝ→ℝ) (t:ℝ):ℝ:=∫ r in 0..t,F r

theorem compactPrimitive_deriv {F:ℝ→ℝ} (hF:Continuous F) (t:ℝ):
    HasDerivAt (compactPrimitive F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt

theorem compactPrimitive_smooth {F:ℝ→ℝ} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (compactPrimitive F):=by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t=>(compactPrimitive_deriv hF.continuous t).differentiableAt,
    (show deriv (compactPrimitive F)=F from funext fun t=>(compactPrimitive_deriv hF.continuous t).deriv).symm ▸ hF⟩

theorem compactPrimitive_zero_left {F:ℝ→ℝ} (hF:Continuous F) {a t:ℝ}
    (ha:0≤a) (ht:t≤a) (hs:∀ x≤a,F x=0):
    compactPrimitive F t=0 := by
  unfold compactPrimitive
  calc
    (∫ r in 0..t,F r)=(∫ r in 0..t,(0:ℝ)):=intervalIntegral.integral_congr (fun r hr=>hs r (hr.2.trans (max_le ha ht)))
    _=0:=by simp

theorem compactPrimitive_total_right {F:ℝ→ℝ} (hF:Continuous F) (hI:Integrable F)
    {a b t:ℝ} (ha:0<a) (hab:a<b) (ht:b≤t) (hs:tsupport F⊆Ioo a b):
    compactPrimitive F t=∫ r,F r := by
  have ht0:0≤t:=ha.le.trans (hab.le.trans ht)
  rw [compactPrimitive,intervalIntegral.integral_of_le ht0,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr:r∈Ioc 0 t
  · simp [hr]
  · rw [indicator_of_notMem hr]
    by_contra H
    have h:=hs (subset_tsupport F (Ne.symm H))
    exact hr ⟨ha.trans h.1,h.2.le.trans ht⟩

theorem compactPrimitive_nonneg {L R:ℝ→ℝ} (hL:Continuous L) (hR:Continuous R)
    (hLi:Integrable L) (hRi:Integrable R) (hLp:∀ x,0≤L x) (hRp:∀ x,0≤R x)
    (hLn:(∫x,L x)=1) (hRn:(∫x,R x)=1)
    {a b c d:ℝ} (ha:0<a) (hab:a<b) (hbc:b≤c) (hcd:c<d)
    (hLs:tsupport L⊆Ioo a b) (hRs:tsupport R⊆Ioo c d) (t:ℝ):
    0≤compactPrimitive (fun x=>L x-R x) t := by
  have hLz:∀ x≤a,L x=0:=fun x hx=>notMem_tsupport_iff_eventuallyEq.mp (fun H=>not_lt_of_ge hx (hLs H).1) |>.self_of_nhds
  have hRz:∀ x≤c,R x=0:=fun x hx=>notMem_tsupport_iff_eventuallyEq.mp (fun H=>not_lt_of_ge hx (hRs H).1) |>.self_of_nhds
  unfold compactPrimitive
  rw [intervalIntegral.integral_sub (hL.intervalIntegrable 0 t) (hR.intervalIntegrable 0 t)]
  by_cases ht:t≤0
  · have h1:=compactPrimitive_zero_left hL ha.le (ht.trans ha.le) hLz
    have h2:=compactPrimitive_zero_left hR (ha.le.trans (hab.le.trans hbc)) (ht.trans (ha.le.trans (hab.le.trans hbc))) hRz
    change 0≤compactPrimitive L t-compactPrimitive R t
    rw [h1,h2,sub_self]
  · have ht0:0≤t:=le_of_not_ge ht
    by_cases htc:t≤c
    · have h2:=compactPrimitive_zero_left hR (ha.le.trans (hab.le.trans hbc)) htc hRz
      change 0≤compactPrimitive L t-compactPrimitive R t
      rw [h2,sub_zero,compactPrimitive,intervalIntegral.integral_of_le ht0]
      exact integral_nonneg hLp
    · have h1:=compactPrimitive_total_right hL hLi ha hab (hbc.trans (le_of_not_ge htc)) hLs
      change 0≤compactPrimitive L t-compactPrimitive R t
      rw [h1,hLn,compactPrimitive,intervalIntegral.integral_of_le ht0]
      rw [sub_nonneg,←hRn]
      exact setIntegral_le_integral hRi (ae_of_all _ hRp)

#print axioms compactPrimitive_deriv
#print axioms compactPrimitive_smooth
#print axioms compactPrimitive_zero_left
#print axioms compactPrimitive_total_right
#print axioms compactPrimitive_nonneg
end SemidiskPhysical
