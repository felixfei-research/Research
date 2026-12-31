import SemidiskSmoothPrimitive
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 1600000

theorem locallyIntegrable_compact_mul {W F:ℝ→ℝ} (hW:LocallyIntegrable W volume)
    (hF:Continuous F) (hc:HasCompactSupport F):Integrable (fun x=>W x*F x) := by
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuousOn hF.continuousOn
  have H:IntegrableOn (fun x=>W x*F x) (tsupport F) volume:=by
    have hAll:∀ x,‖F x‖≤max M 0:=by
      intro x
      by_cases hx:x∈tsupport F
      · exact (hM x hx).trans (le_max_left _ _)
      · have h0:=notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
        simp [h0]
    have hInt:Integrable W (volume.restrict (tsupport F)):=hW.integrableOn_isCompact hc
    simpa only [mul_comm] using hInt.bdd_mul hF.aestronglyMeasurable ⟨max M 0,hAll⟩
  have hE:(tsupport F).indicator (fun x=>W x*F x)=(fun x=>W x*F x):=by
    funext x
    by_cases hx:x∈tsupport F
    · simp [hx]
    · have h0:=notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
      simp [hx,h0]
  rw [←hE]
  exact H.integrable_indicator isClosed_closure.measurableSet

theorem smooth_two_bump_comparison {W:ℝ→ℝ} (hW:LocallyIntegrable W volume) {R:ℝ}
    (weak:∀ η:ℝ→ℝ,ContDiff ℝ ∞ η→(∀ r,0≤η r)→tsupport η⊆Ioo 0 R→(∫ r,W r*deriv η r)≤0)
    {L B:ℝ→ℝ} (hL:ContDiff ℝ ∞ L) (hB:ContDiff ℝ ∞ B)
    (hLp:∀ x,0≤L x) (hBp:∀ x,0≤B x)
    (hLn:(∫x,L x)=1) (hBn:(∫x,B x)=1)
    {a b c d:ℝ} (ha:0<a) (hab:a<b) (hbc:b≤c) (hcd:c<d) (hd:d<R)
    (hLs:tsupport L⊆Ioo a b) (hBs:tsupport B⊆Ioo c d) :
    (∫ x,W x*L x)≤∫ x,W x*B x := by
  have hLc:HasCompactSupport L:=(isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset isClosed_closure (hLs.trans Ioo_subset_Icc_self)
  have hBc:HasCompactSupport B:=(isCompact_Icc : IsCompact (Icc c d)).of_isClosed_subset isClosed_closure (hBs.trans Ioo_subset_Icc_self)
  have hLi:Integrable L volume:=hL.continuous.integrable_of_hasCompactSupport hLc
  have hBi:Integrable B volume:=hB.continuous.integrable_of_hasCompactSupport hBc
  let F:=fun x=>L x-B x
  let η:=compactPrimitive F
  have hF:ContDiff ℝ ∞ F:=hL.sub hB
  have hFs:tsupport F⊆Ioo a d:=by
    have hC:tsupport F⊆tsupport L∪tsupport B:=by
      apply closure_minimal _ (isClosed_closure.union isClosed_closure)
      intro t ht
      by_contra H
      have h1:=notMem_tsupport_iff_eventuallyEq.mp (not_or.mp H).1 |>.self_of_nhds
      have h2:=notMem_tsupport_iff_eventuallyEq.mp (not_or.mp H).2 |>.self_of_nhds
      exact ht (by simp [F,h1,h2])
    exact hC.trans (union_subset (hLs.trans fun x hx=>⟨hx.1,hx.2.trans_le (hbc.trans hcd.le)⟩)
      (hBs.trans fun x hx=>⟨(hab.trans_le hbc).trans hx.1,hx.2⟩))
  have hZero:∀ t≤a,F t=0:=fun t ht=>notMem_tsupport_iff_eventuallyEq.mp (fun H=>not_lt_of_ge ht (hFs H).1) |>.self_of_nhds
  have hηs:tsupport η⊆Ioo 0 R:=by
    have hK:tsupport η⊆Icc a d:=by
      apply closure_minimal _ isClosed_Icc
      intro t ht
      by_contra H
      have H':t<a∨d<t:=by simpa only [mem_Icc,not_and_or,not_le] using H
      rcases H' with h|h
      · exact ht (compactPrimitive_zero_left hF.continuous ha.le h.le hZero)
      · apply ht
        change compactPrimitive F t=0
        rw [compactPrimitive_total_right hF.continuous (hLi.sub hBi) ha (hab.trans_le (hbc.trans hcd.le)) h.le hFs]
        exact (integral_sub hLi hBi).trans (by rw [hLn,hBn,sub_self])
    exact hK.trans (fun t ht=>⟨ha.trans_le ht.1,ht.2.trans_lt hd⟩)
  have hηp:=compactPrimitive_nonneg hL.continuous hB.continuous hLi hBi hLp hBp hLn hBn ha hab hbc hcd hLs hBs
  have H:=weak η (compactPrimitive_smooth hF) hηp hηs
  have hD:deriv η=F:=funext (fun r=>(compactPrimitive_deriv hF.continuous r).deriv)
  rw [hD] at H
  have hWL:Integrable (fun x=>W x*L x):=locallyIntegrable_compact_mul hW hL.continuous hLc
  have hWB:Integrable (fun x=>W x*B x):=locallyIntegrable_compact_mul hW hB.continuous hBc
  simp only [F,mul_sub] at H
  rw [integral_sub hWL hWB] at H
  exact sub_nonpos.mp H

#print axioms locallyIntegrable_compact_mul
#print axioms smooth_two_bump_comparison
end SemidiskPhysical
