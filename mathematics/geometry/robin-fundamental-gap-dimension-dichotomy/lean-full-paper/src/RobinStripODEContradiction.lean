import RobinStripODELocal
import RobinScalarODEProportion
import RobinContinuousOnAE
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1600000
theorem scalar_ode_proportion_convex (J:Set ℝ) (hJ:Convex ℝ J) {q F P G Q:ℝ→ℝ}
    (hq:ContinuousOn q J)
    (hF:∀ t∈J,HasDerivAt F (P t) t) (hP:∀ t∈J,HasDerivAt P (q t*F t) t)
    (hG:∀ t∈J,HasDerivAt G (Q t) t) (hQ:∀ t∈J,HasDerivAt Q (q t*G t) t)
    {x:ℝ} (hx:x∈J) (hn:F x≠0) (hdet:F x*Q x-G x*P x=0):
    ∃ c:ℝ,∀ y∈J,G y=c*F y ∧ Q y=c*P y := by
  let c:=G x/F x
  have h1:G x=c*F x:=by unfold c;field_simp
  have h2:Q x=c*P x:=by unfold c;field_simp;nlinarith
  refine ⟨c,?_⟩
  intro y hy
  have hS:Icc (min x y) (max x y)⊆J:=hJ.ordConnected.out (by cases le_total x y with | inl H=>simpa [min_eq_left H] using hx | inr H=>simpa [min_eq_right H] using hy)
    (by cases le_total x y with | inl H=>simpa [max_eq_right H] using hy | inr H=>simpa [max_eq_left H] using hx)
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_const (c:=(1:ℝ))).add (hq.mono hS))
  have hU (t:ℝ) (ht:t∈Icc (min x y) (max x y)):HasDerivAt (fun t=>G t-c*F t) (1*(Q t-c*P t)) t:=by
    convert (hG t (hS ht)).sub ((hF t (hS ht)).const_mul c) using 1 <;> ring
  have hV (t:ℝ) (ht:t∈Icc (min x y) (max x y)):HasDerivAt (fun t=>Q t-c*P t) (q t*(G t-c*F t)) t:=by
    convert (hQ t (hS ht)).sub ((hP t (hS ht)).const_mul c) using 1 <;> ring
  have H:=real_pair_ode_zero_interval hU hV (C:=max C 0) (le_max_right _ _)
    (fun t ht=>(hC t ht).trans (le_max_left _ _)) ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
    (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
  exact ⟨sub_eq_zero.mp H.1,sub_eq_zero.mp H.2⟩
theorem weak_pair_ode_proportion (J:Set ℝ) (hJ:IsOpen J) (hC:Convex ℝ J) (A B G H q:ℝ→ℝ)
    (hAm:Measurable A) (hBm:Measurable B) (hGm:Measurable G) (hHm:Measurable H) (hqm:Measurable q) (hq:ContinuousOn q J)
    (hAL:IntervalLocalIntegral J A) (hBL:IntervalLocalIntegral J B)
    (hGL:IntervalLocalIntegral J G) (hHL:IntervalLocalIntegral J H)
    (hQL:IntervalLocalIntegral J (fun x=>q x*A x)) (hRL:IntervalLocalIntegral J (fun x=>q x*G x))
    (hA:IntervalWeakDerivative J A B) (hB:IntervalWeakDerivative J B (fun x=>q x*A x))
    (hG:IntervalWeakDerivative J G H) (hH:IntervalWeakDerivative J H (fun x=>q x*G x))
    (hW:∀ᵐ x ∂volume.restrict J,A x*H x-G x*B x=0) (hn:¬(A=ᵐ[volume.restrict J] 0)):
    ∃ c:ℝ,G=ᵐ[volume.restrict J] fun x=>c*A x := by
  obtain ⟨F,P,hFc,hPc,hFa,hPa,hFP⟩:=global_weak_pair_ODE J hJ hAm hBm hqm hq hAL hBL hQL hA hB
  obtain ⟨U,Q,hUc,hQc,hUa,hQa,hUQ⟩:=global_weak_pair_ODE J hJ hGm hHm hqm hq hGL hHL hRL hG hH
  have hDet:∀ x∈J,F x*Q x-U x*P x=0:=by
    apply continuousOn_ae_zero_open hJ ((hFc.mul hQc).sub (hUc.mul hPc))
    filter_upwards [hFa,hPa,hUa,hQa,hW] with x h1 h2 h3 h4 h5
    rwa [h1,h2,h3,h4] at h5
  have hN:∃ x∈J,F x≠0:=by
    by_contra! H
    apply hn
    filter_upwards [hFa,ae_restrict_mem hJ.measurableSet] with x hx hJx
    exact hx.trans (H x hJx)
  obtain ⟨x,hx,hxN⟩:=hN
  obtain ⟨c,hc⟩:=scalar_ode_proportion_convex J hC hq (fun t ht=>(hFP t ht).1) (fun t ht=>(hFP t ht).2)
    (fun t ht=>(hUQ t ht).1) (fun t ht=>(hUQ t ht).2) hx hxN (hDet x hx)
  refine ⟨c,?_⟩
  filter_upwards [hFa,hUa,ae_restrict_mem hJ.measurableSet] with y h1 h2 hy
  rw [h2,(hc y hy).1,←h1]
#print axioms scalar_ode_proportion_convex
#print axioms weak_pair_ode_proportion
end RobinFull
