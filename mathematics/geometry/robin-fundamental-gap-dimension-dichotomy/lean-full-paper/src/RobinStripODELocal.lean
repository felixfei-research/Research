import RobinColumnLocalODE
import RobinContinuousLocalGlue
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 1500000
theorem local_weak_pair_ODE (J:Set ℝ) (hJ:IsOpen J) {A B q:ℝ→ℝ}
    (hAm:Measurable A) (hBm:Measurable B) (hqm:Measurable q) (hq:ContinuousOn q J)
    (hAL:IntervalLocalIntegral J A) (hBL:IntervalLocalIntegral J B)
    (hQL:IntervalLocalIntegral J (fun x=>q x*A x))
    (hA:IntervalWeakDerivative J A B) (hB:IntervalWeakDerivative J B (fun x=>q x*A x)) {x:ℝ} (hx:x∈J) :
    ∃ c d:ℝ,c<x ∧ x<d ∧ Ioo c d⊆J ∧ ∃ F P:ℝ→ℝ,
      Continuous F ∧ Continuous P ∧ A=ᵐ[volume.restrict (Ioo c d)] F ∧ B=ᵐ[volume.restrict (Ioo c d)] P ∧
      ∀ t∈Ioo c d,HasDerivAt F (P t) t ∧ HasDerivAt P (q t*F t) t := by
  obtain ⟨r,hr,hrJ⟩:=Metric.isOpen_iff.mp hJ x hx
  let a:=x-r/2
  let b:=x+r/2
  let c:=x-r/4
  let d:=x+r/4
  have hI:Icc a b⊆J:=by
    intro t ht
    apply hrJ
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by dsimp [a] at ht;linarith [ht.1],by dsimp [b] at ht;linarith [ht.2]⟩
  have hac:a<c:=by dsimp [a,c];linarith
  have hdb:d<b:=by dsimp [d,b];linarith
  have hcx:c<x:=by dsimp [c];linarith
  have hxd:x<d:=by dsimp [d];linarith
  have hS:Ioo c d⊆J:=fun t ht=>hI ⟨hac.le.trans ht.1.le,ht.2.le.trans hdb.le⟩
  obtain ⟨F,hFc,hFae,hFInc⟩:=interval_local_continuous_rep hAm hBm hAL hBL hA hI hac hdb
  obtain ⟨P,hPc,hPae,hPInc⟩:=interval_local_continuous_rep hBm (hqm.mul hAm) hBL hQL hB hI hac hdb
  have hFa:=ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo c d⊆Icc c d) hFae
  have hPa:=ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo c d⊆Icc c d) hPae
  have hQa:(fun t=>q t*A t)=ᵐ[volume.restrict (Ioo c d)] fun t=>q t*F t:=hFa.mono fun t ht=>by change q t*A t=q t*F t;rw [ht]
  refine ⟨c,d,hcx,hxd,hS,F,P,hFc,hPc,hFa,hPa,?_⟩
  intro t ht
  have hQC:ContinuousAt q t:=(hq.continuousWithinAt (hS ht)).continuousAt (hJ.mem_nhds (hS ht))
  have hLocal {j k:ℝ→ℝ} (hAE:j=ᵐ[volume.restrict (Ioo c d)] k) (y:ℝ) (hy:y∈Ioo c d):
      (∫ z in t..y,j z)=∫ z in t..y,k z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hAE] with z hz hz'
    apply hz
    have hz'':z∈uIcc t y:=uIoc_subset_uIcc hz'
    rw [uIcc] at hz''
    exact ⟨(lt_min ht.1 hy.1).trans_le hz''.1,hz''.2.trans_lt (max_lt ht.2 hy.2)⟩
  constructor
  · apply hasDerivAt_of_local_increment ht hPc.measurable hPc.continuousAt
    intro y hy
    exact (hFInc t y ht hy).trans (hLocal hPa y hy)
  · apply hasDerivAt_of_local_increment ht (hqm.mul hFc.measurable) (hQC.mul hFc.continuousAt)
    intro y hy
    exact (hPInc t y ht hy).trans (hLocal hQa y hy)
theorem global_weak_pair_ODE (J:Set ℝ) (hJ:IsOpen J) {A B q:ℝ→ℝ}
    (hAm:Measurable A) (hBm:Measurable B) (hqm:Measurable q) (hq:ContinuousOn q J)
    (hAL:IntervalLocalIntegral J A) (hBL:IntervalLocalIntegral J B) (hQL:IntervalLocalIntegral J (fun x=>q x*A x))
    (hA:IntervalWeakDerivative J A B) (hB:IntervalWeakDerivative J B (fun x=>q x*A x)):
    ∃ F P:ℝ→ℝ,ContinuousOn F J ∧ ContinuousOn P J ∧ A=ᵐ[volume.restrict J] F ∧ B=ᵐ[volume.restrict J] P ∧
      ∀ t∈J,HasDerivAt F (P t) t ∧ HasDerivAt P (q t*F t) t := by
  classical
  have H (x:J):=local_weak_pair_ODE J hJ hAm hBm hqm hq hAL hBL hQL hA hB x.property
  choose c d hcx hxd hSub f p hf hp hfa hpa hDer using H
  let U (x:J):=Ioo (c x) (d x)
  have hU (x:J):IsOpen (U x):=isOpen_Ioo
  have hUi (x:J):(x:ℝ)∈U x:=⟨hcx x,hxd x⟩
  obtain ⟨F,hFc,hFae,hFe⟩:=local_continuous_glue J hJ A U hU hUi hSub f hf hfa
  obtain ⟨P,hPc,hPae,hPe⟩:=local_continuous_glue J hJ B U hU hUi hSub p hp hpa
  refine ⟨F,P,hFc,hPc,hFae,hPae,?_⟩
  intro t ht
  let x:J:=⟨t,ht⟩
  have H:=hDer x t (hUi x)
  constructor
  · rw [hPe x (hUi x)]
    apply H.1.congr_of_eventuallyEq
    filter_upwards [(hU x).eventually_mem (hUi x)] with y hy
    exact hFe x hy
  · rw [hFe x (hUi x)]
    apply H.2.congr_of_eventuallyEq
    filter_upwards [(hU x).eventually_mem (hUi x)] with y hy
    exact hPe x hy
#print axioms local_weak_pair_ODE
#print axioms global_weak_pair_ODE
end RobinFull
