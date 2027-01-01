import RobinColumnLocalODE
import RobinContinuousLocalGlue
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem column_global_ODE (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (w : H1 K) (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z))
    (b E : ℝ)
    (hP : IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K w)
        (fun x=>(2*b-E*columnHeight K x)*columnProfile K w x)) :
      ∃ F P : ℝ→ℝ,ContinuousOn F (Ioo 0 1) ∧ ContinuousOn P (Ioo 0 1) ∧
        columnProfile K w=ᵐ[volume.restrict (Ioo 0 1)] F ∧
        columnMomentum K w=ᵐ[volume.restrict (Ioo 0 1)] P ∧
        ∀ t∈Ioo (0:ℝ) 1,HasDerivAt F (P t/columnHeight K t) t ∧
          HasDerivAt P ((2*b-E*columnHeight K t)*F t) t := by
  classical
  let I:=Ioo (0:ℝ) 1
  have hx (x:I):=column_local_ODE D K h w hF b E hP x.property
  choose c d hc hcx hxd hd f p hf hp hfa hpa hDer using hx
  let U (x:I):=Ioo (c x) (d x)
  have hU (x:I):IsOpen (U x):=isOpen_Ioo
  have hUi (x:I):(x:ℝ)∈U x:=⟨hcx x,hxd x⟩
  have hSub (x:I):U x⊆I:=fun t ht=>⟨(hc x).trans ht.1,ht.2.trans (hd x)⟩
  obtain ⟨F,hFc,hFae,hFe⟩:=local_continuous_glue I isOpen_Ioo (columnProfile K w) U hU hUi hSub f hf hfa
  obtain ⟨P,hPc,hPae,hPe⟩:=local_continuous_glue I isOpen_Ioo (columnMomentum K w) U hU hUi hSub p hp hpa
  refine ⟨F,P,hFc,hPc,hFae,hPae,?_⟩
  intro t ht
  let x:I:=⟨t,ht⟩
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
#print axioms column_global_ODE
end RobinFull
