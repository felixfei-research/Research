import LondonActualCoordinateSplits
import LondonActualGroundFiberProjection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

def londonCoordinateGroundProj (g:X→ℝ)(F:(S→X)→ℝ)(i:S)(x:S→X):ℝ:=
  g (x i)*(∫t:X,g t*F (Function.update x i t) ∂μ)

/-- Actual arbitrary-coordinate ground projection on the finite
physical product measure, with measured contraction exactly matching
the one-body fiber. -/
theorem actual_london_coordinate_ground_projection (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:(S→X)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))(i:S):
    let P:=londonCoordinateGroundProj μ g F i
    Measurable P ∧ MemLp P 2 (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→X,F x*P x ∂Measure.pi (fun _:S=>μ))=(∫x:S→X,(P x)^2 ∂Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→X,(P x)^2 ∂Measure.pi (fun _:S=>μ))≤(∫x:S→X,(F x)^2 ∂Measure.pi (fun _:S=>μ)):=by
  intro P
  let e:=londonSingleCoordinateSplit (X:=X) i
  let ν:=Measure.pi (fun _:LondonExceptOne i=>μ)
  let mPi:=Measure.pi (fun _:S=>μ)
  have hE:MeasurePreserving e mPi (μ.prod ν):=london_single_coordinate_split_preserving μ i
  let G:=F ∘ e.symm
  have hGM:Measurable G:=hFM.comp e.symm.measurable
  have hG:MemLp G 2 (μ.prod ν):=hF.comp_measurePreserving (MeasurePreserving.symm e hE)
  let Q:=londonFiberGroundProj μ g G
  let c:=londonFiberGroundCoeff μ g G
  have H:=actual_london_ground_fiber_projection μ ν g hgM hg hNorm G hGM hG
  have hCM:Measurable c:=H.1
  have hQM:Measurable Q:=(hgM.comp measurable_fst).mul (hCM.comp measurable_snd)
  have hQ:MemLp Q 2 (μ.prod ν):=H.2.2.1
  have hEq:P=Q ∘ e:=by
    funext x
    unfold P londonCoordinateGroundProj Q londonFiberGroundProj londonFiberGroundCoeff G
    rw [Function.comp_apply]
    have h1:(e x).1=x i:=rfl
    rw [h1]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [Function.comp_apply,london_single_coordinate_split_symm_update (X:=X) i x t]
  have hF':F=G ∘ e:=by funext x;unfold G;rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
  have hP:MemLp P 2 mPi:=hEq.symm ▸ hQ.comp_measurePreserving hE
  have hRead:(∫x:S→X,(P x)^2 ∂mPi)=(∫p:X×(LondonExceptOne i→X),(Q p)^2 ∂μ.prod ν):=by
    rw [hEq]
    exact hE.integral_comp' (fun p=>(Q p)^2)
  have hFRead:(∫x:S→X,(F x)^2 ∂mPi)=(∫p:X×(LondonExceptOne i→X),(G p)^2 ∂μ.prod ν):=by
    nth_rw 1 [hF']
    exact hE.integral_comp' (fun p=>(G p)^2)
  have hCross:(∫x:S→X,F x*P x ∂mPi)=(∫p:X×(LondonExceptOne i→X),G p*Q p ∂μ.prod ν):=by
    nth_rw 1 [hF']
    rw [hEq]
    exact hE.integral_comp' (fun p=>G p*Q p)
  refine ⟨hEq.symm ▸ hQM.comp e.measurable,hP,?_,?_⟩
  · rw [hCross,hRead,H.2.2.2.2.1,H.2.2.2.1]
  · rw [hRead,hFRead,H.2.2.2.1]
    exact H.2.2.2.2.2.2

#print axioms actual_london_coordinate_ground_projection
end
end LondonLower
