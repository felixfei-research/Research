import LondonActualCoordinateGroundProjection
import LondonActualPairGroundProjection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

/-- Actual same-spin coordinate projections are orthogonal on an
antisymmetric physical wave: split two coordinates together, hold
all other electrons fixed, apply exact pair antisymmetry, integrate
over all spectators. -/
theorem actual_london_coordinate_ground_antisym_orthogonal (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:(S→X)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))
    (i j:S)(hij:i≠j)(hAnti:∀x:S→X,F (fun k:S=>x (Equiv.swap i j k))= -F x):
    (∫x:S→X,londonCoordinateGroundProj μ g F i x*londonCoordinateGroundProj μ g F j x ∂Measure.pi (fun _:S=>μ))=0:=by
  let Pi:=londonCoordinateGroundProj μ g F i
  let Pj:=londonCoordinateGroundProj μ g F j
  let e:=londonPairCoordinateSplit (X:=X) i j hij
  let ν:=Measure.pi (fun _:LondonExceptPair i j=>μ)
  let mPi:=Measure.pi (fun _:S=>μ)
  have hE:MeasurePreserving e mPi ((μ.prod μ).prod ν):=london_pair_coordinate_split_preserving μ i j hij
  let G:=F ∘ e.symm
  have hGM:Measurable G:=hFM.comp e.symm.measurable
  have hG:MemLp G 2 ((μ.prod μ).prod ν):=hF.comp_measurePreserving (MeasurePreserving.symm e hE)
  have hGA:∀x z:X,∀w:LondonExceptPair i j→X,G ((z,x),w)= -G ((x,z),w):=by
    intro x z w
    let p:=((x,z),w)
    let y:=e.symm p
    have hy:e y=p:=e.apply_symm_apply p
    have H:=london_pair_coordinate_split_swap (X:=X) i j hij y
    change e (fun k:S=>y (Equiv.swap i j k))=((y j,y i),(e y).2) at H
    have hi:y i=x:=by
      have Hh:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.1) hy
      exact Hh
    have hj:y j=z:=by
      have Hh:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.2) hy
      exact Hh
    rw [hy,hi,hj] at H
    have h2:e.symm ((z,x),w)=fun k:S=>y (Equiv.swap i j k):=by
      apply e.injective
      rw [e.apply_symm_apply,H]
    change F (e.symm ((z,x),w))= -F y
    rw [h2,hAnti y]
  have hPi:=actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF i
  have hPj:=actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF j
  have hBoth:Integrable (fun x:S→X=>Pi x*Pj x) mPi:=hPi.2.1.integrable_mul hPj.2.1
  let T:=fun p:(X×X)×(LondonExceptPair i j→X)=>Pi (e.symm p)*Pj (e.symm p)
  have hT:Integrable T ((μ.prod μ).prod ν):= (MeasurePreserving.symm e hE).integrable_comp_of_integrable hBoth
  have hPiRead(p:(X×X)×(LondonExceptPair i j→X)):
      Pi (e.symm p)=londonFiberGroundProj μ g (fun q:X×X=>G (q,p.2)) p.1:=by
    let y:=e.symm p
    have hy:e y=p:=e.apply_symm_apply p
    have hi:y i=p.1.1:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.1) hy
    have hj:y j=p.1.2:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.2) hy
    unfold Pi londonCoordinateGroundProj londonFiberGroundProj londonFiberGroundCoeff
    change g (y i)*(∫t:X,g t*F (Function.update y i t) ∂μ)=_
    rw [hi]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    have H:=london_pair_coordinate_split_update_left (X:=X) i j hij y t
    change e (Function.update y i t)=((t,y j),(e y).2) at H
    rw [hy,hj] at H
    have h2:e.symm ((t,p.1.2),p.2)=Function.update y i t:=by apply e.injective;rw [e.apply_symm_apply,H]
    unfold G
    rw [Function.comp_apply,h2]
  have hPjRead(p:(X×X)×(LondonExceptPair i j→X)):
      Pj (e.symm p)=g p.1.2*londonPairGroundRightCoeff μ g (fun q:X×X=>G (q,p.2)) p.1.1:=by
    let y:=e.symm p
    have hy:e y=p:=e.apply_symm_apply p
    have hi:y i=p.1.1:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.1) hy
    have hj:y j=p.1.2:=congrArg (fun z:(X×X)×(LondonExceptPair i j→X)=>z.1.2) hy
    unfold Pj londonCoordinateGroundProj londonPairGroundRightCoeff
    change g (y j)*(∫t:X,g t*F (Function.update y j t) ∂μ)=_
    rw [hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    have H:=london_pair_coordinate_split_update_right (X:=X) i j hij y t
    change e (Function.update y j t)=((y i,t),(e y).2) at H
    rw [hy,hi] at H
    have h2:e.symm ((p.1.1,t),p.2)=Function.update y j t:=by apply e.injective;rw [e.apply_symm_apply,H]
    unfold G
    rw [Function.comp_apply,h2]
  change (∫x:S→X,Pi x*Pj x ∂mPi)=0
  rw [←(MeasurePreserving.symm e hE).integral_comp' (fun x:S→X=>Pi x*Pj x)]
  change (∫p:(X×X)×(LondonExceptPair i j→X),T p ∂(μ.prod μ).prod ν)=0
  rw [integral_prod_symm _ hT]
  change (∫w:LondonExceptPair i j→X,∫q:X×X,T (q,w) ∂μ.prod μ ∂ν)=0
  rw [←integral_zero (α:=LondonExceptPair i j→X) (μ:=ν) (G:=ℝ)]
  apply integral_congr_ae
  filter_upwards [hG.integrable_sq.prod_left_ae] with w hw
  let A:=fun q:X×X=>G (q,w)
  have hAM:Measurable A:=hGM.comp (measurable_id.prodMk measurable_const)
  have hA:MemLp A 2 (μ.prod μ):=(memLp_two_iff_integrable_sq hAM.aestronglyMeasurable).2 hw
  have H:=actual_london_pair_ground_antisym_orthogonal μ g hgM hg hNorm A hAM hA (fun x z=>hGA x z w)
  convert H using 1
  apply integral_congr_ae
  filter_upwards [] with q
  unfold T A
  rw [hPiRead (q,w),hPjRead (q,w)]

#print axioms actual_london_coordinate_ground_antisym_orthogonal
end
end LondonLower
