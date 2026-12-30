import ASEP1DLabFutureEvents
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labEventTest (x:LabTimedEvent):LabTimedTest:=(x.1,x.2.indicator (fun _=>1))
theorem labEventProduct_indicator (l:List LabTimedEvent):
    labProductTest (l.map labEventTest)=(labFutureEvent l).indicator (fun _=>1):=by
  funext a
  induction l with
  | nil=>simp [labProductTest,labFutureEvent]
  | cons x l ih=>
    change x.2.indicator (fun _=>(1:ℝ)) (a x.1)*labProductTest (l.map labEventTest) a=_
    rw [ih]
    have he:labFutureEvent (x::l)=(fun a:LabTrajectory=>a x.1) ⁻¹' x.2∩labFutureEvent l:=by ext a;simp [labFutureEvent]
    rw [he]
    by_cases h1:a x.1∈x.2<;>by_cases h2:a∈labFutureEvent l<;>simp [h1,h2]
theorem labMixtureBackward_futureEventDynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (A:Set LabTrajectory) (hA:A∈labFutureEvents t):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) F s-
      labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) F t=
    ∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) (labEnvGenerator S (reversedLineRate p) R L F) u.toNNReal :=by
  obtain ⟨l,hl,hm,rfl⟩:=hA
  let k:=l.map labEventTest
  let cmp:=fun x y:LabTimedTest=>decide (x.1≤y.1)
  let q:=k.mergeSort cmp
  have hperm:q.Perm k:=List.mergeSort_perm k cmp
  have hsort:q.Pairwise (fun x y=>x.1≤y.1):=by
    have H:=List.sorted_mergeSort (le:=cmp) (fun x y z hxy hyz=>by
      simpa only [cmp,decide_eq_true_eq] using (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz):x.1≤z.1))
      (fun x y=>by simp [cmp,le_total]) k
    simpa only [cmp,decide_eq_true_eq] using H
  have hq(x:LabTimedTest)(hx:x∈q):∃y∈l,labEventTest y=x:=List.mem_map.mp (hperm.mem_iff.mp hx)
  have hqm:∀x∈q,Measurable x.2:=by
    intro x hx;obtain ⟨y,hy,rfl⟩:=hq x hx
    exact measurable_const.indicator (hm y hy)
  have hqb:∀x∈q,∀η,|x.2 η|≤1:=by
    intro x hx η;obtain ⟨y,hy,rfl⟩:=hq x hx
    change |y.2.indicator (fun _=>(1:ℝ)) η|≤1
    by_cases h:η∈y.2<;>simp [h]
  have hqt:∀x∈q,t≤x.1:=by
    intro x hx;obtain ⟨y,hy,rfl⟩:=hq x hx
    exact hl y hy
  have H:=labMixtureBackward_futureProductDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst q hsort hqm hqb hqt
  have he:labProductTest q=labProductTest k:=by
    funext a
    exact (hperm.map (fun x=>x.2 (a x.1))).prod_eq
  rw [he,show k=l.map labEventTest by rfl,labEventProduct_indicator] at H
  exact H
#print axioms labEventProduct_indicator
#print axioms labMixtureBackward_futureEventDynkin
end
end ASEP1D
