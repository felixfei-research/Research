import ASEPFiniteRangeMarkedRealTimeCylinderSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedRealTimeContent (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (A:Set (ASEPFiniteRangeMarkedRealTimePath D)):ℝ≥0∞:=
  if hA:ActualBoolCylinderSet A then
    let s:=(asepFiniteRangeMarkedRealTimeSupportExists D A hA).choose
    let hs:=(asepFiniteRangeMarkedRealTimeSupportExists D A hA).choose_spec.1
    asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp s hs (asepFiniteRangeMarkedRealTimeFill D s hs ⁻¹' A)
  else ⊤

theorem asepFiniteRangeMarkedRealTimeContentExact (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:ActualBoolCylinderSet A) (s:Finset NNReal) (hs:s.Nonempty)
    (hAs:ASEPFiniteRangeMarkedRealTimeSupport D s A):
    asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp A=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp s hs (asepFiniteRangeMarkedRealTimeFill D s hs ⁻¹' A):=by
  unfold asepFiniteRangeMarkedRealTimeContent;rw [dif_pos hA]
  let m:=(asepFiniteRangeMarkedRealTimeSupportExists D A hA).choose
  have hm: m.Nonempty:=(asepFiniteRangeMarkedRealTimeSupportExists D A hA).choose_spec.1
  have hAm:ASEPFiniteRangeMarkedRealTimeSupport D m A:=(asepFiniteRangeMarkedRealTimeSupportExists D A hA).choose_spec.2
  let S:=m∪s
  have hS:S.Nonempty:=hm.mono Finset.subset_union_left
  exact (asepFiniteRangeMarkedRealTimeFillConsistent D ρ hρ hρ1 p hp m S hm hS Finset.subset_union_left A (actualBoolCylinderSetMeasurable hA) hAm).trans
    (asepFiniteRangeMarkedRealTimeFillConsistent D ρ hρ hρ1 p hp s S hs hS Finset.subset_union_right A (actualBoolCylinderSetMeasurable hA) hAs).symm

theorem asepFiniteRangeMarkedRealTimeContentEmpty (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp ∅=0:=by
  rw [asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp ∅ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  simp

theorem asepFiniteRangeMarkedRealTimeContentUniv (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp univ=1:=by
  rw [asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  haveI:=asepFiniteRangeMarkedTimeSetLawProbability D ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  rw [Set.preimage_univ,measure_univ]

theorem asepFiniteRangeMarkedRealTimeContentSplit (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s t:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hs:ActualBoolCylinderSet s):
    asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp (t∩s)+asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp (t\s)≤asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp t:=by
  by_cases ht:ActualBoolCylinderSet t
  · obtain ⟨n,hn,hsn⟩:=asepFiniteRangeMarkedRealTimeSupportExists D s hs
    obtain ⟨m,hm,htm⟩:=asepFiniteRangeMarkedRealTimeSupportExists D t ht
    let N:=n∪m
    have hN:N.Nonempty:=hn.mono Finset.subset_union_left
    have hsn' := asepFiniteRangeMarkedRealTimeSupportMono D n N Finset.subset_union_left s hsn
    have htm' := asepFiniteRangeMarkedRealTimeSupportMono D m N Finset.subset_union_right t htm
    have hi:ASEPFiniteRangeMarkedRealTimeSupport D N (t∩s):=by intro a b h;simp only [mem_inter_iff,htm' a b h,hsn' a b h]
    have hd:ASEPFiniteRangeMarkedRealTimeSupport D N (t\s):=by intro a b h;simp only [mem_diff,htm' a b h,hsn' a b h]
    rw [asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp _ (actualBoolCylinderSetInter ht hs) N hN hi,
      asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp (t\s) (actualBoolCylinderSetInter ht (actualBoolCylinderSetCompl hs)) N hN hd,
      asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp t ht N hN htm',Set.preimage_inter,Set.preimage_diff,
      measure_inter_add_diff _ ((actualBoolCylinderSetMeasurable hs).preimage (asepFiniteRangeMarkedRealTimeFillMeasurable D N hN))]
  · unfold asepFiniteRangeMarkedRealTimeContent;rw [dif_neg ht];exact le_top

theorem asepFiniteRangeMarkedRealTimeContentCover (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hs:ActualBoolCylinderSet s)
    (t:ℕ→Set (ASEPFiniteRangeMarkedRealTimePath D)) (ht:∀i,ActualBoolCylinderSet (t i)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp s≤∑i∈I,asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp (t i):=by
  obtain ⟨n,hn,hsn⟩:=asepFiniteRangeMarkedRealTimeSupportExists D s hs
  choose m hm using fun i=>asepFiniteRangeMarkedRealTimeSupportExists D (t i) (ht i)
  let N:=n∪I.biUnion m
  have hN:N.Nonempty:=hn.mono Finset.subset_union_left
  have hsn':=asepFiniteRangeMarkedRealTimeSupportMono D n N Finset.subset_union_left s hsn
  have hM:∀i∈I,ASEPFiniteRangeMarkedRealTimeSupport D N (t i):=fun i hi=>asepFiniteRangeMarkedRealTimeSupportMono D (m i) N
    (fun a ha=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩)) (t i) (hm i).2
  rw [asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp s hs N hN hsn']
  let μ:=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp N hN
  let A:=asepFiniteRangeMarkedRealTimeFill D N hN ⁻¹' s
  let B:=fun i=>asepFiniteRangeMarkedRealTimeFill D N hN ⁻¹' t i
  calc
    μ A≤μ (⋃i∈I,B i):=measure_mono (by intro a ha;obtain ⟨i,hi,hh⟩:=mem_iUnion₂.mp (hcover ha);exact mem_iUnion₂.mpr ⟨i,hi,hh⟩)
    _≤∑i∈I,μ (B i):=measure_biUnion_finset_le I B
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact (asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp (t i) (ht i) N hN (hM i hi)).symm

#print axioms asepFiniteRangeMarkedRealTimeContentExact
#print axioms asepFiniteRangeMarkedRealTimeContentEmpty
#print axioms asepFiniteRangeMarkedRealTimeContentUniv
#print axioms asepFiniteRangeMarkedRealTimeContentSplit
#print axioms asepFiniteRangeMarkedRealTimeContentCover
end
end ASEPTwoPin
