import ASEPActualPalmMarkedRealTimeCylinderSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedRealTimeContent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (A:Set ActualPalmMarkedRealTimePath):ℝ≥0∞:=
  if hA:ActualBoolCylinderSet A then
    let s:=(actualPalmMarkedRealTimeSupportExists A hA).choose
    let hs:=(actualPalmMarkedRealTimeSupportExists A hA).choose_spec.1
    actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmMarkedRealTimeFill s hs ⁻¹' A)
  else ⊤

theorem actualPalmMarkedRealTimeContentExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (A:Set ActualPalmMarkedRealTimePath) (hA:ActualBoolCylinderSet A) (s:Finset NNReal) (hs:s.Nonempty)
    (hAs:ActualPalmMarkedRealTimeSupport s A):
    actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp A=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmMarkedRealTimeFill s hs ⁻¹' A):=by
  unfold actualPalmMarkedRealTimeContent;rw [dif_pos hA]
  let m:=(actualPalmMarkedRealTimeSupportExists A hA).choose
  have hm: m.Nonempty:=(actualPalmMarkedRealTimeSupportExists A hA).choose_spec.1
  have hAm:ActualPalmMarkedRealTimeSupport m A:=(actualPalmMarkedRealTimeSupportExists A hA).choose_spec.2
  let S:=m∪s
  have hS:S.Nonempty:=hm.mono Finset.subset_union_left
  exact (actualPalmMarkedRealTimeFillConsistent ρ hρ hρ1 p hp m S hm hS Finset.subset_union_left A (actualBoolCylinderSetMeasurable hA) hAm).trans
    (actualPalmMarkedRealTimeFillConsistent ρ hρ hρ1 p hp s S hs hS Finset.subset_union_right A (actualBoolCylinderSetMeasurable hA) hAs).symm

theorem actualPalmMarkedRealTimeContentEmpty (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp ∅=0:=by
  rw [actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp ∅ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  simp

theorem actualPalmMarkedRealTimeContentUniv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp univ=1:=by
  rw [actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  haveI:=actualPalmMarkedTimeSetLawProbability ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  rw [Set.preimage_univ,measure_univ]

theorem actualPalmMarkedRealTimeContentSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:Set ActualPalmMarkedRealTimePath) (hs:ActualBoolCylinderSet s):
    actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp (t∩s)+actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp (t\s)≤actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp t:=by
  by_cases ht:ActualBoolCylinderSet t
  · obtain ⟨n,hn,hsn⟩:=actualPalmMarkedRealTimeSupportExists s hs
    obtain ⟨m,hm,htm⟩:=actualPalmMarkedRealTimeSupportExists t ht
    let N:=n∪m
    have hN:N.Nonempty:=hn.mono Finset.subset_union_left
    have hsn' := actualPalmMarkedRealTimeSupportMono n N Finset.subset_union_left s hsn
    have htm' := actualPalmMarkedRealTimeSupportMono m N Finset.subset_union_right t htm
    have hi:ActualPalmMarkedRealTimeSupport N (t∩s):=by intro a b h;simp only [mem_inter_iff,htm' a b h,hsn' a b h]
    have hd:ActualPalmMarkedRealTimeSupport N (t\s):=by intro a b h;simp only [mem_diff,htm' a b h,hsn' a b h]
    rw [actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp _ (actualBoolCylinderSetInter ht hs) N hN hi,
      actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp (t\s) (actualBoolCylinderSetInter ht (actualBoolCylinderSetCompl hs)) N hN hd,
      actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp t ht N hN htm',Set.preimage_inter,Set.preimage_diff,
      measure_inter_add_diff _ ((actualBoolCylinderSetMeasurable hs).preimage (actualPalmMarkedRealTimeFillMeasurable N hN))]
  · unfold actualPalmMarkedRealTimeContent;rw [dif_neg ht];exact le_top

theorem actualPalmMarkedRealTimeContentCover (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmMarkedRealTimePath) (hs:ActualBoolCylinderSet s)
    (t:ℕ→Set ActualPalmMarkedRealTimePath) (ht:∀i,ActualBoolCylinderSet (t i)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp s≤∑i∈I,actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp (t i):=by
  obtain ⟨n,hn,hsn⟩:=actualPalmMarkedRealTimeSupportExists s hs
  choose m hm using fun i=>actualPalmMarkedRealTimeSupportExists (t i) (ht i)
  let N:=n∪I.biUnion m
  have hN:N.Nonempty:=hn.mono Finset.subset_union_left
  have hsn':=actualPalmMarkedRealTimeSupportMono n N Finset.subset_union_left s hsn
  have hM:∀i∈I,ActualPalmMarkedRealTimeSupport N (t i):=fun i hi=>actualPalmMarkedRealTimeSupportMono (m i) N
    (fun a ha=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩)) (t i) (hm i).2
  rw [actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp s hs N hN hsn']
  let μ:=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp N hN
  let A:=actualPalmMarkedRealTimeFill N hN ⁻¹' s
  let B:=fun i=>actualPalmMarkedRealTimeFill N hN ⁻¹' t i
  calc
    μ A≤μ (⋃i∈I,B i):=measure_mono (by intro a ha;obtain ⟨i,hi,hh⟩:=mem_iUnion₂.mp (hcover ha);exact mem_iUnion₂.mpr ⟨i,hi,hh⟩)
    _≤∑i∈I,μ (B i):=measure_biUnion_finset_le I B
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp (t i) (ht i) N hN (hM i hi)).symm

#print axioms actualPalmMarkedRealTimeContentExact
#print axioms actualPalmMarkedRealTimeContentEmpty
#print axioms actualPalmMarkedRealTimeContentUniv
#print axioms actualPalmMarkedRealTimeContentSplit
#print axioms actualPalmMarkedRealTimeContentCover
end
end ASEPTwoPin
