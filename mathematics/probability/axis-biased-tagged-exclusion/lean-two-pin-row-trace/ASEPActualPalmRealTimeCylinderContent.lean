import ASEPActualPalmRealTimeCylinderSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmRealTimeContent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (A:Set ActualPalmRealTimePath):ℝ≥0∞:=
  if hA:ActualBoolCylinderSet A then
    let s:=(actualPalmRealTimeSupportExists A hA).choose
    let hs:=(actualPalmRealTimeSupportExists A hA).choose_spec.1
    actualPalmTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmRealTimeFill s hs ⁻¹' A)
  else ⊤

theorem actualPalmRealTimeContentExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (A:Set ActualPalmRealTimePath) (hA:ActualBoolCylinderSet A) (s:Finset ℝ) (hs:s.Nonempty)
    (hAs:ActualPalmRealTimeSupport s A):
    actualPalmRealTimeContent ρ hρ hρ1 p hp A=actualPalmTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmRealTimeFill s hs ⁻¹' A):=by
  unfold actualPalmRealTimeContent;rw [dif_pos hA]
  let m:=(actualPalmRealTimeSupportExists A hA).choose
  have hm: m.Nonempty:=(actualPalmRealTimeSupportExists A hA).choose_spec.1
  have hAm:ActualPalmRealTimeSupport m A:=(actualPalmRealTimeSupportExists A hA).choose_spec.2
  let S:=m∪s
  have hS:S.Nonempty:=hm.mono Finset.subset_union_left
  exact (actualPalmRealTimeFillConsistent ρ hρ hρ1 p hp m S hm hS Finset.subset_union_left A (actualBoolCylinderSetMeasurable hA) hAm).trans
    (actualPalmRealTimeFillConsistent ρ hρ hρ1 p hp s S hs hS Finset.subset_union_right A (actualBoolCylinderSetMeasurable hA) hAs).symm

theorem actualPalmRealTimeContentEmpty (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmRealTimeContent ρ hρ hρ1 p hp ∅=0:=by
  rw [actualPalmRealTimeContentExact ρ hρ hρ1 p hp ∅ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  simp

theorem actualPalmRealTimeContentUniv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmRealTimeContent ρ hρ hρ1 p hp univ=1:=by
  rw [actualPalmRealTimeContentExact ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl)]
  haveI:=actualPalmTimeSetLawProbability ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  rw [Set.preimage_univ,measure_univ]

theorem actualPalmRealTimeContentSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:Set ActualPalmRealTimePath) (hs:ActualBoolCylinderSet s):
    actualPalmRealTimeContent ρ hρ hρ1 p hp (t∩s)+actualPalmRealTimeContent ρ hρ hρ1 p hp (t\s)≤actualPalmRealTimeContent ρ hρ hρ1 p hp t:=by
  by_cases ht:ActualBoolCylinderSet t
  · obtain ⟨n,hn,hsn⟩:=actualPalmRealTimeSupportExists s hs
    obtain ⟨m,hm,htm⟩:=actualPalmRealTimeSupportExists t ht
    let N:=n∪m
    have hN:N.Nonempty:=hn.mono Finset.subset_union_left
    have hsn' := actualPalmRealTimeSupportMono n N Finset.subset_union_left s hsn
    have htm' := actualPalmRealTimeSupportMono m N Finset.subset_union_right t htm
    have hi:ActualPalmRealTimeSupport N (t∩s):=by intro a b h;simp only [mem_inter_iff,htm' a b h,hsn' a b h]
    have hd:ActualPalmRealTimeSupport N (t\s):=by intro a b h;simp only [mem_diff,htm' a b h,hsn' a b h]
    rw [actualPalmRealTimeContentExact ρ hρ hρ1 p hp _ (actualBoolCylinderSetInter ht hs) N hN hi,
      actualPalmRealTimeContentExact ρ hρ hρ1 p hp (t\s) (actualBoolCylinderSetInter ht (actualBoolCylinderSetCompl hs)) N hN hd,
      actualPalmRealTimeContentExact ρ hρ hρ1 p hp t ht N hN htm',Set.preimage_inter,Set.preimage_diff,
      measure_inter_add_diff _ ((actualBoolCylinderSetMeasurable hs).preimage (actualPalmRealTimeFillMeasurable N hN))]
  · unfold actualPalmRealTimeContent;rw [dif_neg ht];exact le_top

theorem actualPalmRealTimeContentCover (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmRealTimePath) (hs:ActualBoolCylinderSet s)
    (t:ℕ→Set ActualPalmRealTimePath) (ht:∀i,ActualBoolCylinderSet (t i)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    actualPalmRealTimeContent ρ hρ hρ1 p hp s≤∑i∈I,actualPalmRealTimeContent ρ hρ hρ1 p hp (t i):=by
  obtain ⟨n,hn,hsn⟩:=actualPalmRealTimeSupportExists s hs
  choose m hm using fun i=>actualPalmRealTimeSupportExists (t i) (ht i)
  let N:=n∪I.biUnion m
  have hN:N.Nonempty:=hn.mono Finset.subset_union_left
  have hsn':=actualPalmRealTimeSupportMono n N Finset.subset_union_left s hsn
  have hM:∀i∈I,ActualPalmRealTimeSupport N (t i):=fun i hi=>actualPalmRealTimeSupportMono (m i) N
    (fun a ha=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩)) (t i) (hm i).2
  rw [actualPalmRealTimeContentExact ρ hρ hρ1 p hp s hs N hN hsn']
  let μ:=actualPalmTimeSetLaw ρ hρ hρ1 p hp N hN
  let A:=actualPalmRealTimeFill N hN ⁻¹' s
  let B:=fun i=>actualPalmRealTimeFill N hN ⁻¹' t i
  calc
    μ A≤μ (⋃i∈I,B i):=measure_mono (by intro a ha;obtain ⟨i,hi,hh⟩:=mem_iUnion₂.mp (hcover ha);exact mem_iUnion₂.mpr ⟨i,hi,hh⟩)
    _≤∑i∈I,μ (B i):=measure_biUnion_finset_le I B
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualPalmRealTimeContentExact ρ hρ hρ1 p hp (t i) (ht i) N hN (hM i hi)).symm

#print axioms actualPalmRealTimeContentExact
#print axioms actualPalmRealTimeContentEmpty
#print axioms actualPalmRealTimeContentUniv
#print axioms actualPalmRealTimeContentSplit
#print axioms actualPalmRealTimeContentCover
end
end ASEPTwoPin
