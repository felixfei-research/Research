import ASEPActualPalmChainPrefixConsistency
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def actualPalmChainCylinderContent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s:Set ActualPalmChainPath):ℝ≥0∞:=
  if hs:ActualBoolCylinderSet s then
    let n:=(actualPalmChainTimeSupportExists s hs).choose
    actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n (actualPalmChainPathFill n ⁻¹' s)
  else ⊤

theorem actualPalmChainCylinderContentExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s) (n:ℕ) (hn:ActualPalmChainTimeSupport n s):
    actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt s=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n (actualPalmChainPathFill n ⁻¹' s):=by
  unfold actualPalmChainCylinderContent;rw [dif_pos hs]
  let m:=(actualPalmChainTimeSupportExists s hs).choose
  have hm:ActualPalmChainTimeSupport m s:=(actualPalmChainTimeSupportExists s hs).choose_spec
  exact (actualPalmChainFillSetConsistent ρ hρ hρ1 p hp dt hdt m (max m n) (le_max_left _ _) s (actualBoolCylinderSetMeasurable hs) hm).trans
    (actualPalmChainFillSetConsistent ρ hρ hρ1 p hp dt hdt n (max m n) (le_max_right _ _) s (actualBoolCylinderSetMeasurable hs) hn).symm

theorem actualPalmChainCylinderContentEmpty (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):
    actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt ∅=0:=by
  rw [actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt ∅ ⟨∅,fun _ _ _=>Iff.rfl⟩ 0 (fun _ _ _=>Iff.rfl)]
  simp

theorem actualPalmChainCylinderContentUniv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):
    actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt univ=1:=by
  rw [actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt univ ⟨∅,fun _ _ _=>Iff.rfl⟩ 0 (fun _ _ _=>Iff.rfl)]
  haveI:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt 0
  rw [Set.preimage_univ,measure_univ]

theorem actualPalmChainCylinderContentSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s t:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s):
    actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt (t∩s)+actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt (t\s)≤actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt t:=by
  by_cases ht:ActualBoolCylinderSet t
  · obtain ⟨n,hn⟩:=actualPalmChainTimeSupportExists s hs
    obtain ⟨m,hm⟩:=actualPalmChainTimeSupportExists t ht
    let N:=max n m
    have hN:=actualPalmChainTimeSupportMono n N (le_max_left _ _) s hn
    have hM:=actualPalmChainTimeSupportMono m N (le_max_right _ _) t hm
    have hi:ActualPalmChainTimeSupport N (t∩s):=by intro a b h;simp only [mem_inter_iff,hM a b h,hN a b h]
    have hd:ActualPalmChainTimeSupport N (t\s):=by intro a b h;simp only [mem_diff,hM a b h,hN a b h]
    rw [actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt _ (actualBoolCylinderSetInter ht hs) N hi,
      actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt (t\s) (actualBoolCylinderSetInter ht (actualBoolCylinderSetCompl hs)) N hd,
      actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt t ht N hM,Set.preimage_inter,Set.preimage_diff,
      measure_inter_add_diff _ ((actualBoolCylinderSetMeasurable hs).preimage (actualPalmChainPathFillMeasurable N))]
  · unfold actualPalmChainCylinderContent;rw [dif_neg ht];exact le_top

theorem actualPalmChainCylinderCover (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s)
    (t:ℕ→Set ActualPalmChainPath) (ht:∀i,ActualBoolCylinderSet (t i)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt s≤∑i∈I,actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt (t i):=by
  obtain ⟨n,hn⟩:=actualPalmChainTimeSupportExists s hs
  choose m hm using fun i=>actualPalmChainTimeSupportExists (t i) (ht i)
  let N:=max n (I.sup m)
  have hN:=actualPalmChainTimeSupportMono n N (le_max_left _ _) s hn
  have hM:∀i∈I,ActualPalmChainTimeSupport N (t i):=fun i hi=>actualPalmChainTimeSupportMono (m i) N ((Finset.le_sup hi).trans (le_max_right _ _)) (t i) (hm i)
  rw [actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt s hs N hN]
  let μ:=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt N
  let A:=actualPalmChainPathFill N ⁻¹' s
  let B:=fun i=>actualPalmChainPathFill N ⁻¹' t i
  calc
    μ A≤μ (⋃i∈I,B i):=measure_mono (by intro a ha;obtain ⟨i,hi,hh⟩:=mem_iUnion₂.mp (hcover ha);exact mem_iUnion₂.mpr ⟨i,hi,hh⟩)
    _≤∑i∈I,μ (B i):=measure_biUnion_finset_le I B
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt (t i) (ht i) N (hM i hi)).symm
#print axioms actualPalmChainCylinderContentExact
#print axioms actualPalmChainCylinderContentEmpty
#print axioms actualPalmChainCylinderContentUniv
#print axioms actualPalmChainCylinderContentSplit
#print axioms actualPalmChainCylinderCover
end
end ASEPTwoPin
