import ASEPFiniteRangeCutoffUniformFirstJump
import ASEPActualPalmInfiniteSupFirstJump
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeSquareCutoffPositiveRate (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (n:ℕ):
    0<asepFiniteRangeFiniteArrowRate D p (asepFiniteRangeArrowSquareCutoff n):=by
  refine hpos.trans_le ?_
  unfold asepFiniteRangeFiniteArrowRate
  apply Finset.sum_le_sum
  intro i _
  have hx:1≤((asepFiniteRangeArrowSquareCutoff n i).card:ℝ)+1:=by
    have h:0≤((asepFiniteRangeArrowSquareCutoff n i).card:ℝ):=by positivity
    linarith
  push_cast
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (hp i)

theorem asepFiniteRangeInfiniteSupFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hF:((F:ActualPalmBoundedObservable):ActualPalmObservable)=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let V2:=asepFiniteRangeCylinderSupport D V1
    let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
    ‖(asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-
      (t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η‖≤actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let U:Finset Site:=D.biUnion fun i=>
    actualPalmBulkAffectedSites V i∪
      actualPalmBulkAffectedSites (asepFiniteRangeCylinderSupport D V) i
  have hlim:= (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F)
  have hlim':Tendsto (fun n:ℕ=>asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n)
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η) atTop
      (𝓝 ((asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η)):=by
    apply hlim.congr'
    filter_upwards with n
    change asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t (F:ActualPalmBoundedObservable) η=_
    rw [asepFiniteRangeBoundedFiniteSemigroupApply,hF]
  apply le_of_tendsto (((hlim'.sub (tendsto_const_nhds (x:=(F:ActualPalmBoundedObservable) η))).sub
    (tendsto_const_nhds (x:=(t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ (Real.sqrt (ρ*(1-ρ))) D p V g η))).norm)
  filter_upwards [asepFiniteRangeArrowSquareExhausts U] with n hn
  have hS:∀i∈D,actualPalmBulkAffectedSites V i⊆asepFiniteRangeArrowSquareCutoff n i:=by
    intro i hi x hx
    exact hn i (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _ hx⟩)
  have hS2:∀i∈D,actualPalmBulkAffectedSites (asepFiniteRangeCylinderSupport D V) i⊆asepFiniteRangeArrowSquareCutoff n i:=by
    intro i hi x hx
    exact hn i (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_right _ hx⟩)
  rw [show (F:ActualPalmBoundedObservable) η=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η from congrFun hF η]
  exact asepFiniteRangeCutoffUniformFirstJump ρ hρ hρ1 D p hp _ (asepFiniteRangeSquareCutoffPositiveRate D p hp hpos n) V g hG hS hS2 t ht η

#print axioms asepFiniteRangeSquareCutoffPositiveRate
#print axioms asepFiniteRangeInfiniteSupFirstJump
end
end ASEPTwoPin
