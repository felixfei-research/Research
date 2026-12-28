import ASEPActualPalmInfiniteSupSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSquareCutoffPositiveRate (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (n:ℕ):
    0<actualPalmFiniteArrowRate p (actualPalmArrowSquareCutoff n):=by
  refine hpos.trans_le ?_
  unfold actualPalmFiniteArrowRate
  apply Finset.sum_le_sum
  intro i _
  have hx:1≤((actualPalmArrowSquareCutoff n i).card:ℝ)+1:=by
    have h:0≤((actualPalmArrowSquareCutoff n i).card:ℝ):=by positivity
    linarith
  push_cast
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (hp i)

theorem actualPalmInfiniteSupFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hF:((F:ActualPalmBoundedObservable):ActualPalmObservable)=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let V2:=actualPalmCylinderSupport V1
    let g2:=actualPalmCylinderGenerator ρ p V1 g1
    ‖(actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-
      (t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η‖≤actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let U:Finset Site:=(Finset.univ:Finset (Fin 4)).biUnion fun i=>
    actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))∪
      actualPalmBulkAffectedSites (actualPalmCylinderSupport V) (actualPalmDirection (actualNearestTagKind i))
  have hlim:= (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F)
  have hlim':Tendsto (fun n:ℕ=>actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff n)
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η) atTop
      (𝓝 ((actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F:ActualPalmBoundedObservable) η)):=by
    apply hlim.congr'
    filter_upwards with n
    change actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t (F:ActualPalmBoundedObservable) η=_
    rw [actualPalmBoundedFiniteSemigroupApply,hF]
  apply le_of_tendsto (((hlim'.sub (tendsto_const_nhds (x:=(F:ActualPalmBoundedObservable) η))).sub
    (tendsto_const_nhds (x:=(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ (Real.sqrt (ρ*(1-ρ))) p V g η))).norm)
  filter_upwards [actualPalmArrowSquareExhausts U] with n hn
  have hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆actualPalmArrowSquareCutoff n i:=by
    intro i x hx
    exact hn i (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_left _ hx⟩)
  have hS2:∀i,actualPalmBulkAffectedSites (actualPalmCylinderSupport V) (actualPalmDirection (actualNearestTagKind i))⊆actualPalmArrowSquareCutoff n i:=by
    intro i x hx
    exact hn i (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_right _ hx⟩)
  rw [show (F:ActualPalmBoundedObservable) η=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η from congrFun hF η]
  exact actualPalmCutoffUniformFirstJump ρ hρ hρ1 p hp _ (actualPalmSquareCutoffPositiveRate p hp hpos n) V g hG hS hS2 t ht η

#print axioms actualPalmSquareCutoffPositiveRate
#print axioms actualPalmInfiniteSupFirstJump
end
end ASEPTwoPin
