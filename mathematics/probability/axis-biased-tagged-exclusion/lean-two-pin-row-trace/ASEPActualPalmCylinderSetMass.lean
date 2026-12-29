import ASEPActualPalmRawFullDriftCovariance
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def ActualPalmCylinderSet (s:Set (Site→Bool)):Prop:=
    ∃V:Finset Site,∀η ξ:Site→Bool,(∀x∈V,η x=ξ x)→(η∈s↔ξ∈s)

theorem actualPalmCylinderSetInter {s t:Set (Site→Bool)} (hs:ActualPalmCylinderSet s) (ht:ActualPalmCylinderSet t):
    ActualPalmCylinderSet (s∩t):=by
  obtain ⟨V,hV⟩:=hs;obtain ⟨W,hW⟩:=ht
  refine ⟨V∪W,fun η ξ h=>?_⟩
  simp only [Set.mem_inter_iff]
  rw [hV η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),hW η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))]

theorem actualPalmCylinderSetCompl {s:Set (Site→Bool)} (hs:ActualPalmCylinderSet s):
    ActualPalmCylinderSet sᶜ:=by
  obtain ⟨V,hV⟩:=hs
  refine ⟨V,fun η ξ h=>?_⟩
  simp only [Set.mem_compl_iff,hV η ξ h]

theorem actualPalmCylinderSetOpen {s:Set (Site→Bool)} (hs:ActualPalmCylinderSet s):IsOpen s:=by
  obtain ⟨V,hV⟩:=hs
  let U:=fun η:s=>{ξ:Site→Bool|∀x∈V,ξ x=η.1 x}
  have hU:∀η:s,IsOpen (U η):=by
    intro η
    change IsOpen ((V:Set Site).pi (fun x=>({η.1 x}:Set Bool)))
    exact isOpen_set_pi V.finite_toSet (fun x hx=>isOpen_discrete _)
  have he:s=⋃η:s,U η:=by
    ext ξ;constructor
    · intro hξ;exact mem_iUnion.mpr ⟨⟨ξ,hξ⟩,fun _ _=>rfl⟩
    · intro hξ
      obtain ⟨η,hη⟩:=mem_iUnion.mp hξ
      exact (hV ξ η.1 hη).mpr η.2
  rw [he];exact isOpen_iUnion hU

theorem actualPalmCylinderSetCompact {s:Set (Site→Bool)} (hs:ActualPalmCylinderSet s):IsCompact s:=by
  have hC:IsClosed s:=isOpen_compl_iff.mp (actualPalmCylinderSetOpen (actualPalmCylinderSetCompl hs))
  exact hC.isCompact

def actualPalmCylinderIndicator (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):actualPalmCylinderSupClosure:=
  ⟨actualPalmBoundedOf (fun η=>if η∈s then 1 else 0) 1 (fun η=>by change ‖(if η∈s then (1:ℂ) else 0)‖≤1;split_ifs <;> simp),
    actualPalmCylinderSubmodule.le_topologicalClosure (by
      obtain ⟨V,hV⟩:=hs
      refine ⟨V,fun η ξ h=>?_⟩
      change (if η∈s then (1:ℂ) else 0)=(if ξ∈s then 1 else 0)
      rw [hV η ξ h])⟩

theorem actualPalmCylinderIndicatorApply (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s) (η:Site→Bool):
    (actualPalmCylinderIndicator s hs:ActualPalmBoundedObservable) η=if η∈s then 1 else 0:=rfl

def actualPalmCylinderSetMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)):ℝ≥0∞:=
  if hs:ActualPalmCylinderSet s then ENNReal.ofReal (actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderIndicator s hs)).re else ⊤

theorem actualPalmCylinderSetMassNonnegMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    0≤(actualPalmSupMean ρ hρ hρ1 (actualPalmCylinderIndicator s hs)).re:=by
  apply actualPalmSupMeanPositive
  intro η
  rw [actualPalmCylinderIndicatorApply];split_ifs <;> simp

theorem actualPalmCylinderSetMassFinite (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmCylinderSetMass ρ hρ hρ1 s≠⊤:=by unfold actualPalmCylinderSetMass;rw [dif_pos hs];exact ENNReal.ofReal_ne_top

theorem actualPalmCylinderSetMassEmpty (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):actualPalmCylinderSetMass ρ hρ hρ1 ∅=0:=by
  have hs:ActualPalmCylinderSet (∅:Set (Site→Bool)):=⟨∅,fun _ _ _=>Iff.rfl⟩
  unfold actualPalmCylinderSetMass;rw [dif_pos hs]
  have he:actualPalmCylinderIndicator ∅ hs=0:=by apply Subtype.ext;apply lp.ext;funext η;rw [actualPalmCylinderIndicatorApply];simp
  rw [he,map_zero];simp

theorem actualPalmCylinderSetMassSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s t:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmCylinderSetMass ρ hρ hρ1 (t∩s)+actualPalmCylinderSetMass ρ hρ hρ1 (t\s)≤actualPalmCylinderSetMass ρ hρ hρ1 t:=by
  by_cases ht:ActualPalmCylinderSet t
  · have h1:=actualPalmCylinderSetInter ht hs
    have h2:ActualPalmCylinderSet (t\s):=actualPalmCylinderSetInter ht (actualPalmCylinderSetCompl hs)
    unfold actualPalmCylinderSetMass;rw [dif_pos h1,dif_pos h2,dif_pos ht,←ENNReal.ofReal_add (actualPalmCylinderSetMassNonnegMean ρ hρ hρ1 _ h1) (actualPalmCylinderSetMassNonnegMean ρ hρ hρ1 _ h2)]
    apply ENNReal.ofReal_le_ofReal
    rw [←Complex.add_re,←map_add]
    have he:actualPalmCylinderIndicator (t∩s) h1+actualPalmCylinderIndicator (t\s) h2=actualPalmCylinderIndicator t ht:=by
      apply Subtype.ext;apply lp.ext;funext η
      rw [Submodule.coe_add,lp.coeFn_add,Pi.add_apply,actualPalmCylinderIndicatorApply,actualPalmCylinderIndicatorApply,actualPalmCylinderIndicatorApply]
      simp only [Set.mem_inter_iff,Set.mem_diff]
      by_cases h:η∈s <;> by_cases h':η∈t <;> simp [h,h']
    rw [he]
  · unfold actualPalmCylinderSetMass;rw [dif_neg ht];exact le_top

#print axioms actualPalmCylinderSetInter
#print axioms actualPalmCylinderSetCompl
#print axioms actualPalmCylinderSetOpen
#print axioms actualPalmCylinderSetCompact
#print axioms actualPalmCylinderSetMassEmpty
#print axioms actualPalmCylinderSetMassSplit
end
end ASEPTwoPin
