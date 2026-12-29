import ASEPActualPalmFiniteTimeChain
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
variable {ι:Type*}
def actualBoolCylinderMaskExtend (V:Finset ι) (m:({x:ι//x∈V})→Bool) (x:ι):Bool:=if h:x∈V then m ⟨x,h⟩ else false
def ActualBoolCylinderSet (s:Set (ι→Bool)):Prop:=
    ∃V:Finset ι,∀η ξ:ι→Bool,(∀x∈V,η x=ξ x)→(η∈s↔ξ∈s)

theorem actualBoolCylinderSetInter {s t:Set (ι→Bool)} (hs:ActualBoolCylinderSet s) (ht:ActualBoolCylinderSet t):
    ActualBoolCylinderSet (s∩t):=by
  obtain ⟨V,hV⟩:=hs;obtain ⟨W,hW⟩:=ht
  refine ⟨V∪W,fun η ξ h=>?_⟩
  simp only [Set.mem_inter_iff]
  rw [hV η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),hW η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))]

theorem actualBoolCylinderSetCompl {s:Set (ι→Bool)} (hs:ActualBoolCylinderSet s):
    ActualBoolCylinderSet sᶜ:=by
  obtain ⟨V,hV⟩:=hs
  refine ⟨V,fun η ξ h=>?_⟩
  simp only [Set.mem_compl_iff,hV η ξ h]

theorem actualBoolCylinderSetOpen {s:Set (ι→Bool)} (hs:ActualBoolCylinderSet s):IsOpen s:=by
  obtain ⟨V,hV⟩:=hs
  let U:=fun η:s=>{ξ:ι→Bool|∀x∈V,ξ x=η.1 x}
  have hU:∀η:s,IsOpen (U η):=by
    intro η
    change IsOpen ((V:Set ι).pi (fun x=>({η.1 x}:Set Bool)))
    exact isOpen_set_pi V.finite_toSet (fun x hx=>isOpen_discrete _)
  have he:s=⋃η:s,U η:=by
    ext ξ;constructor
    · intro hξ;exact mem_iUnion.mpr ⟨⟨ξ,hξ⟩,fun _ _=>rfl⟩
    · intro hξ
      obtain ⟨η,hη⟩:=mem_iUnion.mp hξ
      exact (hV ξ η.1 hη).mpr η.2
  rw [he];exact isOpen_iUnion hU

theorem actualBoolCylinderSetCompact {s:Set (ι→Bool)} (hs:ActualBoolCylinderSet s):IsCompact s:=by
  have hC:IsClosed s:=isOpen_compl_iff.mp (actualBoolCylinderSetOpen (actualBoolCylinderSetCompl hs))
  exact hC.isCompact

theorem actualBoolCylinderSetMeasurable {s:Set (ι→Bool)} (hs:ActualBoolCylinderSet s):MeasurableSet s:=by
  obtain ⟨V,hV⟩:=hs
  let U:=fun a:({x:ι//x∈V}→Bool)=>{η:ι→Bool|∀x: {x:ι//x∈V},η x=a x}
  have hU:∀a,MeasurableSet (U a):=by
    intro a
    have H:U a=⋂x:{x:ι//x∈V},(fun η:ι→Bool=>η x) ⁻¹' {a x}:=by ext η;simp [U]
    rw [H]
    exact MeasurableSet.iInter (fun x=>(measurable_pi_apply x.1) (measurableSet_singleton _))
  have he:s=⋃a:{a:({x:ι//x∈V}→Bool)//actualBoolCylinderMaskExtend V a∈s},U a:=by
    ext η;constructor
    · intro hη
      let a:({x:ι//x∈V}→Bool):=fun x=>η x
      have H:actualBoolCylinderMaskExtend V a∈s:=(hV η _ (fun x hx=>by simp [actualBoolCylinderMaskExtend,hx,a])).mp hη
      exact mem_iUnion.mpr ⟨⟨a,H⟩,fun _=>rfl⟩
    · intro hη;obtain ⟨a,ha⟩:=mem_iUnion.mp hη
      exact (hV η _ (fun x hx=>by simpa [actualBoolCylinderMaskExtend,hx] using ha ⟨x,hx⟩)).mpr a.2
  rw [he]
  exact MeasurableSet.iUnion (fun a=>hU a)

#print axioms actualBoolCylinderSetInter
#print axioms actualBoolCylinderSetCompl
#print axioms actualBoolCylinderSetOpen
#print axioms actualBoolCylinderSetCompact
#print axioms actualBoolCylinderSetMeasurable
end
end ASEPTwoPin
