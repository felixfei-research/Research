import CHKPlanarIncidence
import CHKCapacityRestriction
namespace CHKClock
def pairAsNode (v : WedgeVertex) : ConeNode 2 := pairNode v.1 v.2

def lexIncreasing (u v : WedgeVertex) : Prop :=
  u.1<v.1 ∨ (u.1=v.1 ∧ u.2<v.2)

theorem lexTrichotomy (v w : WedgeVertex) :
    lexIncreasing v w ∨ v=w ∨ lexIncreasing w v := by
  rcases lt_trichotomy v.1 w.1 with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy v.2 w.2 with h2|h2|h2
    · exact Or.inl (Or.inr ⟨h,h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm,h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

def EdgeForward (vw : WedgeVertex×WedgeVertex) : Prop :=
  displacementSq (pairAsNode vw.1) (pairAsNode vw.2)=1 ∧ lexIncreasing vw.1 vw.2

def edgeVertices (i : Fin 3 × WedgeVertex) : WedgeVertex × WedgeVertex :=
  let (x,y) := i.2
  if i.1=0 then ((x,y),(x+1,y))
  else if i.1=1 then ((x,y),(x,y+1))
  else ((x,y+1),(x+1,y))

theorem edgeVertices_forward (i : Fin 3×WedgeVertex) : EdgeForward (edgeVertices i) := by
  rcases i with ⟨i,⟨x,y⟩⟩
  fin_cases i <;> simp [edgeVertices,EdgeForward,pairAsNode,pairNode_unit_iff,wedgeSteps,lexIncreasing] 

theorem forward_edge_enum (v : WedgeVertex×WedgeVertex) (hv : EdgeForward v) :
    ∃ i : Fin 3×WedgeVertex, edgeVertices i=v := by
  obtain ⟨⟨n,m⟩,⟨p,q⟩⟩ := v
  rcases hv with ⟨he,ho⟩
  simp only [pairAsNode,pairNode_unit_iff,wedgeSteps] at he
  change n<p ∨ (n=p ∧ m<q) at ho
  rcases he with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · have hn : p=n+1 := by omega
    have hm : q=m := by omega
    exact ⟨⟨0,(n,m)⟩,by simp [edgeVertices,hn,hm]⟩
  · have hn : p=n := by omega
    have hm : q=m+1 := by omega
    exact ⟨⟨1,(n,m)⟩,by simp [edgeVertices,hn,hm]⟩
  · have hn : p=n+1 := by omega
    have hm : m=q+1 := by omega
    exact ⟨⟨2,(n,q)⟩,by simp [edgeVertices,hn,hm]⟩

theorem edgeVertices_injective : Function.Injective edgeVertices := by
  rintro ⟨i,⟨x,y⟩⟩ ⟨j,⟨p,q⟩⟩ h
  fin_cases i <;> fin_cases j <;> simp [edgeVertices,Prod.mk.injEq] at * <;> omega

noncomputable def forwardEdgeEquiv : (Fin 3×WedgeVertex) ≃ {v // EdgeForward v} :=
  Equiv.ofBijective (fun i => ⟨edgeVertices i,edgeVertices_forward i⟩)
    ⟨fun _ _ h => edgeVertices_injective (congrArg Subtype.val h),
      fun v => ⟨(forward_edge_enum v.val v.property).choose,Subtype.ext
        (forward_edge_enum v.val v.property).choose_spec⟩⟩

def wedgeNodeEquiv : WedgeVertex ≃ ConeNode 2 where
  toFun := pairAsNode
  invFun u := (u 0,u 1)
  left_inv := by rintro ⟨x,y⟩; simp [pairAsNode,pairNode]
  right_inv := by intro u; ext i; fin_cases i <;> simp [pairAsNode,pairNode]
end CHKClock
