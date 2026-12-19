import AABPoissonCompletionRace
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1300000

def CrossEdge (G : SimpleGraph (Fin n)) := {e : CompleteEdge n // ¬G.Reachable e.val.1 e.val.2}

instance (G : SimpleGraph (Fin n)) : Fintype (CrossEdge G) :=
  show Fintype {e : CompleteEdge n // ¬G.Reachable e.val.1 e.val.2} from Fintype.ofFinite _

def CrossOrdered (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // ¬G.Reachable p.1 p.2}

instance (G : SimpleGraph (Fin n)) : Fintype (CrossOrdered G) :=
  show Fintype {p : Fin n × Fin n // ¬G.Reachable p.1 p.2} from Fintype.ofFinite _

def crossOrderedEquiv (G : SimpleGraph (Fin n)) :
    CrossOrdered G ≃ CrossEdge G × Bool where
  toFun p :=
    if h : p.val.1 < p.val.2 then (⟨⟨p.val,h⟩,p.prop⟩,false)
    else (⟨⟨(p.val.2,p.val.1),lt_of_le_of_ne (le_of_not_gt h)
      (fun H => p.prop (by change p.val.2 = p.val.1 at H; rw [H]))⟩,fun H => p.prop H.symm⟩,true)
  invFun e := if e.2 then ⟨e.1.val.val.swap,fun H => e.1.prop H.symm⟩ else ⟨e.1.val.val,e.1.prop⟩
  left_inv p := by
    by_cases h : p.val.1 < p.val.2 <;> simp [h,Prod.swap_swap]
  right_inv e := by
    obtain ⟨⟨⟨p,hp⟩,hr⟩,b⟩ := e
    cases b
    · simp [hp]
    · simp [hp,not_lt_of_gt hp,Prod.swap]

theorem cross_count_card_lower (G : SimpleGraph (Fin n)) :
    n * (components G - 1) ≤ 2 * Fintype.card (CrossEdge G) := by
  let C := G.ConnectedComponent
  let q : Fin n → C := G.connectedComponentMk
  have hq : Function.Surjective q := Quot.mk_surjective
  letI : Fintype C := Fintype.ofFinite _
  let Y (x : Fin n) := { y : Fin n // ¬ G.Reachable x y }
  have hcard (x : Fin n) : components G - 1 ≤ Fintype.card (Y x) := by
    let e (z : Y x) : {c : C // c ≠ q x} := ⟨q z.val,fun H => z.prop (ConnectedComponent.exact H.symm)⟩
    letI : Fintype {c : C // c ≠ q x} := Fintype.ofFinite _
    have hsurj : Function.Surjective e := by
      intro z
      obtain ⟨x',hx'⟩ := hq z.val
      refine ⟨⟨x',?_⟩, Subtype.ext hx'⟩
      intro H
      exact z.prop (hx'.symm.trans (ConnectedComponent.sound H.symm))
    have h0 := Fintype.card_le_of_surjective e hsurj
    have h1 : Fintype.card {c : C // c ≠ q x} = Fintype.card C - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (p:=fun c : C => c≠q x)
        (q:=fun c => c∈(Finset.univ : Finset C).erase (q x)) (by intro c; simp)),
        Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    rw [h1] at h0
    simpa [components,Nat.card_eq_fintype_card] using h0
  let E : CrossOrdered G ≃ Σ x : Fin n, Y x :=
    {toFun := fun x => ⟨x.val.1,⟨x.val.2,x.prop⟩⟩,
     invFun := fun x => ⟨(x.1,x.2.val),x.2.prop⟩,
     left_inv := by intro x; cases x; rfl,
     right_inv := by intro x; cases x; rfl}
  have hSum : n * (components G - 1) ≤ ∑ x : Fin n, Fintype.card (Y x) := by
    simpa [Finset.sum_const,Fintype.card_fin] using Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hcard x)
  rw [← Fintype.card_sigma, ← Fintype.card_congr E,
    Fintype.card_congr (crossOrderedEquiv G),Fintype.card_prod,Fintype.card_bool] at hSum
  simpa only [mul_comm (Fintype.card (CrossEdge G)) 2] using hSum

theorem components_crossMerge_exact (G : SimpleGraph (Fin n)) (e : CrossEdge G) :
    components (G ⊔ singletonEdge e.val.val.1 e.val.val.2) + 1 = components G := by
  let x := e.val.val.1
  let y := e.val.val.2
  let q : Fin n → G.ConnectedComponent := G.connectedComponentMk
  have hq : Function.Surjective q := Quot.mk_surjective
  let rep (v : G.ConnectedComponent) := Classical.choose (hq v)
  have hrep (v) : q (rep v) = v := Classical.choose_spec (hq v)
  let b (v : Fin n) : Option (Fin n) := some (rep (q v))
  have hb : graphLabels G b := by
    intro v w
    constructor
    · intro h
      apply ConnectedComponent.exact
      change q v = q w
      rw [← hrep (q v),← hrep (q w)]
      exact congrArg q (Option.some.inj h)
    · intro h
      exact congrArg (fun c => some (rep c)) (ConnectedComponent.sound h)
  have hbp := physicalStep_graphLabels hb x y
  have h₁ := physical_label_count_components G b hb
  have h₂ := physical_label_count_components _ _ hbp
  have hl := physicalStep_count_loss b x y
  have hx : (G ⊔ singletonEdge x y).Reachable x y :=
    (show (G ⊔ singletonEdge x y).Adj x y from Or.inr
      (by have hn : x ≠ y := e.val.prop.ne; simp [singletonEdge,fromEdgeSet_adj,hn])).reachable
  have hs := components_strict (A:=G) (B:=G⊔singletonEdge x y) le_sup_left x y e.prop hx
  change components (G ⊔ singletonEdge x y) + 1 = components G
  unfold components at hs ⊢
  omega

#print axioms cross_count_card_lower
#print axioms components_crossMerge_exact
