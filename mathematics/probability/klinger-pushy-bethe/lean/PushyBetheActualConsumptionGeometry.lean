import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

noncomputable section

namespace PushyBethe

/-- A vacancy born in the newly revealed descendant layer at depth k+1.
The b-letter words give the actual D=b^(k+1) possible newborn addresses. -/
abbrev BirthSlot (b k : ℕ) := Fin (k+1) → Fin b

def slotWord {b k : ℕ} (s : BirthSlot b k) : List ℕ :=
  List.ofFn (fun i => (s i).val)

/-- The rooted z=b+1 regular tree, represented by addresses. -/
def regularAddress (b : ℕ) (x : List ℕ) : Prop :=
  ∀ i : ℕ, ∀ hi : i < x.length, x[i] < if i = 0 then b+1 else b

/-- Only the geometric data of actual vacancy births and consumption, not
offspring probabilities, escape, or a finite energy assumption. -/
structure Geometry (V : Type*) (b k : ℕ) where
  consumedAt : V → List ℕ
  consumedAt_inj : Function.Injective consumedAt
  addressValid : ∀ v, regularAddress b (consumedAt v)
  walkable : Set (List ℕ)
  prefixClosed : ∀ {x}, x ∈ walkable → ∀ n : ℕ, x.take n ∈ walkable
  consumedWalkable : ∀ v, consumedAt v ∈ walkable
  born : Set (V × BirthSlot b k)
  child : {a // a ∈ born} → V
  consumedBelow : ∀ e : {a // a ∈ born}, ∃ r : ℕ,
    1 ≤ r ∧ r ≤ k+1 ∧ consumedAt (child e) = consumedAt e.val.1 ++ (slotWord e.val.2).take r

variable {V : Type*} {b k : ℕ} (G : Geometry V b k)

abbrev Geometry.Edge := {e // e ∈ G.born}

def Geometry.from (e : G.Edge) : List ℕ := G.consumedAt e.val.1
def Geometry.to (e : G.Edge) : List ℕ := G.consumedAt (G.child e)

/-- Each physical edge is indexed by the address of its child. -/
def physicalTrace (a c : List ℕ) : Finset (List ℕ) :=
  (Finset.Ioc a.length c.length).image (fun n => c.take n)

def Geometry.route (e : G.Edge) : Finset (List ℕ) :=
  physicalTrace (G.from e) (G.to e)

theorem physicalTrace_mem {a c x : List ℕ} :
    x ∈ physicalTrace a c ↔ a.length < x.length ∧ x.length ≤ c.length ∧ c.take x.length = x := by
  unfold physicalTrace
  constructor
  · intro h
    obtain ⟨n,hn,hx⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_Ioc.mp hn
    have hlen : x.length = n := (congrArg List.length hx).symm.trans (List.length_take_of_le hh.2)
    exact ⟨by simpa only [hlen] using hh.1, by simpa only [hlen] using hh.2,
      by simpa only [hlen] using hx⟩
  · rintro ⟨ha,hc,hx⟩
    exact Finset.mem_image.mpr ⟨x.length, Finset.mem_Ioc.mpr ⟨ha,hc⟩,hx⟩

theorem Geometry.length_increment (e : G.Edge) :
    1 ≤ (G.to e).length-(G.from e).length ∧ (G.to e).length-(G.from e).length ≤ k+1 := by
  obtain ⟨r,hr,hrk,he⟩ := G.consumedBelow e
  have ht : ((slotWord e.val.2).take r).length = r :=
    List.length_take_of_le (by simpa [slotWord] using hrk)
  change 1 ≤ (G.consumedAt (G.child e)).length - (G.consumedAt e.val.1).length ∧
    (G.consumedAt (G.child e)).length - (G.consumedAt e.val.1).length ≤ k+1
  rw [he,List.length_append,ht]
  omega

theorem Geometry.source_prefix_target (e : G.Edge) :
    (G.to e).take (G.from e).length = G.from e := by
  obtain ⟨r,_,_,h⟩ := G.consumedBelow e
  unfold Geometry.from Geometry.to
  rw [h,List.take_left]

theorem regularAddress_take {x : List ℕ} (hx : regularAddress b x) (n : ℕ) :
    regularAddress b (x.take n) := by
  intro i hi
  rw [List.getElem_take]
  exact hx i (hi.trans_le (List.length_take_le' _ _))

theorem Geometry.route_path_length (e : G.Edge) : (G.route e).card ≤ k+1 := by
  unfold Geometry.route physicalTrace
  exact (Finset.card_image_le).trans
    (by rw [Nat.card_Ioc]; exact (G.length_increment e).2)

theorem Geometry.route_is_real_child_edge {e : G.Edge} {x : List ℕ} (hx : x ∈ G.route e) :
    x ≠ [] ∧ regularAddress b x ∧ x.take (G.from e).length = G.from e := by
  have hm := physicalTrace_mem.mp hx
  refine ⟨?_,?_,?_⟩
  · intro hz
    simp [hz] at hm
  · rw [← hm.2.2]
    exact regularAddress_take (G.addressValid (G.child e)) _
  · rw [← hm.2.2,List.take_take,min_eq_left hm.1.le]
    exact G.source_prefix_target e

theorem Geometry.route_inside_walkable {e : G.Edge} {x : List ℕ} (hx : x ∈ G.route e) :
    x ∈ G.walkable ∧ x.take (x.length-1) ∈ G.walkable := by
  have h := physicalTrace_mem.mp hx
  have hc : x ∈ G.walkable := h.2.2 ▸
    G.prefixClosed (G.consumedWalkable (G.child e)) x.length
  exact ⟨hc,G.prefixClosed hc _⟩

/-- Two abstract edges through one physical edge can be distinguished by
backward ancestor distance and the actual birth-layer word. -/
def Geometry.edgeCode (x : List ℕ) (e : {e : G.Edge // x ∈ G.route e}) :
    Fin (k+1) × BirthSlot b k :=
  (⟨x.length-(G.from e.val).length-1, by
      have hx := physicalTrace_mem.mp e.property
      have h := (G.length_increment e.val).2
      omega⟩,e.val.val.2)

theorem Geometry.edgeCode_injective (x : List ℕ) : Function.Injective (G.edgeCode x) := by
  intro e f h
  have hxe := physicalTrace_mem.mp e.property
  have hxf := physicalTrace_mem.mp f.property
  have hdist := congrArg (fun (c : Fin (k+1) × BirthSlot b k) => c.1.val) h
  change x.length-(G.from e.val).length-1 = x.length-(G.from f.val).length-1 at hdist
  have heq : (G.from e.val).length = (G.from f.val).length := by omega
  have hfrom : G.from e.val = G.from f.val := by
    rw [← (G.route_is_real_child_edge e.property).2.2, ← (G.route_is_real_child_edge f.property).2.2, heq]
  have hf : e.val.val.1 = f.val.val.1 := G.consumedAt_inj hfrom
  have hs : e.val.val.2 = f.val.val.2 := congrArg (fun c : Fin (k+1) × BirthSlot b k => c.2) h
  exact Subtype.ext (Subtype.ext (Prod.ext hf hs))

theorem Geometry.fiber_finite (x : List ℕ) : {e : G.Edge | x ∈ G.route e}.Finite := by
  letI : Finite ↥({e : G.Edge | x ∈ G.route e} : Set G.Edge) := Finite.of_injective _ (G.edgeCode_injective x)
  exact Set.toFinite _

def Geometry.fiber (x : List ℕ) : Finset G.Edge := (G.fiber_finite x).toFinset

theorem Geometry.mem_fiber {x : List ℕ} {e : G.Edge} :
    e ∈ G.fiber x ↔ x ∈ G.route e := by
  simp [Geometry.fiber]

theorem Geometry.card_fiber (x : List ℕ) : (G.fiber x).card ≤ (k+1)*b^(k+1) := by
  classical
  let A := Fin (k+1) × BirthSlot b k
  let g : ↥(G.fiber x) → ↥(Finset.univ : Finset A) :=
    fun e => ⟨G.edgeCode x ⟨e.val,G.mem_fiber.mp e.property⟩,Finset.mem_univ _⟩
  have hg : Function.Injective g := by
    intro e f h
    apply Subtype.ext
    have hc : G.edgeCode x ⟨e.val,G.mem_fiber.mp e.property⟩ =
        G.edgeCode x ⟨f.val,G.mem_fiber.mp f.property⟩ :=
      congrArg (fun v : ↥(Finset.univ : Finset A) => v.val) h
    exact congrArg (fun v : {u : G.Edge // x ∈ G.route u} => v.val) ((G.edgeCode_injective x) hc)
  have h := Finset.card_le_card_of_injective hg
  simpa [A,BirthSlot,Fintype.card_fun] using h

end PushyBethe
