import MakPatchRows
open Finset Set
namespace MakWindow

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem walks_pullback_chart (A : CostPatch U) (B : CostPatch V)
    (G : SimpleGraph U) (H : SimpleGraph V) (e : U ↪ V) (δ : ℝ)
    (h : A.matches B e δ)
    (hA : ∀ i j,A.adjacent i j ↔ G.Adj i j)
    (hB : ∀ i j,B.adjacent i j ↔ H.Adj i j)
    {u : U} {v : V} (p : H.Walk (e u) v)
    (hp : ∀ j∈p.support,j∈B.vertices) :
    ∃ w : U, w∈A.vertices ∧ e w=v ∧ ∃ q : G.Walk u w, q.length=p.length := by
  let C : ∀ {a b}, H.Walk a b → Prop := fun {a b} p =>
    ∀ u : U, e u=a → (∀ j∈p.support,j∈B.vertices) →
      ∃ w : U, w∈A.vertices ∧ e w=b ∧ ∃ q : G.Walk u w,q.length=p.length
  have hh (a b : V) (p : H.Walk a b) : C p := by
    induction p with
    | nil =>
      intro u hu hp
      have ha := (h.1 _).mp (hp (e u) (by simp [hu]))
      obtain ⟨w,hw,he⟩ := ha
      have hwu := e.injective (he)
      subst w
      exact ⟨u,hw,hu,SimpleGraph.Walk.nil,rfl⟩
    | @cons a b z hab p ih =>
      intro u hu hp
      have ha := (h.1 a).mp (hp a (by simp))
      obtain ⟨u',hu',he⟩ := ha
      have huu := e.injective (he.trans hu.symm)
      subst u'
      have hb := (h.1 b).mp (hp b (by simp))
      obtain ⟨v,hv,he'⟩ := hb
      have had : G.Adj u v := by
        apply (hA _ _).mp
        apply ((h.2 u hu' v hv).1).mpr
        apply (hB _ _).mpr
        rwa [hu,he']
      obtain ⟨w,hw,hez,q,hq⟩ := ih v he' (fun j hj => hp j (by simp [hj]))
      exact ⟨w,hw,hez,q.cons had,by simp [hq]⟩
  exact hh (e u) v p u rfl hp

end MakWindow

namespace MakWindow
theorem support_bounded_from_root {V : Type*} {H : SimpleGraph V}
    {o z : V} (p : H.Walk o z) (k : ℕ) (h : p.length≤k) :
    ∀ y∈p.support,∃ q : H.Walk o y,q.length≤k := by
  intro y hy
  have hy' : y∈Set.range p.support.get := by rwa [Set.range_list_get]
  rw [←p.range_getVert_eq_range_support_getElem] at hy'
  obtain ⟨n,rfl⟩ := hy'
  exact ⟨p.take n,by simpa using (inf_le_right.trans h : n ⊓ p.length≤k)⟩
end MakWindow

namespace MakWindow
open Finset
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem chart_complete_rows_from_limit_paths
    (A : CostPatch U) (B : CostPatch V) (G : SimpleGraph U) (H : SimpleGraph V)
    (e : U ↪ V) (δ S : ℝ) (hδ : 0≤δ) (h : A.matches B e δ)
    (hA : ∀ i j,A.adjacent i j ↔ G.Adj i j)
    (hB : ∀ i j,B.adjacent i j ↔ H.Adj i j)
    (u : U) (k : ℕ)
    (hvA : ∀ z, (∃ p : G.Walk u z,p.length≤k+1) → z∈A.vertices)
    (hvB : ∀ z, (∃ p : H.Walk (e u) z,p.length≤k+1) → z∈B.vertices)
    (v : V) (p : H.Walk (e u) v) (hp : p.length≤k)
    (hGap : ∀ y∈B.vertices, B.adjacent v y → δ < |B.cost v y - S|) :
    ∃ a : U, e a=v ∧
      (∀ j,G.Adj a j → j∈A.vertices) ∧
      (∀ j,H.Adj v j → j∈B.vertices) ∧
      (chartNeighbours A a S).map e = chartNeighbours B v S := by
  have hsup : ∀ j∈p.support,j∈B.vertices :=
    fun j hj => hvB j (support_bounded_from_root p (k+1) (hp.trans (Nat.le_succ k)) j hj)
  obtain ⟨a,ha,hea,q,hq⟩ := walks_pullback_chart A B G H e δ h hA hB p hsup
  have hq' : q.length≤k := hq.trans_le hp
  refine ⟨a,hea,?_,?_,?_⟩
  · intro j hj
    exact hvA j (walk_reach_one_more G k ⟨q,hq'⟩ hj)
  · intro j hj
    exact hvB j (walk_reach_one_more H k ⟨p,hp⟩ hj)
  · rw [←hea]
    apply chart_neighborhood_maps A B e δ S hδ h a ha
    simpa only [hea] using hGap
end MakWindow
