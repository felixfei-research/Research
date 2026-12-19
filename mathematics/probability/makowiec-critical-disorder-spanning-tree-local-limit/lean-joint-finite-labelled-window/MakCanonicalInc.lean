import MakRowToResolvent
open Set Filter Finset
namespace MakWindow
open WiredTransfer (Network)

noncomputable def completeInc {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b R : ℝ) (i : V) : Finset (Sym2 V) := by
  classical
  let N := completeConductanceNetwork x b
  exact univ.filter (fun e => completeLow x R e ∧ (N.head e=i ∨ N.tail e=i))

theorem complete_inc_mem {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b R : ℝ) (i : V) (e : Sym2 V) :
    e∈completeInc x b R i ↔ completeLow x R e ∧
      ((completeConductanceNetwork x b).head e=i ∨ (completeConductanceNetwork x b).tail e=i) := by
  classical
  simp [completeInc]

theorem finite_pwit_inc (gaps : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost gaps (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop) (i : PWVertex) :
    {f : PWEdge | pwCost gaps f≤R ∧ (pwHead f=i ∨ pwTail f=i)}.Finite := by
  let N := pwNetwork gaps b hs
  let Q : Set PWEdge := {f | pwCost gaps f≤R ∧ (pwHead f=i ∨ pwTail f=i)}
  have h (f : PWEdge) (hf : f∈Q) : joins N i (other N i f) f := by
    have hh := hf.2
    change N.head f=i ∨ N.tail f=i at hh
    unfold joins other
    split_ifs <;> grind
  apply Set.Finite.of_injOn (f := other N i) (t := (pwCostGraph gaps R).neighborSet i)
  · intro f hf
    exact ⟨f,hf.1,h f hf⟩
  · intro f hf g hg he
    exact pw_edge_unique f g i (other N i f) (h f hf) (he ▸ h g hg)
  · exact pwCostGraph_localfinite gaps R arr i

noncomputable def pwitInc (gaps : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost gaps (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop) (i : PWVertex) :
    Finset PWEdge := (finite_pwit_inc gaps b R hs arr i).toFinset

theorem pwit_inc_mem (gaps : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost gaps (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop) (i : PWVertex) (e : PWEdge) :
    e∈pwitInc gaps b R hs arr i ↔ pwCost gaps e≤R ∧ (pwHead e=i ∨ pwTail e=i) :=
  Set.Finite.mem_toFinset _

end MakWindow
