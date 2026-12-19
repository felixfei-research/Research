import MakPWITPhysicalFiber
open Finset
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

noncomputable def alignSign (x u : V) : ℝ := if x=u then 1 else -1

theorem align_sign_sq (x u : V) : (alignSign x u)^2=1 := by
  unfold alignSign
  split_ifs <;> norm_num

theorem align_incidence (N : Network V E) (u v : V) (f : E) (hn : u≠v)
    (h : joins N u v f) :
    incidence N f=alignSign (N.head f) u • orientedBond u v (N.conductance f) := by
  rcases h with h|h
  · simp [alignSign,h.1,h.2,incidence,orientedBond]
  · rw [alignSign,if_neg (by rw [h.2]; exact hn.symm),neg_one_smul,
      incidence,orientedBond,h.1,h.2,←smul_neg,neg_sub]

theorem bank_orient_reverse (u v : V) (c : ℝ) :
    orientedBond v u c = (-1:ℝ) • orientedBond u v c := by
  unfold orientedBond
  rw [neg_one_smul,←smul_neg,neg_sub]

theorem nbr_symm_at {N : Network V E} (T : BoundedIncidence N) (u v : V) :
    v∈T.nbr u ↔ u∈T.nbr v := by
  rw [T.mem_nbr_iff,T.mem_nbr_iff]
  exact ⟨fun ⟨e,h⟩ => ⟨e,h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩,
    fun ⟨e,h⟩ => ⟨e,h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩⟩

theorem embedded_pair_cost_swap {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ)
    (ω : Ω) (e : ∀ n,finiteRelabel n) (u v : PWVertex) (n : ℕ) :
    embeddedPairCost c ω e u v n=embeddedPairCost c ω e v u n := by
  classical
  by_cases h : ∃ a z : vertexAt n,e n a=u ∧ e n z=v
  · obtain ⟨a,z,ha,hz⟩ := h
    rw [embedded_pair_cost_read c ω e u v n a z ha hz,
      embedded_pair_cost_read c ω e v u n z a hz ha,Sym2.eq_swap]
  · have hh : ¬ ∃ a z : vertexAt n,e n a=v ∧ e n z=u := by
      rintro ⟨a,z,ha,hz⟩
      exact h ⟨z,a,hz,ha⟩
    unfold embeddedPairCost
    rw [dif_neg h,dif_neg hh]

theorem orient_bank_for_pair (f : PWEdge) (z : PWVertex×PWVertex) (c : ℝ)
    (hn : z.1≠z.2) (h : pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2) :
    orientedBond z.1 z.2 c = alignSign (pwHead f) z.1 • orientedBond (pwHead f) (pwTail f) c := by
  rcases h with h|h
  · simp [alignSign,h.1,h.2]
  · rw [h.1,h.2,alignSign,if_neg hn.symm]
    exact bank_orient_reverse _ _ _

end MakWindow

namespace MakWindow
open WiredTransfer Filter
open scoped Topology InnerProductSpace
variable {Ω : Type*}

theorem embedded_bond_align (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (ω : Ω)
    (e : ∀ n,finiteRelabel n) (b : ℕ→ℝ) (f : PWEdge) (z : PWVertex×PWVertex) (n : ℕ)
    (hn : z.1≠z.2) (h : pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2) :
    orientedBond z.1 z.2 (Real.exp (-b n*embeddedPairCost c ω e z.1 z.2 n)) =
      alignSign (pwHead f) z.1 • embeddedBond c ω e b f n := by
  rw [orient_bank_for_pair f z _ hn h]
  congr 1
  unfold embeddedBond
  rcases h with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,embedded_pair_cost_swap c ω e z.1 z.2 n]

theorem pwit_slot_nbr_align {E : Type*} [DecidableEq E] {N : Network PWVertex E}
    (T : BoundedIncidence N) (z : PWVertex×PWVertex) (f : PWEdge)
    (h : pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2) :
    z.2∈T.nbr z.1 ↔ pwTail f∈T.nbr (pwHead f) := by
  rcases h with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,nbr_symm_at T z.1 z.2]

end MakWindow
