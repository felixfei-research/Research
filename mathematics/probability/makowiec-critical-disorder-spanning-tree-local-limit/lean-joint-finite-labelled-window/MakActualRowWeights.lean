import MakActualRowMatch
open Finset
namespace MakWindow
open WiredTransfer (Network)

theorem complete_bounded_row_weight
    {V : Type*} [Fintype V] [DecidableEq V] (x : Sym2 V→ℝ) (b R : ℝ)
    (D : ℕ) (inc : V→Finset (Sym2 V))
    (T : BoundedIncidence (physicalDegreeCut (completeConductanceNetwork x b) (completeLow x R) inc D))
    (i j : V) (h : j∈T.nbr i) : T.c i j = Real.exp (-b*x s(i,j)) := by
  obtain ⟨f,hf⟩ := (T.mem_nbr_iff i j).mp h
  have hf' : joins (completeConductanceNetwork x b) i j f.val := hf
  have hval := (complete_joins x b i j f.val).mp hf'
  rw [T.c_single i j f hf]
  · change Real.exp (-b*x f.val) = _
    rw [hval]
  · intro g hg
    apply Subtype.ext
    have hg' : joins (completeConductanceNetwork x b) i j g.val := hg
    exact ((complete_joins x b i j g.val).mp hg').trans hval.symm

theorem pwit_bounded_row_weight (gaps : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost gaps (v,k))))
    (arr : ∀ v,Filter.Tendsto (fun k => pwCost gaps (v,k)) Filter.atTop Filter.atTop)
    (D : ℕ) (inc : PWVertex→Finset PWEdge)
    (T : BoundedIncidence (physicalDegreeCut (pwNetwork gaps b hs) (fun f => pwCost gaps f≤R) inc D))
    (S : ℝ) (r : ℕ) (o i j : PWVertex) (h : j∈T.nbr i) :
    T.c i j = Real.exp (-b*(pwitCostPatch gaps arr S r o).cost i j) := by
  obtain ⟨f,hf⟩ := (T.mem_nbr_iff i j).mp h
  rw [T.c_single i j f hf]
  · change Real.exp (-b*pwCost gaps f.val) = _
    rw [pwitCostPatch_read gaps arr S r o i j f.val hf]
  · intro g hg
    exact Subtype.ext (pw_edge_unique g.val f.val i j hg hf)

end MakWindow
