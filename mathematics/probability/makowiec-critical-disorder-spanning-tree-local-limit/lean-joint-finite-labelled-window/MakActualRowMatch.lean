import MakLiftedBoundedRows
open Filter Finset
namespace MakWindow

/-- Equality of the retained physical neighbor row, not merely equality
of the graph induced by the displayed chart. The two-hop reserve excludes
extra finite-model neighbors from the endpoint degree test. -/
theorem actual_bounded_row_match
    {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b : ℝ) (gaps : PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b₀*pwCost gaps (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop)
    (S R : ℝ) (hRS : R≤S) (r D : ℕ) (o a : V) (e : V ↪ PWVertex)
    (inc : V→Finset (Sym2 V)) (inc₀ : PWVertex→Finset PWEdge)
    (hi : ∀ i f,f∈inc i ↔ completeLow x R f ∧
      ((completeConductanceNetwork x b).head f=i ∨ (completeConductanceNetwork x b).tail f=i))
    (hi₀ : ∀ i f,f∈inc₀ i ↔ pwCost gaps f≤R ∧ (pwHead f=i ∨ pwTail f=i))
    (T : BoundedIncidence (physicalDegreeCut (completeConductanceNetwork x b) (completeLow x R) inc D))
    (T₀ : BoundedIncidence (physicalDegreeCut (pwNetwork gaps b₀ hs) (fun f => pwCost gaps f≤R) inc₀ D))
    (p : (completeCutGraph x S).Walk o a) (hp : p.length+2≤r)
    (q : (pwCostGraph gaps S).Walk [] (e a)) (hq : q.length+2≤r)
    (δ : ℝ) (hδ : 0≤δ)
    (h : (completeCostPatch x S r o).matches (pwitCostPatch gaps arr S r []) e δ)
    (hGap : ∀ i∈(pwitCostPatch gaps arr S r []).vertices,
      ∀ j∈(pwitCostPatch gaps arr S r []).vertices,
        (pwitCostPatch gaps arr S r []).adjacent i j →
          δ < |(pwitCostPatch gaps arr S r []).cost i j - R|) :
    (T.lift e).nbr (e a) = T₀.nbr (e a) := by
  classical
  let A := completeCostPatch x S r o
  let B := pwitCostPatch gaps arr S r []
  have ha : a∈A.vertices := mem_walkBall.mpr ⟨p,by omega⟩
  have hA := true_mask_bounded_row_eq_chart (completeConductanceNetwork x b) (completeLow x R)
    inc A (completeCutGraph x R) R D a (complete_cut_joins x b R) ?_ hi ?_ T
  · have hB := true_mask_bounded_row_eq_chart (pwNetwork gaps b₀ hs) (fun f => pwCost gaps f≤R)
      inc₀ B (pwCostGraph gaps R) R D (e a) (pwit_cut_joins gaps b₀ R hs) ?_ hi₀ (fun i j e f => pw_edge_unique e f i j) T₀
    · rw [lift_nbr_at,hA,hB]
      exact chart_cut_row_maps A B e δ R D hδ h hGap a ha
    · intro i hi j
      rcases hi with rfl|⟨f,hf,he⟩
      · exact pwit_chart_row_full gaps arr S R hRS r [] _ q (by omega) j
      · have ha' : (pwCostGraph gaps S).Adj (e a) i := ⟨f,hf.trans hRS,he⟩
        exact pwit_chart_row_full gaps arr S R hRS r [] _ (q.concat ha')
          (by simpa using hq) j
  · intro i hi j
    rcases hi with rfl|hij
    · exact complete_chart_row_full x S R hRS r o _ p (by omega) j
    · have ha' : (completeCutGraph x S).Adj a i := ⟨hij.1,hij.2.trans hRS⟩
      exact complete_chart_row_full x S R hRS r o _ (p.concat ha') (by simpa using hp) j
  · intro i j f g hf hg
    exact ((complete_joins x b i j f).mp hf).trans ((complete_joins x b i j g).mp hg).symm

end MakWindow
