import MakBoundedChartRows
open Filter Finset
namespace MakWindow
open WiredTransfer (Network)

variable {V : Type*} [Fintype V] [DecidableEq V]
def completeLow (x : Sym2 V→ℝ) (R : ℝ) (e : Sym2 V) : Prop :=
  e.out.1 ≠ e.out.2 ∧ x e≤R

theorem complete_cut_joins (x : Sym2 V→ℝ) (b R : ℝ) (i j : V) :
    (completeCutGraph x R).Adj i j ↔
      ∃ e,completeLow x R e ∧ joins (completeConductanceNetwork x b) i j e := by
  constructor
  · rintro ⟨hn,hle⟩
    let e := s(i,j)
    have he : joins (completeConductanceNetwork x b) i j e :=
      (complete_joins x b i j e).mpr rfl
    refine ⟨e,⟨?_,hle⟩,he⟩
    rcases he with h|h
    · exact fun he => hn (h.1.symm.trans (he.trans h.2))
    · exact fun he => hn (h.1.symm.trans (he.symm.trans h.2))
  · rintro ⟨e,⟨hn,hle⟩,he⟩
    have he' := (complete_joins x b i j e).mp he
    refine ⟨?_,he' ▸ hle⟩
    intro heq
    rcases he with h|h
    · exact hn (h.1.trans (heq.trans h.2.symm))
    · exact hn (h.2.trans (heq.symm.trans h.1.symm))

theorem pwit_cut_joins (gaps : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost gaps (v,k)))) (i j : PWVertex) :
    (pwCostGraph gaps R).Adj i j ↔
      ∃ e,pwCost gaps e≤R ∧ joins (pwNetwork gaps b hs) i j e := Iff.rfl

theorem complete_chart_row_full (x : Sym2 V→ℝ) (S R : ℝ) (hRS : R≤S)
    (r : ℕ) (o i : V) (p : (completeCutGraph x S).Walk o i) (hp : p.length+1≤r) (j : V) :
    j∈chartNeighbours (completeCostPatch x S r o) i R ↔ (completeCutGraph x R).Adj i j := by
  rw [chartNeighbours_member]
  constructor
  · rintro ⟨_,hij,hc⟩
    exact ⟨hij.1,hc⟩
  · intro h
    have ha : (completeCutGraph x S).Adj i j := ⟨h.1,h.2.trans hRS⟩
    exact ⟨mem_walkBall.mpr ⟨p.concat ha,by simpa using hp⟩,ha,h.2⟩

theorem pwit_chart_row_full (gaps : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop)
    (S R : ℝ) (hRS : R≤S) (r : ℕ) (o i : PWVertex) (p : (pwCostGraph gaps S).Walk o i)
    (hp : p.length+1≤r) (j : PWVertex) :
    j∈chartNeighbours (pwitCostPatch gaps arr S r o) i R ↔ (pwCostGraph gaps R).Adj i j := by
  rw [chartNeighbours_member]
  constructor
  · rintro ⟨_,⟨f,_,hf⟩,hc⟩
    rw [pwitCostPatch_read gaps arr S r o i j f hf] at hc
    exact ⟨f,hc,hf⟩
  · rintro ⟨f,hf,hij⟩
    have ha : (pwCostGraph gaps S).Adj i j := ⟨f,hf.trans hRS,hij⟩
    have hm : j∈(pwitCostPatch gaps arr S r o).vertices :=
      (actual_windowBall_iff _ (pwCostGraph_localfinite gaps S arr) r _ _).mpr
        ⟨p.concat ha,by simpa using hp⟩
    exact ⟨hm,ha,(pwitCostPatch_read gaps arr S r o i j f hij).symm ▸ hf⟩
end MakWindow
