import MakJointWindow
open MeasureTheory Filter Finset Set
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem embedded_pair_cost_measurable (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (e : ∀ n,Ω→finiteRelabel n) (n : ℕ) (u v : PWVertex)
    (hc : ∀ f,Measurable (fun ω => c n ω f)) (he : Measurable (e n)) :
    Measurable (fun ω => embeddedPairCost c ω (fun j => e j ω) u v n) := by
  classical
  let φ (q : finiteRelabel n) ω := if h : ∃ a z : vertexAt n,q a=u ∧ q z=v
    then c n ω s(h.choose,h.choose_spec.choose) else 0
  have hm (q) : Measurable (φ q) := by
    unfold φ
    split_ifs
    · exact hc _
    · exact measurable_const
  exact measurable_chosen_row (fun ω q => φ q ω) (e n) hm
    (fun q => he (by trivial : @MeasurableSet (finiteRelabel n) ⊤ {q}))

end MakWindow
