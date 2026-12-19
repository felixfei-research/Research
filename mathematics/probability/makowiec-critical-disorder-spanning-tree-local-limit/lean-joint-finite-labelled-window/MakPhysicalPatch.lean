import MakPatchMeasurable

open MeasureTheory Set Filter Finset
open scoped Topology
namespace MakWindow
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

theorem measurable_completeCostPatch (x : Ω → Sym2 V → ℝ) (S : ℝ) (r : ℕ) (v : V)
    (hx : ∀ e,Measurable (fun ω => x ω e)) :
    MeasurableCostPatch (fun ω => completeCostPatch (x ω) S r v) := by
  have hAdj (a b : V) : MeasurableSet {ω | (completeCutGraph (x ω) S).Adj a b} :=
    (MeasurableSet.const _).inter (measurableSet_le (hx s(a,b)) measurable_const)
  exact {
    vertices := fun w => by
      simpa [completeCostPatch,mem_walkBall] using
        graph_le_hops_measurable (fun ω => completeCutGraph (x ω) S) hAdj r v w
    adjacent := hAdj
    cost := fun a b => hx s(a,b)
  }

theorem measurable_pwitCostPatch (G : Ω → PWVertex → ℕ → ℝ)
    (hArr : ∀ ω v,Tendsto (fun k => pwCost (G ω) (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (o : PWVertex)
    (hG : ∀ v k, Measurable (fun ω => G ω v k)) :
    MeasurableCostPatch (fun ω => pwitCostPatch (G ω) (hArr ω) S r o) := by
  classical
  have hCost (e : PWEdge) : Measurable (fun ω => pwCost (G ω) e) :=
    Finset.measurable_sum _ (fun k _ => hG _ k)
  have hAdj (a b : PWVertex) : MeasurableSet {ω | (pwCostGraph (G ω) S).Adj a b} := by
    change MeasurableSet {ω | ∃ e : PWEdge,
      pwCost (G ω) e ≤ S ∧ ((pwHead e=a ∧ pwTail e=b) ∨ (pwTail e=a ∧ pwHead e=b))}
    have h (e : PWEdge) : MeasurableSet {ω | pwCost (G ω) e ≤ S ∧
        ((pwHead e=a ∧ pwTail e=b) ∨ (pwTail e=a ∧ pwHead e=b))} :=
      (measurableSet_le (hCost e) (measurable_const (a := S))).inter (MeasurableSet.const _)
    simpa only [Set.iUnion_setOf] using MeasurableSet.iUnion h
  refine { vertices := fun w => ?_, adjacent := hAdj, cost := ?_ }
  · simpa [pwitCostPatch,actual_windowBall_iff] using
      graph_le_hops_measurable (fun ω => pwCostGraph (G ω) S) hAdj r o w
  · intro a b
    unfold pwitCostPatch
    dsimp only
    split_ifs with he
    · exact hCost _
    · exact measurable_const

theorem matchedPrefix_measurable (A : ℕ→Ω→CostPatch V) (B : ℕ→Ω→CostPatch PWVertex)
    (hA : ∀ k,MeasurableCostPatch (A k)) (hB : ∀ k,MeasurableCostPatch (B k))
    (e : V ↪ PWVertex) (r : Ω→V) (r₀ : PWVertex)
    (hr : MeasurableSet {ω | e (r ω)=r₀}) (m : ℕ) :
    MeasurableSet {ω | matchedPrefix (fun k => A k ω) (fun k => B k ω) e (r ω) r₀ m} := by
  unfold matchedPrefix
  apply hr.inter
  simpa only [Set.iInter_setOf] using MeasurableSet.iInter fun k : ℕ =>
    MeasurableSet.iInter fun _ : k ≤ m =>
      matched_cost_patch_measurable (A k) (B k) (hA k) (hB k) e (1/((m:ℝ)+1))
end MakWindow
