import MakActualSampledModels
open Filter MeasureTheory Set
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Retain the chosen unmarked chart whenever it is already rooted. The
repair ensures exactly the original sampled root label, even before its
eventual chart-agreement event. -/
def anchorFiniteRelabel (n : ℕ) (p : finiteRelabel n) (v : vertexAt n) : finiteRelabel n :=
  p.trans (Equiv.swap (p v) ([] : PWVertex)).toEmbedding

theorem repaired_chart_root (n : ℕ) (p : finiteRelabel n) (v : vertexAt n) :
    anchorFiniteRelabel n p v v=[] := by simp [anchorFiniteRelabel,Equiv.swap_apply_left]

theorem repaired_chart_eq_of_root (n : ℕ) (p : finiteRelabel n) (v : vertexAt n) (h : p v=[]) :
    anchorFiniteRelabel n p v=p := by
  ext i
  simp [anchorFiniteRelabel,h]

theorem measurable_repaired_chart (n : ℕ) (p : Ω→finiteRelabel n)
    (v : Ω→vertexAt n) (hp : Measurable p) (hv : ∀ i,MeasurableSet {ω | v ω=i}) :
    Measurable (fun ω => anchorFiniteRelabel n (p ω) (v ω)) := by
  haveI : MeasurableSingletonClass (finiteRelabel n) := ⟨fun _ => trivial⟩
  have hm : Measurable v := by
    apply measurable_to_countable'
    intro i
    exact hv i
  exact (measurable_of_countable (fun x : finiteRelabel n×vertexAt n => anchorFiniteRelabel n x.1 x.2)).comp
    (hp.prodMk hm)

theorem original_chart_survives_anchoring
    (μ : Measure Ω) (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (p : ∀ n,Ω→finiteRelabel n)
    (h : ∀ᵐ ω ∂μ,∀ k,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω k (p n ω)) :
    ∀ᵐ ω ∂μ,∀ k,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω k
      (anchorFiniteRelabel n (p n ω) (o n ω)) := by
  filter_upwards [h] with ω hω
  intro k
  filter_upwards [hω k] with n hn
  rw [repaired_chart_eq_of_root _ _ _ hn.1]
  exact hn
end MakWindow
