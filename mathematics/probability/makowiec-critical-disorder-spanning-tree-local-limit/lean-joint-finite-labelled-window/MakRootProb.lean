import MakActualCutRoot
import MakMaskDegreeMeas
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]

theorem measurable_chosen_row (f : Ω→V→ℝ) (u : Ω→V)
    (hf : ∀ v,Measurable (fun ω => f ω v))
    (hu : ∀ v,MeasurableSet {ω | u ω=v}) : Measurable (fun ω => f ω (u ω)) := by
  intro s hs
  have he : (fun ω => f ω (u ω)) ⁻¹' s =
      ⋃ v : V, {ω | u ω=v} ∩ (fun ω => f ω v) ⁻¹' s := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨v,h,h'⟩ => h.symm ▸ h'⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => (hu v).inter ((hf v) hs)

theorem masked_random_root_measurable
    (N : Ω→Network V E) (P : Ω→E→Prop) (u : Ω→V)
    (hP : ∀ e, MeasurableSet {ω | P ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    (hu : ∀ v,MeasurableSet {ω | u ω=v})
    {ε : ℝ} (hε : 0<ε) :
    Measurable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε (u ω)) :=
  measurable_chosen_row _ u (fun v => masked_quadratic_measurable N P hP hH hT hC hε (vertexDelta v)) hu

theorem root_cutoff_expectation_of_chart
    {Vn En : ℕ→Type*} [∀ n,DecidableEq (Vn n)] [∀ n,DecidableEq (En n)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ∀ n, Ω→Network (Vn n) (En n))
    (N₀ : Ω→Network V E) (P : ∀ n, Ω→En n→Prop) (P₀ : Ω→E→Prop)
    (u : ∀ n,Ω→Vn n) (u₀ : Ω→V) {ε : ℝ} (hε : 0<ε)
    (hm : ∀ n,AEStronglyMeasurable (fun ω => rootDiagonal (subNetwork (N n ω) (P n ω)) ε (u n ω)) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => rootDiagonal (subNetwork (N n ω) (P n ω)) ε (u n ω))
      atTop (𝓝 (rootDiagonal (subNetwork (N₀ ω) (P₀ ω)) ε (u₀ ω)))) :
    Tendsto (fun n => ∫ ω,rootDiagonal (subNetwork (N n ω) (P n ω)) ε (u n ω) ∂μ)
      atTop (𝓝 (∫ ω,rootDiagonal (subNetwork (N₀ ω) (P₀ ω)) ε (u₀ ω) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1/ε) hm (integrable_const _)
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact rootDiagonal_norm_bound _ hε _
  · exact h

end MakWindow
