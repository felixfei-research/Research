import MakTraceTransfer
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace MakWindow
open WiredTransfer (Network vertexDelta vertexResolvent)
variable {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]

theorem expected_bounded_root_resolvent_dep [Nontrivial (L2 V)]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Ω → Type*) (F : Ω → Type*)
    [∀ n ω, DecidableEq (E n ω)] [∀ ω, DecidableEq (F ω)]
    (N : ∀ n ω, Network V (E n ω)) (N₀ : ∀ ω, Network V (F ω))
    (T : ∀ n ω, BoundedIncidence (N n ω)) (T₀ : ∀ ω, BoundedIncidence (N₀ ω))
    (D : ℝ) (hD : ∀ n ω, (T n ω).D = D) (hD₀ : ∀ ω, (T₀ ω).D = D)
    {ε : ℝ} (hε : 0<ε) (x : V)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => rootDiagonal (N n ω) ε x) μ)
    (hp : ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun n => ((((T n ω).asConductance.step hε).operator^j) (vertexDelta x)) x)
        atTop (nhds (((((T₀ ω).asConductance.step hε).operator^j) (vertexDelta x)) x))) :
    Tendsto (fun n => ∫ ω,rootDiagonal (N n ω) ε x ∂μ) atTop
      (𝓝 (∫ ω,rootDiagonal (N₀ ω) ε x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1/ε)
  · exact hm
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact rootDiagonal_norm_bound (N n ω) hε x
  · filter_upwards [hp] with ω hω
    simp only [rootDiagonal_point]
    simp_rw [fun n => (T n ω).resolvent_graph_eq hε (vertexDelta x),
      (T₀ ω).resolvent_graph_eq hε (vertexDelta x)]
    exact bounded_root_resolvent_tendsto (fun n => (T n ω).asConductance)
      (T₀ ω).asConductance D (fun n => hD n ω) (hD₀ ω) hε x hω


end MakWindow
