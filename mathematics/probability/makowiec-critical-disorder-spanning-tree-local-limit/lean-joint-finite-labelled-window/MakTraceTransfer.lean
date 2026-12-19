import MakRootPolynomial
import MakEndpointTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace MakWindow
open WiredTransfer (Network vertexDelta vertexResolvent vertexLifted edge_basis_pairing)
variable {V E F Ω : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F] [MeasurableSpace Ω]

noncomputable def rootDiagonal (N : Network V E) (ε : ℝ) (x : V) : ℝ :=
  ⟪vertexDelta x, vertexResolvent N ε (vertexDelta x)⟫_ℝ

theorem rootDiagonal_point (N : Network V E) (ε : ℝ) (x : V) :
    rootDiagonal N ε x = vertexResolvent N ε (vertexDelta x) x :=
  edge_basis_pairing _ _

theorem rootDiagonal_norm_bound (N : Network V E) {ε : ℝ} (hε : 0<ε) (x : V) :
    |rootDiagonal N ε x| ≤ 1/ε := by
  rw [rootDiagonal_point, ← Real.norm_eq_abs]
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ?_
  simpa [delta_norm] using (resolvent_energy N hε (vertexDelta x)).1

theorem expected_bounded_root_resolvent [Nontrivial (L2 V)]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (N : ℕ → Ω → Network V E) (N₀ : Ω → Network V F)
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

theorem expected_root_abs_deletion (μ : Measure Ω) [IsFiniteMeasure μ] (x : V)
    (N : Ω → Network V E) (M : Ω → Network V F) {ε : ℝ} (hε : 0<ε)
    (hmN : AEStronglyMeasurable (fun ω => rootDiagonal (N ω) ε x) μ)
    (hmU : AEStronglyMeasurable (fun ω => rootDiagonal (unionNetwork (N ω) (M ω)) ε x) μ)
    (hMTP :
      (∫⁻ ω, ∑' j, vertexToDeleted M (vertexDeleteCost N M ε) ω x j ∂μ) =
      ∫⁻ ω, ∑' i, vertexToDeleted M (vertexDeleteCost N M ε) ω i x ∂μ)
    (δ : ℝ) (hδ : 0≤δ)
    (hcost : (∫⁻ ω, ∑' e, ENNReal.ofReal (2*(M ω).conductance e/ε^2) *
      endpointShare ((M ω).head e) ((M ω).tail e) x ∂μ) ≤ ENNReal.ofReal δ) :
    |(∫ ω, rootDiagonal (N ω) ε x ∂μ) -
      (∫ ω, rootDiagonal (unionNetwork (N ω) (M ω)) ε x ∂μ)| ≤ δ := by
  have hN : Integrable (fun ω => rootDiagonal (N ω) ε x) μ :=
    (integrable_const (1/ε : ℝ)).mono' hmN (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound (N ω) hε x)
  have hU : Integrable (fun ω => rootDiagonal (unionNetwork (N ω) (M ω)) ε x) μ :=
    (integrable_const (1/ε : ℝ)).mono' hmU (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound _ hε x)
  have hpos : ∀ᵐ ω ∂μ, 0 ≤ rootDiagonal (N ω) ε x -
      rootDiagonal (unionNetwork (N ω) (M ω)) ε x :=
    Eventually.of_forall fun ω => (physical_resolvent_deletion (N ω) (M ω) hε (vertexDelta x)).1
  have hb := (expected_vertex_delete μ (fun _ => x) N M hε hMTP).trans hcost
  rw [← integral_sub hN hU, abs_of_nonneg (integral_nonneg_of_ae hpos)]
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  have hsub : Integrable (fun ω => rootDiagonal (N ω) ε x - rootDiagonal (unionNetwork (N ω) (M ω)) ε x) μ := hN.sub hU
  rw [ofReal_integral_eq_lintegral_ofReal hsub hpos]
  exact hb
/-- Equation (3) on an underlying-graph cutoff coupling. Its three independent
inputs are finite polynomial-window convergence, unimodular mass transport
for the explicit deletion mass, and vanishing expected deleted conductance.
Neither full-root trace nor true kernel convergence is an input. -/
theorem eq3_expected_root_transfer [Nontrivial (L2 V)]
    {E₀ F₀ : Type*} [DecidableEq E₀] [DecidableEq F₀]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : V) {ε : ℝ} (hε : 0<ε)
    (full : ℕ → Ω → ℝ) (full₀ : Ω → ℝ)
    (N : ℕ → ℕ → Ω → Network V E) (M : ℕ → ℕ → Ω → Network V F)
    (N₀ : ℕ → Ω → Network V E₀) (M₀ : ℕ → Ω → Network V F₀)
    (hfull : ∀ m n ω, full n ω = rootDiagonal (unionNetwork (N m n ω) (M m n ω)) ε x)
    (hfull₀ : ∀ m ω, full₀ ω = rootDiagonal (unionNetwork (N₀ m ω) (M₀ m ω)) ε x)
    (T : ∀ m n ω, BoundedIncidence (N m n ω))
    (T₀ : ∀ m ω, BoundedIncidence (N₀ m ω))
    (D : ℕ → ℝ) (hD : ∀ m n ω, (T m n ω).D = D m)
    (hD₀ : ∀ m ω, (T₀ m ω).D = D m)
    (hm : ∀ m n, AEStronglyMeasurable (fun ω => rootDiagonal (N m n ω) ε x) μ)
    (hm₀ : ∀ m, AEStronglyMeasurable (fun ω => rootDiagonal (N₀ m ω) ε x) μ)
    (hfullm : ∀ n, AEStronglyMeasurable (full n) μ) (hfullm₀ : AEStronglyMeasurable full₀ μ)
    (hp : ∀ m, ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun n => ((((T m n ω).asConductance.step hε).operator^j) (vertexDelta x)) x)
        atTop (nhds (((((T₀ m ω).asConductance.step hε).operator^j) (vertexDelta x)) x)))
    (hMTP : ∀ m n,
      (∫⁻ ω, ∑' j, vertexToDeleted (M m n) (vertexDeleteCost (N m n) (M m n) ε) ω x j ∂μ) =
      ∫⁻ ω, ∑' i, vertexToDeleted (M m n) (vertexDeleteCost (N m n) (M m n) ε) ω i x ∂μ)
    (hMTP₀ : ∀ m,
      (∫⁻ ω, ∑' j, vertexToDeleted (M₀ m) (vertexDeleteCost (N₀ m) (M₀ m) ε) ω x j ∂μ) =
      ∫⁻ ω, ∑' i, vertexToDeleted (M₀ m) (vertexDeleteCost (N₀ m) (M₀ m) ε) ω i x ∂μ)
    (hcost : ∀ δ > (0:ℝ), ∃ m,
      ((∫⁻ ω, ∑' e, ENNReal.ofReal (2*(M₀ m ω).conductance e/ε^2) *
        endpointShare ((M₀ m ω).head e) ((M₀ m ω).tail e) x ∂μ) ≤ ENNReal.ofReal δ) ∧
      ∀ᶠ n in atTop, (∫⁻ ω, ∑' e, ENNReal.ofReal (2*(M m n ω).conductance e/ε^2) *
        endpointShare ((M m n ω).head e) ((M m n ω).tail e) x ∂μ) ≤ ENNReal.ofReal δ) :
    Tendsto (fun n => ∫ ω, full n ω ∂μ) atTop (𝓝 (∫ ω, full₀ ω ∂μ)) := by
  apply tendsto_of_two_deletion_errors
    (truncated := fun m n => ∫ ω,rootDiagonal (N m n ω) ε x ∂μ)
    (limTruncated := fun m => ∫ ω,rootDiagonal (N₀ m ω) ε x ∂μ)
  · intro m
    exact expected_bounded_root_resolvent μ (N m) (N₀ m) (T m) (T₀ m)
      (D m) (hD m) (hD₀ m) hε x (hm m) (hp m)
  · intro δ hδ
    obtain ⟨m,h₀,hn⟩ := hcost δ hδ
    refine ⟨m, ?_, ?_⟩
    · have hmU : AEStronglyMeasurable
          (fun ω => rootDiagonal (unionNetwork (N₀ m ω) (M₀ m ω)) ε x) μ := by
        convert hfullm₀ using 1
        funext ω
        exact (hfull₀ m ω).symm
      simp_rw [hfull₀ m]
      exact expected_root_abs_deletion μ x (N₀ m) (M₀ m) hε (hm₀ m) hmU (hMTP₀ m) δ hδ.le h₀
    · filter_upwards [hn] with n hc
      have hmU : AEStronglyMeasurable
          (fun ω => rootDiagonal (unionNetwork (N m n ω) (M m n ω)) ε x) μ := by
        convert hfullm n using 1
        funext ω
        exact (hfull m n ω).symm
      simp_rw [hfull m n,abs_sub_comm]
      exact expected_root_abs_deletion μ x (N m n) (M m n) hε (hm m n) hmU (hMTP m n) δ hδ.le hc
end MakWindow
