import MakActualDeletionBindings
import MakDependentTrace

open MeasureTheory Filter
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer (Network vertexDelta vertexResolvent)
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem actual_expected_abs_deletion (μ : Measure Ω) [IsFiniteMeasure μ] (x : V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hm : AEStronglyMeasurable (fun ω => rootDiagonal (N ω) ε x) μ)
    (hmCut : AEStronglyMeasurable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε x) μ)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedVertexMass N P ε ω x j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass N P ε ω i x ∂μ)
    (δ : ℝ) (hδ : 0≤δ)
    (hcost : (∫⁻ ω,∑' e : {e // ¬P ω e}, ENNReal.ofReal (2*(N ω).conductance e.val/ε^2) *
      endpointShare ((N ω).head e.val) ((N ω).tail e.val) x ∂μ) ≤ ENNReal.ofReal δ) :
    |(∫ ω,rootDiagonal (subNetwork (N ω) (P ω)) ε x ∂μ) -
      ∫ ω,rootDiagonal (N ω) ε x ∂μ| ≤ δ := by
  classical
  have hN : Integrable (fun ω => rootDiagonal (N ω) ε x) μ :=
    (integrable_const (1/ε : ℝ)).mono' hm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound _ hε _)
  have hC : Integrable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε x) μ :=
    (integrable_const (1/ε : ℝ)).mono' hmCut (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound _ hε _)
  have hpos : ∀ᵐ ω ∂μ, 0≤rootDiagonal (subNetwork (N ω) (P ω)) ε x-rootDiagonal (N ω) ε x := by
    apply Eventually.of_forall
    intro ω
    have h := (physical_resolvent_deletion (subNetwork (N ω) (P ω))
      (subNetwork (N ω) fun e => ¬P ω e) hε (vertexDelta x)).1
    rw [vertex_resolvent_split (N ω) (P ω) hε] at h
    exact h
  have hsub : Integrable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε x-
      rootDiagonal (N ω) ε x) μ := hC.sub hN
  rw [← integral_sub hC hN,abs_of_nonneg (integral_nonneg_of_ae hpos)]
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  rw [ofReal_integral_eq_lintegral_ofReal hsub hpos]
  exact (actual_expected_vertex_deletion μ (fun _ => x) N P hε hMTP).trans hcost

theorem eq3_on_actual_cutoff_models {E₀ : Type*} [DecidableEq E₀] [Nontrivial (L2 V)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : V) {ε : ℝ} (hε : 0<ε)
    (N : ℕ→Ω→Network V E) (N₀ : Ω→Network V E₀)
    (P : ℕ→ℕ→Ω→E→Prop) (P₀ : ℕ→Ω→E₀→Prop)
    (T : ∀ m n ω,BoundedIncidence (subNetwork (N n ω) (P m n ω)))
    (T₀ : ∀ m ω,BoundedIncidence (subNetwork (N₀ ω) (P₀ m ω)))
    (D : ℕ→ℝ) (hD : ∀ m n ω,(T m n ω).D = D m)
    (hD₀ : ∀ m ω,(T₀ m ω).D = D m)
    (hN : ∀ n,AEStronglyMeasurable (fun ω => rootDiagonal (N n ω) ε x) μ)
    (hN₀ : AEStronglyMeasurable (fun ω => rootDiagonal (N₀ ω) ε x) μ)
    (hC : ∀ m n,AEStronglyMeasurable (fun ω => rootDiagonal (subNetwork (N n ω) (P m n ω)) ε x) μ)
    (hC₀ : ∀ m,AEStronglyMeasurable (fun ω => rootDiagonal (subNetwork (N₀ ω) (P₀ m ω)) ε x) μ)
    (hp : ∀ m, ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun n => ((((T m n ω).asConductance.step hε).operator^j) (vertexDelta x)) x)
        atTop (nhds (((((T₀ m ω).asConductance.step hε).operator^j) (vertexDelta x)) x)))
    (hMTP : ∀ m n,(∫⁻ ω,∑' j,actualDeletedVertexMass (N n) (P m n) ε ω x j ∂μ)
      = ∫⁻ ω,∑' i,actualDeletedVertexMass (N n) (P m n) ε ω i x ∂μ)
    (hMTP₀ : ∀ m,(∫⁻ ω,∑' j,actualDeletedVertexMass N₀ (P₀ m) ε ω x j ∂μ)
      = ∫⁻ ω,∑' i,actualDeletedVertexMass N₀ (P₀ m) ε ω i x ∂μ)
    (hcost : ∀ δ>(0:ℝ),∃ m,
      ((∫⁻ ω,∑' e : {e // ¬P₀ m ω e}, ENNReal.ofReal (2*(N₀ ω).conductance e.val/ε^2) *
         endpointShare ((N₀ ω).head e.val) ((N₀ ω).tail e.val) x ∂μ)≤ENNReal.ofReal δ) ∧
      ∀ᶠ n in atTop, (∫⁻ ω,∑' e : {e // ¬P m n ω e}, ENNReal.ofReal (2*(N n ω).conductance e.val/ε^2) *
         endpointShare ((N n ω).head e.val) ((N n ω).tail e.val) x ∂μ) ≤ ENNReal.ofReal δ) :
    Tendsto (fun n => ∫ ω,rootDiagonal (N n ω) ε x ∂μ) atTop
      (nhds (∫ ω,rootDiagonal (N₀ ω) ε x ∂μ)) := by
  classical
  apply tendsto_of_two_deletion_errors
    (truncated := fun m n => ∫ ω,rootDiagonal (subNetwork (N n ω) (P m n ω)) ε x ∂μ)
    (limTruncated := fun m => ∫ ω,rootDiagonal (subNetwork (N₀ ω) (P₀ m ω)) ε x ∂μ)
  · intro m
    exact expected_bounded_root_resolvent_dep μ
      (fun n ω => {e // P m n ω e}) (fun ω => {e // P₀ m ω e})
      (fun n ω => subNetwork (N n ω) (P m n ω)) (fun ω => subNetwork (N₀ ω) (P₀ m ω))
      (T m) (T₀ m) (D m) (hD m) (hD₀ m) hε x (hC m) (hp m)
  · intro δ hδ
    obtain ⟨m,h₀,hn⟩ := hcost δ hδ
    refine ⟨m,actual_expected_abs_deletion μ x N₀ (P₀ m) hε hN₀ (hC₀ m) (hMTP₀ m) δ hδ.le h₀,?_⟩
    filter_upwards [hn] with n hc
    rw [abs_sub_comm]
    exact actual_expected_abs_deletion μ x (N n) (P m n) hε (hN n) (hC m n) (hMTP m n) δ hδ.le hc

end MakWindow
