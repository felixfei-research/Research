import MakPhysicalIncidence
import MakSparseConvergence
open Filter Finset
open scoped Topology ENNReal
namespace MakWindow
variable {V : Type*} [DecidableEq V]
open WiredTransfer (vertexDelta)

theorem delta_norm (v : V) : ‖vertexDelta v‖ = 1 :=
  (lp.norm_single (E := fun _ : V => ℝ) (by norm_num : (0:ENNReal)<2) v (1:ℝ)).trans (by norm_num)

theorem resolvent_root_poly_bound [Nontrivial (L2 V)]
    (N : BoundedConductances V) {ε : ℝ} (hε : 0<ε) (x : V) (m : ℕ) :
    |N.resolvent hε (vertexDelta x) x -
      (N.D+ε)⁻¹ * ∑ j∈range m, (((N.step hε).operator^j) (vertexDelta x)) x| ≤
        (N.D+ε)⁻¹ * ((N.D/(N.D+ε))^m / (1-N.D/(N.D+ε))) := by
  let T : L2 V →L[ℝ] L2 V :=
    N.resolvent hε - (N.D+ε)⁻¹ • ∑ j ∈ range m, ((N.step hε).operator)^j
  have hnorm : ‖T‖ ≤ _ := N.resolvent_poly hε m
  have heq : (T (vertexDelta x)) x = N.resolvent hε (vertexDelta x) x -
      (N.D+ε)⁻¹ * ∑ j∈range m, (((N.step hε).operator^j) (vertexDelta x)) x := by
    unfold T
    simp
  rw [← heq]
  calc
    _ ≤ ‖T (vertexDelta x)‖ := by
      rw [← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ _ := by
      have h := T.le_opNorm (vertexDelta x)
      rw [delta_norm, mul_one] at h
      exact h.trans hnorm

/-- Fixed degree cutoff on the actual underlying graph. Window-level
coefficient convergence, not resolvent convergence, is the only input. -/
theorem bounded_root_resolvent_tendsto [Nontrivial (L2 V)]
    (N : ℕ → BoundedConductances V) (N₀ : BoundedConductances V)
    (D : ℝ) (hD : ∀ n, (N n).D=D) (hD₀ : N₀.D=D)
    {ε : ℝ} (hε : 0<ε) (x : V)
    (hp : ∀ j, Tendsto (fun n => ((((N n).step hε).operator^j) (vertexDelta x)) x)
      atTop (nhds ((((N₀.step hε).operator^j) (vertexDelta x)) x))) :
    Tendsto (fun n => (N n).resolvent hε (vertexDelta x) x) atTop
      (𝓝 (N₀.resolvent hε (vertexDelta x) x)) := by
  apply tendsto_of_two_deletion_errors (truncated := fun m n => (D+ε)⁻¹ * ∑ j∈range m,
    ((((N n).step hε).operator^j) (vertexDelta x)) x)
    (limTruncated := fun m => (D+ε)⁻¹ * ∑ j∈range m,
    (((N₀.step hε).operator^j) (vertexDelta x)) x)
  · intro m
    exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => hp j)
  · intro δ hδ
    have hDnonneg : 0 ≤ D := by rw [← hD₀]; exact N₀.D_nonneg
    have hq : D/(D+ε) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hq0 : 0 ≤ D/(D+ε) := by positivity
    have hlim : Tendsto (fun m : ℕ =>
        (D+ε)⁻¹ * ((D/(D+ε))^m / (1-D/(D+ε)))) atTop (𝓝 0) := by
      convert tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).div_const (1-D/(D+ε))) using 1
      simp
    have hlim' : ∀ᶠ m : ℕ in atTop,
        (D+ε)⁻¹ * ((D/(D+ε))^m / (1-D/(D+ε))) < δ :=
      hlim.eventually (gt_mem_nhds hδ)
    obtain ⟨m,hm⟩ := hlim'.exists
    refine ⟨m,?_ , Eventually.of_forall fun n => ?_⟩
    · rw [abs_sub_comm]
      exact le_trans (by simpa only [hD₀] using resolvent_root_poly_bound N₀ hε x m) hm.le
    · exact le_trans (by simpa only [hD n] using resolvent_root_poly_bound (N n) hε x m) hm.le
end MakWindow
