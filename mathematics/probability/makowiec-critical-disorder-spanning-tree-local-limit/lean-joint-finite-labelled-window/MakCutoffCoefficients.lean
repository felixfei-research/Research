import MakEdgePolynomial

open Filter Finset
open scoped Topology
namespace MakWindow
variable {V : Type*} [DecidableEq V]

theorem physical_step_coeff_tendsto
    (N : ℕ → BoundedConductances V) (N₀ : BoundedConductances V)
    (D : ℝ) (hD : ∀ n, (N n).D=D) (hD₀ : N₀.D=D)
    {ε : ℝ} (hε : 0<ε) (i j : V) (C : Finset V)
    (hRow₀ : N₀.nbr i ⊆ C) (hRow : ∀ᶠ n in atTop, (N n).nbr i ⊆ C)
    (hj : Tendsto (fun n => (N n).c i j) atTop (𝓝 (N₀.c i j)))
    (hC : ∀ k∈C, Tendsto (fun n => (N n).c i k) atTop (𝓝 (N₀.c i k))) :
    Tendsto (fun n => ((N n).step hε).w i j)
      atTop (𝓝 ((N₀.step hε).w i j)) := by
  have hS₀ : ∑ k∈N₀.nbr i, N₀.c i k = ∑ k∈C, N₀.c i k :=
    sum_subset hRow₀ (fun k _ h => N₀.zeroOutside _ _ h)
  have hS : (fun n => ∑ k∈(N n).nbr i, (N n).c i k) =ᶠ[atTop]
    (fun n => ∑ k∈C,(N n).c i k) := hRow.mono (fun n h =>
      sum_subset h (fun k _ hh => (N n).zeroOutside _ _ hh))
  have hSum : Tendsto (fun n => ∑ k∈(N n).nbr i, (N n).c i k) atTop
    (𝓝 (∑ k∈N₀.nbr i, N₀.c i k)) := by
      rw [hS₀]
      exact (tendsto_finset_sum _ hC).congr' hS.symm
  change Tendsto (fun n => (N n).w ε i j) atTop (𝓝 (N₀.w ε i j))
  simp only [BoundedConductances.w,hD,hD₀]
  by_cases h : i=j
  · simpa only [h,if_true] using (hj.add (tendsto_const_nhds.sub hSum)).div_const (D+ε)
  · simpa only [h,if_false,add_zero] using hj.div_const (D+ε)

theorem exp_conductance_tendsto {β₀ : ℝ} {βs x : ℕ → ℝ} {x₀ : ℝ}
    (hb : Tendsto βs atTop (𝓝 β₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => Real.exp (-βs n*x n)) atTop (𝓝 (Real.exp (-β₀*x₀))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (hb.neg.mul hx)

/-- Label convergence in a matched window controls the literal Gibbs
conductances once the cutoff tests are eventually identical. -/
theorem cutoff_conductance_tendsto {βs x : ℕ → ℝ} {β₀ x₀ : ℝ}
    (keep : ℕ → Bool) (keep₀ : Bool)
    (hKeep : ∀ᶠ n in atTop, keep n = keep₀)
    (hb : Tendsto βs atTop (𝓝 β₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => if keep n then Real.exp (-βs n*x n) else 0)
      atTop (𝓝 (if keep₀ then Real.exp (-β₀*x₀) else 0)) := by
  have he : (fun n => if keep n then Real.exp (-βs n*x n) else 0) =ᶠ[atTop]
      fun n => if keep₀ then Real.exp (-βs n*x n) else 0 :=
    hKeep.mono fun _ h => by simp [h]
  apply Tendsto.congr' he.symm
  cases keep₀
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · simpa using exp_conductance_tendsto hb hx
end MakWindow
