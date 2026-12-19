import MakSparsePowers
open Filter Finset
open scoped Topology
namespace MakWindow
variable {V : Type*} [DecidableEq V]

/-- Bounded window comparison on a common embedded finite patch. The finite
matrix rows may vary outside every row inspected by this polynomial. -/
theorem local_sparse_power_tendsto
    (G : SimpleGraph V) (W : ℕ → LocalStep V) (W₀ : LocalStep V)
    (C : V → Finset V) (f : ℕ → L2 V) (f₀ : L2 V)
    (k : ℕ) (x : V)
    (hC : ∀ u, (∃ p : G.Walk x u, p.length ≤ k) →
      W₀.row u ⊆ C u ∧ ∀ᶠ n in atTop, (W n).row u ⊆ C u)
    (hAdj : ∀ u v, v∈C u → u=v ∨ G.Adj u v)
    (hw : ∀ u, (∃ p : G.Walk x u, p.length ≤ k) → ∀ v∈C u,
        Tendsto (fun n => (W n).w u v) atTop (𝓝 (W₀.w u v)))
    (hf : ∀ u, Tendsto (fun n => f n u) atTop (𝓝 (f₀ u))) :
    Tendsto (fun n => ((W n).operator^k) (f n) x) atTop (𝓝 (((W₀.operator)^k) f₀ x)) := by
  induction k generalizing x with
  | zero => simpa using hf x
  | succ k ih =>
    have hx : ∃ p : G.Walk x x, p.length ≤ k+1 := ⟨SimpleGraph.Walk.nil,by simp⟩
    obtain ⟨h0,hn⟩ := hC x hx
    have heq : (fun n => ((W n).operator^(k+1)) (f n) x) =ᶠ[atTop]
      fun n => ∑ j∈C x, (W n).w x j * (((W n).operator^k) (f n)) j := by
      filter_upwards [hn] with n hn'
      rw [pow_succ']
      change (W n).operator (((W n).operator^k) (f n)) x = _
      rw [LocalStep.operator_apply]
      exact sum_subset hn' (fun j _ hj => by simp [(W n).support x j hj])
    have h0eq : ((W₀.operator^(k+1)) f₀) x =
      ∑ j∈C x, W₀.w x j * ((W₀.operator^k) f₀) j := by
      rw [pow_succ']
      change W₀.operator ((W₀.operator^k) f₀) x = _
      rw [LocalStep.operator_apply]
      exact sum_subset h0 (fun j _ hj => by simp [W₀.support x j hj])
    rw [h0eq]
    apply Filter.Tendsto.congr' heq.symm
    apply tendsto_finset_sum
    intro j hj
    apply (hw x hx j hj).mul
    have hPath (u) (hu : ∃ p : G.Walk j u, p.length ≤ k) :
        ∃ p : G.Walk x u, p.length ≤ k+1 := by
      obtain ⟨p,hp⟩ := hu
      rcases hAdj x j hj with h|h
      · subst j
        exact ⟨p, hp.trans (Nat.le_succ _)⟩
      · exact ⟨SimpleGraph.Walk.cons h p, by simpa [Nat.add_comm] using Nat.succ_le_succ hp⟩
    exact ih j (fun u hp => hC u (hPath u hp)) (fun u hp => hw u (hPath u hp))
end MakWindow
