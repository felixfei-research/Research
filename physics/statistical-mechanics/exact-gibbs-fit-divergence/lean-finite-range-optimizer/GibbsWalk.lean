import GibbsFlow
open scoped BigOperators
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (s t : E → V) (f : E → ℝ)
inductive Walk : ℕ → V → Type _
  | nil (v : V) : Walk 0 v
  | cons {n : ℕ} (e : E) : Walk n (t e) → Walk (n+1) (s e)
def Walk.energy : {n : ℕ} → {v : V} → Walk s t n v → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e w => f e + Walk.energy w

noncomputable def best (hs : Function.Surjective s) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | n+1 => fun v =>
    let edges := Finset.univ.filter (fun e => s e = v)
    edges.inf' (by
      obtain ⟨e, rfl⟩ := hs v
      exact ⟨e, by simp [edges]⟩) (fun e => f e + best hs n (t e))

theorem best_le_edge (hs : Function.Surjective s) (n : ℕ) (e : E) :
    best s t f hs (n+1) (s e) ≤ f e + best s t f hs n (t e) := by
  rw [best]
  apply Finset.inf'_le
  simp

theorem best_attained (hs : Function.Surjective s) (n : ℕ) (v : V) :
    ∃ w : Walk s t n v, w.energy s t f = best s t f hs n v := by
  induction n generalizing v with
  | zero => exact ⟨.nil v, rfl⟩
  | succ n ih =>
    classical
    have he : (Finset.univ.filter (fun e => s e = v)).Nonempty := by
      obtain ⟨e, rfl⟩ := hs v
      exact ⟨e, by simp⟩
    obtain ⟨e, he', hmin⟩ := Finset.exists_mem_eq_inf' he
      (fun e => f e + best s t f hs n (t e))
    have hev : s e = v := (Finset.mem_filter.mp he').2
    subst v
    obtain ⟨w,hw⟩ := ih (t e)
    refine ⟨.cons e w, ?_⟩
    change f e + w.energy s t f = _
    rw [hw]
    simpa only [best] using hmin.symm

theorem outflow_weighted_sum (z : E → V) (q : E → ℝ) (g : V → ℝ) :
    (∑ v, outflow z q v * g v) = ∑ e, q e * g (z e) := by
  classical
  unfold outflow
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem exists_literal_walk_of_at_most_mean_energy
    (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q) (n : ℕ) :
    ∃ v, ∃ w : Walk s t n v, w.energy s t f ≤ (n : ℝ) * mean q f := by
  classical
  let ρ := outflow s q
  have hn (v : V) : 0 ≤ ρ v := by
    apply Finset.sum_nonneg
    intro e _
    split <;> simp [hq.1]
  have hmass : ∑ v, ρ v = 1 := by
    have hh : (∑ v, outflow s q v) = ∑ e, q e := by
      simpa using outflow_weighted_sum s q (fun _ => 1)
    exact hh.trans hq.2.1
  have hb (m : ℕ) : (∑ v, ρ v * best s t f hs m v) ≤ (m : ℝ) * mean q f := by
    induction m with
    | zero => simp [best]
    | succ m ih =>
      have hb := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
        mul_le_mul_of_nonneg_left (best_le_edge s t f hs m e) (hq.1 e))
      simp only [mul_add, Finset.sum_add_distrib] at hb
      have hl := outflow_weighted_sum s q (best s t f hs (m+1))
      have hr := outflow_weighted_sum t q (best s t f hs m)
      have he : outflow t q = ρ := funext (fun v => (hq.2.2 v).symm)
      rw [he] at hr
      rw [← hl, ← hr] at hb
      push_cast
      change _ ≤ _ at hb
      unfold mean at ih ⊢
      linarith
  by_contra! h
  have ho : ∃ v, 0 < ρ v := by
    by_contra! h₀
    have hz : ∀ v, ρ v = 0 := fun v => le_antisymm (h₀ v) (hn v)
    simp [hz] at hmass
  obtain ⟨v,hv⟩ := ho
  have hd (x : V) : (n:ℝ) * mean q f < best s t f hs n x := by
    obtain ⟨w,hw⟩ := best_attained s t f hs n x
    rw [← hw]
    exact h x w
  have hlt := Finset.sum_lt_sum
    (fun x (_ : x ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hd x).le (hn x))
    ⟨v, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd v) hv⟩
  rw [← Finset.sum_mul, hmass, one_mul] at hlt
  exact (not_lt_of_ge (hb n)) hlt
end GibbsFit
