import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.Compact

/-!
Real compact positivity dynamics for ordinary fBM §5. The weak norm
p(f)=∫ ψ*|f| need not be equivalent to the L² norm. Compactness, weak
nonexpansion, and strict weak decrease on the left-mean-zero hyperplane
still give norm convergence there. This avoids assumptions about
selfadjointness and avoids a complex spectral decomposition.
-/

noncomputable section
open Set Metric Filter
open scoped Topology

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem uniform_pos_on_compact
    {K : Set E} (hK : IsCompact K) {p : E → ℝ} (hp : Continuous p)
    (hpos : ∀ x ∈ K, 0 < p x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ p x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hp.continuousOn
    exact ⟨p x,hpos x hx,fun y hy ↦ hmin hy⟩
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩

theorem positiveCompact_powers_uniform_bound
    (S : E →L[ℝ] E) (hS : IsCompactOperator S)
    (p : E → ℝ) (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hpPos : ∀ x, x ≠ 0 → 0 < p x) (hpSmul : ∀ (a : ℝ) x, p (a • x) = |a| * p x)
    (hMono : ∀ x, p (S x) ≤ p x) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, p x ≤ L*‖x‖) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ∀ x, ‖(S^n) x‖ ≤ M*‖x‖ := by
  let F := closure (S '' closedBall 0 1)
  let K := F ∩ {x : E | (1/2 : ℝ) ≤ ‖x‖}
  have hA : IsCompactOperator S.toLinearMap := hS
  have hF : IsCompact F := hA.isCompact_closure_image_closedBall 1
  have hK : IsCompact K := hF.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨δ,hδ,hMin⟩ := uniform_pos_on_compact hK hp (by
    intro y hy
    apply hpPos
    intro h
    have hh := hy.2
    norm_num [h] at hh)
  let C := ‖S‖/δ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hδ.le
  have hSingle (x : E) : ‖S x‖ ≤ max (‖x‖/2) (C*p x) := by
    by_cases hx : x = 0
    · rw [hx,map_zero,norm_zero,zero_div]
      exact le_max_left _ _
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let z := (‖x‖)⁻¹ • x
    have hz : ‖z‖ = 1 := by
      simp only [z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnx.le)]
      exact inv_mul_cancel₀ hnx.ne'
    have hxz : ‖x‖ • z = x := by
      rw [show z = (‖x‖)⁻¹ • x from rfl,smul_smul,mul_inv_cancel₀ hnx.ne',one_smul]
    have hFz : S z ∈ F := subset_closure ⟨z,by rw [mem_closedBall,dist_zero_right,hz],rfl⟩
    have hxS : ‖S x‖ = ‖x‖*‖S z‖ := by
      exact (congrArg (fun y ↦ ‖S y‖) hxz).symm.trans
        (by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnx.le])
    have hxp : p x = ‖x‖*p z := by
      simpa only [hpSmul,abs_of_nonneg hnx.le] using (congrArg p hxz).symm
    by_cases hLarge : (1/2 : ℝ) ≤ ‖S z‖
    · have hdz : δ ≤ p z := (hMin _ ⟨hFz,hLarge⟩).trans (hMono z)
      have hCS : ‖S z‖ ≤ C*p z := by
        calc
          ‖S z‖ ≤ ‖S‖ := S.unit_le_opNorm z hz.le
          _ = C*δ := by dsimp [C]; exact (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ C*p z := mul_le_mul_of_nonneg_left hdz hC
      apply le_trans _ (le_max_right _ _)
      rw [hxS,hxp,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left hCS hnx.le
    · apply le_trans _ (le_max_left _ _)
      rw [hxS,show ‖x‖/2 = ‖x‖ * (1/2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hLarge).le hnx.le
  let M := max 1 (C*L)
  have hM : 1 ≤ M := le_max_left _ _
  have hPowerP (n : ℕ) (x : E) : p ((S^n) x) ≤ p x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (hMono _).trans ih
  refine ⟨M,hM,?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    simpa using mul_le_mul_of_nonneg_right hM (norm_nonneg x)
  | succ n ih =>
    intro x
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    apply (hSingle _).trans
    apply max_le
    · exact (div_le_self (norm_nonneg _) (by norm_num)).trans (ih x)
    · calc
        C*p ((S^n) x) ≤ C*p x := mul_le_mul_of_nonneg_left (hPowerP n x) hC
        _ ≤ C*(L*‖x‖) := mul_le_mul_of_nonneg_left (hL x) hC
        _ ≤ M*‖x‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

theorem positiveCompact_powers_vanish_on_strict_subspace
    (S : E →L[ℝ] E) (hS : IsCompactOperator S)
    (p : E → ℝ) (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hMono : ∀ x, p (S x) ≤ p x)
    (U : Submodule ℝ E) (hUClosed : IsClosed (U : Set E))
    (hInv : ∀ x ∈ U, S x ∈ U)
    (hStrict : ∀ x ∈ U, x ≠ 0 → p (S x) < p x)
    {L M : ℝ} (hL : ∀ x, p x ≤ L*‖x‖) (hL0 : 0 ≤ L) (hM : 1 ≤ M)
    (hPower : ∀ n : ℕ, ∀ x, ‖(S^n) x‖ ≤ M*‖x‖) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ U, ‖x‖ ≤ 1 → ‖(S^n) x‖ < ε := by
  intro ε hε
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let F := closure (S '' closedBall 0 M)
  let K := (F ∩ (U : Set E)) ∩ {x : E | ε/M ≤ ‖x‖}
  have hA : IsCompactOperator S.toLinearMap := hS
  have hF : IsCompact F := hA.isCompact_closure_image_closedBall M
  have hK : IsCompact K := (hF.inter_right hUClosed).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨δ,hδ,hDrop⟩ := uniform_pos_on_compact hK (hp.sub (hp.comp S.continuous)) (by
    intro y hy
    have hY : y ≠ 0 := by
      intro e
      have h : ε/M ≤ ‖y‖ := hy.2
      rw [e,norm_zero] at h
      exact (not_le_of_gt (div_pos hε hM0)) h
    exact sub_pos.mpr (hStrict _ hy.1.2 hY))
  obtain ⟨N,hN⟩ := exists_nat_gt (L/δ)
  refine ⟨N+1,?_⟩
  intro n hn x hx hnx
  by_contra! hLate
  have hPU (j : ℕ) : (S^j) x ∈ U := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact hInv _ ih
  have hKIter (j : ℕ) (hj : j+1 ≤ n) : (S^(j+1)) x ∈ K := by
    refine ⟨⟨?_,hPU _⟩,?_⟩
    · apply subset_closure
      refine ⟨(S^j) x, ?_,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        exact (hPower _ _).trans (by simpa using mul_le_mul_of_nonneg_left hnx hM0.le)
      · rw [pow_succ',ContinuousLinearMap.mul_apply]
    · apply (div_le_iff₀ hM0).2
      rw [mul_comm]
      have hEd : n-j.succ+j.succ = n := Nat.sub_add_cancel hj
      have hPow := hPower (n-j.succ) ((S^(j+1)) x)
      rw [← ContinuousLinearMap.mul_apply,← pow_add,hEd] at hPow
      exact hLate.trans hPow
  have hTel : ∀ j : ℕ, j+1 ≤ n →
      p ((S^(j+1)) x) + (j : ℝ)*δ ≤ p (S x) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hJ
      have hJ' : j+1 ≤ n := (Nat.le_succ _).trans hJ
      have hd := hDrop _ (hKIter j hJ')
      simp only [Function.comp_apply] at hd
      have hE : S ((S^(j+1)) x) = (S^(j.succ+1)) x := by
        change S ((S^(j+1)) x) = (S^((j+1)+1)) x
        exact (congrArg (fun Q : E →L[ℝ] E ↦ Q x) (pow_succ' S (j+1))).symm
      rw [hE] at hd
      have hi := ih hJ'
      rw [Nat.cast_succ]
      linarith
  have hLt : L < (N : ℝ)*δ := (div_lt_iff₀ hδ).mp hN
  have hFin := hTel N hn
  have hPx : p (S x) ≤ L := (hMono x).trans ((hL x).trans
    (by simpa using mul_le_mul_of_nonneg_left hnx hL0))
  linarith [hp0 ((S^(N+1)) x)]

#print axioms positiveCompact_powers_uniform_bound
#print axioms positiveCompact_powers_vanish_on_strict_subspace

end PositiveHurstFBM
