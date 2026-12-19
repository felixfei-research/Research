import CaflischScalarRatesShell
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CaflischScalar

noncomputable def shellRadius (R₀ : ℝ) (n : ℕ) := R₀*(32:ℝ)^n

lemma radii_separate {R₀ : ℝ} (hR₀ : 0<R₀) {n k : ℕ} (h : n<k) :
    4*shellRadius R₀ n < shellRadius R₀ k/4 := by
  have hk : (32:ℝ)^(n+1)≤(32:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hk
  have h := mul_le_mul_of_nonneg_left hk hR₀.le
  have hpos : 0<R₀*(32:ℝ)^n := by positivity
  unfold shellRadius
  nlinarith only [h,hpos]

lemma first_shell_le {R₀ : ℝ} (hR₀ : 0<R₀) (n : ℕ) :
    R₀ ≤ shellRadius R₀ n := le_mul_of_one_le_right hR₀.le (one_le_pow₀ (by norm_num))

theorem available_logarithmic_shells {R₀ κ T : ℝ} (hR₀ : 0<R₀) (hκ : 0<κ) (hT : 0<T)
    (hLarge : 4*|Real.log (κ/R₀)|≤Real.log T) :
    ∃ N : ℕ, Real.log T/(4*Real.log 32)≤(N:ℝ) ∧
      ∀ n∈Finset.range N, shellRadius R₀ n≤κ*Real.sqrt T := by
  let L := Real.log 32
  let x := Real.log ((κ*Real.sqrt T)/R₀)/L
  have hL : 0<L := Real.log_pos (by norm_num)
  have hn := neg_abs_le (Real.log (κ/R₀))
  have hRoot : 0<Real.sqrt T := Real.sqrt_pos.2 hT
  have hx : x = (Real.log (κ/R₀)+Real.log T/2)/L := by
    dsimp [x]
    rw [show κ*Real.sqrt T/R₀=(κ/R₀)*Real.sqrt T by ring,
      Real.log_mul (div_ne_zero hκ.ne' hR₀.ne') hRoot.ne',Real.log_sqrt hT.le]
  have hx0 : 0≤x := by rw [hx]; exact div_nonneg (by linarith [abs_nonneg (Real.log (κ/R₀))]) hL.le
  let N := ⌊x⌋₊+1
  have hNx : x<(N:ℝ) := by simpa [N] using Nat.lt_floor_add_one x
  refine ⟨N,le_of_lt ((show Real.log T/(4*Real.log 32)≤x from ?_).trans_lt hNx),?_⟩
  · rw [hx,show 4*Real.log 32=4*L by rfl,div_mul_eq_div_div,div_le_div_iff_of_pos_right hL]
    linarith
  · intro n hn'
    have h₁ : n≤⌊x⌋₊ := by have hh := Finset.mem_range.mp hn'; dsimp [N] at hh; omega
    have h₂ : (n:ℝ)≤x := (by exact_mod_cast h₁ : (n:ℝ)≤(⌊x⌋₊:ℝ)).trans (Nat.floor_le hx0)
    have h₃ := (le_div_iff₀ hL).mp h₂
    have h₄ : (32:ℝ)^n≤κ*Real.sqrt T/R₀ := by
      apply Real.log_le_log_iff (by positivity) (by positivity) |>.mp
      rw [Real.log_pow]
      simpa [L,mul_comm] using h₃
    simpa [shellRadius,mul_comm] using (le_div_iff₀ hR₀).mp h₄

theorem union_disjoint_shell_energy {d : ℕ} (J : ℕ→Finset (Lattice d))
    (E : Lattice d→ℝ) (hE : ∀ j,0≤E j)
    (hDis : ∀ n k, n≠k → Disjoint (J n) (J k))
    (N : ℕ) {c : ℝ} (hc : ∀ n∈Finset.range N, c≤∑ j∈J n, E j) :
    (N:ℝ)*c≤∑ j∈(Finset.range N).biUnion J,E j := by
  have h : ((Finset.range N).toSet).PairwiseDisjoint J := fun n _ k _ hne=>hDis n k hne
  rw [Finset.sum_biUnion h]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hc

end CaflischScalar
