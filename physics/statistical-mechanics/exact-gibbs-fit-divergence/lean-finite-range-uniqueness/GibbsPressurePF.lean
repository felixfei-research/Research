import GibbsTransferPressure
open scoped BigOperators
open Set Filter
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V]
variable (s t : E → V) (f : E → ℝ)
theorem rootZ_weight_compare (g h : V → ℝ) (hh : ∀ i, g i ≤ h i)
    (n : ℕ) (i : V) : rootZ s t f g n i ≤ rootZ s t f h n i := by
  classical
  unfold rootZ
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : rootedEdges s t i w
  · simp only [hw,if_true]
    exact mul_le_mul_of_nonneg_left (hh _) (Real.exp_pos _).le
  · simp [hw]
theorem rootZ_constant (a : ℝ) (n : ℕ) (i : V) :
    rootZ s t f (fun _ => a) n i = a * rootZ s t f (fun _=>1) n i := by
  classical
  unfold rootZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : rootedEdges s t i w <;> simp [hw,mul_comm]
theorem actual_path_pressure_is_log_transfer_eigenvalue (hs : Function.Surjective s)
    (q : E → ℝ) (hq : Flow s t q)
    (l : ℝ) (hl : 0 < l) (g : V → ℝ)
    (hg : ∀ i, 0 < g i) (he : ∀ i, matApply (transfer s t f) g i = l*g i) :
    pressure s t hs q hq f = Real.log l := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty g
  let M := Finset.univ.sup' Finset.univ_nonempty g
  let S : ℝ := ∑ i, g i
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ => hg i)
  have hmle (i : V) : m ≤ g i := Finset.inf'_le _ (Finset.mem_univ i)
  have hMle (i : V) : g i ≤ M := Finset.le_sup' g (Finset.mem_univ i)
  let i₀ : V := Classical.choice inferInstance
  have hM : 0 < M := (hg i₀).trans_le (hMle i₀)
  have hS : 0 < S := (hg i₀).trans_le
    (Finset.single_le_sum (f:=g) (fun i _ => (hg i).le) (Finset.mem_univ i₀))
  let Z (n : ℕ) := ∑ w : Path s t n, Real.exp (-(∑ j, f (w.val j)))
  have hlog (n : ℕ) (hn : n ≠ 0) :
      (n:ℝ)*Real.log l + Real.log (S/M) ≤ Real.log (Z n) ∧
      Real.log (Z n) ≤ (n:ℝ)*Real.log l + Real.log (S/m) := by
    have h₁ : m * Z n ≤ l^n * S := by
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
        rootZ_weight_compare s t f (fun _ => m) g hmle n i)
      simp_rw [rootZ_constant s t f m,rootZ_eigen s t f g l he,← Finset.mul_sum] at hh
      cases n with
      | zero => contradiction
      | succ n =>
        change m * Z (n+1) ≤ _
        rw [rootZ_total_partition s t f n] at hh
        exact hh
    have h₂ : l^n * S ≤ M * Z n := by
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
        rootZ_weight_compare s t f g (fun _ => M) hMle n i)
      simp_rw [rootZ_constant s t f M,rootZ_eigen s t f g l he,← Finset.mul_sum] at hh
      cases n with
      | zero => contradiction
      | succ n =>
        change _ ≤ M * Z (n+1)
        rw [rootZ_total_partition s t f n] at hh
        exact hh
    have hz : 0 < Z n := path_sum_pos s t f hs q hq n
    have hp : 0 < l^n := pow_pos hl _
    have hlower : l^n * (S/M) ≤ Z n := by
      apply (mul_le_mul_iff_of_pos_right hM).mp
      rw [mul_assoc,div_mul_cancel₀ _ hM.ne',mul_comm (Z n)]
      exact h₂
    have hupper : Z n ≤ l^n * (S/m) := by
      apply (mul_le_mul_iff_of_pos_right hm).mp
      rw [mul_assoc,div_mul_cancel₀ _ hm.ne',mul_comm (Z n)]
      exact h₁
    constructor
    · have hh := Real.log_le_log (mul_pos hp (div_pos hS hM)) hlower
      rwa [Real.log_mul hp.ne' (div_pos hS hM).ne',Real.log_pow] at hh
    · have hh := Real.log_le_log hz hupper
      rwa [Real.log_mul hp.ne' (div_pos hS hm).ne',Real.log_pow] at hh
  have hc (b : ℝ) : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := pressure_tendsto s t hs q hq f
  have hl₁ : Real.log l+0 ≤ pressure s t hs q hq f := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add (hc (Real.log (S/M)))) ht
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (le_div_iff₀ hnp).2
    rw [add_mul,div_mul_cancel₀ _ hnp.ne',mul_comm (Real.log l)]
    exact (hlog n hn).1
  have hl₂ : pressure s t hs q hq f ≤ Real.log l+0 := by
    apply le_of_tendsto_of_tendsto ht (tendsto_const_nhds.add (hc (Real.log (S/m))))
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (div_le_iff₀ hnp).2
    rw [add_mul,div_mul_cancel₀ _ hnp.ne',mul_comm (Real.log l)]
    exact (hlog n hn).2
  linarith
end GibbsFit
