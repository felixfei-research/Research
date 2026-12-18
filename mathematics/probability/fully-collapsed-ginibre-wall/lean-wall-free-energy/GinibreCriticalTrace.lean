import GinibreFiniteLog
import GinibreCircularMean
import Mathlib.Data.Nat.Choose.Bounds

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GinibreWall

noncomputable def diskSeriesTerm (u : ℝ) (m : ℕ) : ℝ :=
  (2*u^2)^m / ((m.factorial:ℝ)*((m+1).factorial:ℝ))

/-- Actual finite Eq.(5) coefficients are bounded by the infinite disk
series coefficient-by-coefficient, including the critical scale. -/
theorem trace_exp_gram_le_finite_disk_series (n : ℕ) (hn : 0 < n) (u : ℝ) :
    (Matrix.trace ((poly n (coeff u)).conjTranspose * poly n (coeff u))).re / (n:ℝ) ≤
      ∑ m ∈ Finset.range n, diskSeriesTerm u m := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [eq5_choose, Finset.sum_div]
  apply Finset.sum_le_sum
  intro m hm
  have hchoose := Nat.choose_le_pow_div (α := ℝ) (m+1) n
  have hfac : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hfac' : ((m+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  push_cast at *
  calc
    _ ≤ (u^(2*m)/(m.factorial:ℝ)^2) * (2/(n:ℝ))^m *
      ((m.factorial:ℝ)*((n:ℝ)^(m+1)/((m+1).factorial:ℝ)))/(n:ℝ) := by
      gcongr
      all_goals first | exact hchoose | (rw [pow_mul]; positivity)
    _ = _ := by
      unfold diskSeriesTerm
      rw [div_pow,pow_succ,mul_pow,← pow_mul]
      field_simp
      ring


theorem radialMoment_even (k : ℕ) : radialMoment (2*k) = 2^k / (k+1:ℕ) := by
  unfold radialMoment
  have he (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      Real.sqrt (2*t)^(2*k) = 2^k * t^k := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [pow_mul,Real.sq_sqrt (by have := ht.1; positivity),mul_pow]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,integral_pow]
  cases k <;> simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem pairWord_displacement {m : ℕ} (k l : Fin m) :
    displacement (pairWord k l) = (l.val:ℤ)- k.val := by
  have hd (b : Bool) (j : ℕ) : displacement (List.replicate j b) = (j:ℤ) * step b := by
    induction j with
    | zero => simp [displacement]
    | succ j ih => cases b <;> simp [List.replicate_succ,displacement,step,ih] <;> ring
  rw [pairWord,displacement_append,hd,hd]
  simp [step]
  ring

theorem diskMean_scalarTay_sq (m : ℕ) (u : ℝ) :
    diskMean (fun t θ => star (scalarTay m u (diskSymbol t θ)) *
      scalarTay m u (diskSymbol t θ)) =
      ((∑ k ∈ Finset.range m, diskSeriesTerm u k : ℝ):ℂ) := by
  have he (t θ : ℝ) : star (scalarTay m u (diskSymbol t θ)) * scalarTay m u (diskSymbol t θ) =
      ∑ k : Fin m, ∑ l : Fin m, (star (coeff u k.val)*coeff u l.val) * diskWord (pairWord k l) t θ := by
    unfold scalarTay
    simp_rw [star_sum,StarMul.star_mul,star_pow,Finset.sum_mul,Finset.mul_sum,pairWord_disk]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  have hc (k l : Fin m) : Continuous (Function.uncurry (diskWord (pairWord k l))) := by
    unfold Function.uncurry diskWord; fun_prop
  have hf : (fun t θ => star (scalarTay m u (diskSymbol t θ)) *
      scalarTay m u (diskSymbol t θ)) =
      (fun t θ => ∑ J : Fin m × Fin m,
        (star (coeff u J.1.val)*coeff u J.2.val) * diskWord (pairWord J.1 J.2) t θ) := by
    funext t θ
    rw [Fintype.sum_prod_type]
    exact he t θ
  rw [hf,diskMean_wordLinear]
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (diskSeriesTerm u), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [moment,pairWord_displacement,sub_self,if_pos rfl]
    have hlen : (pairWord k k).length = 2*k.val := by simp [pairWord,two_mul]
    rw [hlen,radialMoment_even]
    have hsq : star (coeff u k.val)*coeff u k.val = (Complex.normSq (coeff u k.val):ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    rw [hsq,coeff_normSq]
    push_cast
    unfold diskSeriesTerm
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_pow,← pow_mul]
    field_simp
  · intro l _ hl
    rw [moment,pairWord_displacement,if_neg,mul_zero]
    intro heq
    change (l.val : ℤ) - (k.val : ℤ) = 0 at heq
    exact hl (Fin.ext (by omega))
  · simp


noncomputable def diskExpMoment (u : ℝ) : ℂ :=
  diskMean (fun t θ => star (Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)) *
      Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ))

theorem diskExpMoment_limit (u : ℝ) :
    Tendsto (fun m : ℕ => ((∑ k ∈ Finset.range m, diskSeriesTerm u k : ℝ):ℂ)) atTop
      (𝓝 (diskExpMoment u)) := by
  simp_rw [← diskMean_scalarTay_sq]
  let T : ℕ → ℝ → ℝ → ℂ := fun m t θ => star (scalarTay m u (diskSymbol t θ)) *
      scalarTay m u (diskSymbol t θ)
  let F : ℝ → ℝ → ℂ := fun t θ => star (Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)) *
      Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)
  have hc (m : ℕ) : Continuous (Function.uncurry (T m)) := by
    have h : Continuous (Function.uncurry (fun t θ => scalarTay m u (diskSymbol t θ))) := by
      unfold Function.uncurry scalarTay
      apply continuous_finset_sum
      intro k _
      unfold diskSymbol
      fun_prop
    exact (continuous_star.comp h).mul h
  have hf : Continuous (Function.uncurry F) := by unfold F Function.uncurry diskSymbol; fun_prop
  have he : Tendsto (fun m => (2*Real.exp (|u| *Real.sqrt 2)) *
      scalarTaylorTail (|u| *Real.sqrt 2) m) atTop (𝓝 0) := by
    simpa using (scalarTaylorTail_tendsto (|u| *Real.sqrt 2) (by positivity)).const_mul
      (2*Real.exp (|u| *Real.sqrt 2))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun m => norm_nonneg _)) _ he
  apply Eventually.of_forall
  intro m
  change ‖diskMean (T m) - diskMean F‖ ≤ _
  rw [norm_sub_rev, ← diskMean_sub hf (hc m)]
  apply diskMean_norm_le
  intro t ht θ hθ
  exact scalarGram_integrand_approx m u |u| _ le_rfl (diskSymbol_norm t θ ht.1.le ht.2)

/-- The true finite-N trace is dominated by the true scalar disk
exponential moment for every u, not merely asymptotically. -/
theorem trace_exp_gram_le_disk_exp (n : ℕ) (hn : 0 < n) (u : ℝ) :
    (Matrix.trace ((poly n (coeff u)).conjTranspose * poly n (coeff u))).re / (n:ℝ) ≤
      (diskExpMoment u).re := by
  refine (trace_exp_gram_le_finite_disk_series n hn u).trans ?_
  have hlim := (Complex.continuous_re.tendsto _).comp (diskExpMoment_limit u)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  simp only [Function.comp_apply,Complex.ofReal_re]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun k _ _ => by
    unfold diskSeriesTerm; positivity)

#print axioms trace_exp_gram_le_disk_exp
end GinibreWall
