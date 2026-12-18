import FA1FFrontPowerBound
import Mathlib.Analysis.Normed.Algebra.Exponential
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

lemma matrixGenerator_bound (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ u,|f u|≤C) (x : FiniteState N) :
    |matrixGenerator N q f x|≤2*C*(N+1:ℝ) :=
  frontGenerator_bound N q (f ∘ restrictState N) hq hQ hC (fun _=>hf _) (extendState N x)

/-- Uniform small-time Taylor majorant, even for powers whose support reaches the far end.
The finite core agrees exactly until the truncation appears; after that, the total
finite rate is no larger than the cylinder's naive growing-prefix bound. -/
lemma matrixGenerator_iterate_factorial_bound (m N k : ℕ) (q : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C)
    (hm : prefixObservable m f) (u : FiniteState N) :
    |(matrixGenerator N q)^[k] (f ∘ extendState N) u| ≤ C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Function.comp_apply,pow_zero,Nat.add_zero,mul_one]
    rw [mul_div_cancel_right₀ _ (by positivity : (m.factorial:ℝ)≠0)]
    exact hf _
  | succ k ih =>
    by_cases HN : m+(k+1)≤N
    · rw [← restrict_extend N u,matrixGenerator_iterate_exact m N (k+1) HN q f hm]
      exact cylinderPower_factorial_bound q m (k+1) f hq hQ hC hf _
    · rw [Function.iterate_succ_apply']
      let K := C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ)
      have hK : 0≤K := by unfold K; positivity
      have HN' : N≤m+k := by omega
      have H := matrixGenerator_bound N q ((matrixGenerator N q)^[k] (f ∘ extendState N)) hq hQ hK ih u
      apply H.trans
      have H' : (N+1:ℝ)≤(m+k+1:ℕ) := by exact_mod_cast Nat.succ_le_succ HN'
      apply (mul_le_mul_of_nonneg_left H' (by positivity : 0≤2*K)).trans_eq
      unfold K
      simp only [Nat.add_succ,Nat.factorial_succ,pow_succ]
      push_cast
      ring

def frontCoefficientMajorant (m : ℕ) (C t : ℝ) (k : ℕ) : ℝ :=
  C*(2*|t|)^k*((m+k).factorial:ℝ)/((m.factorial:ℝ)*(k.factorial:ℝ))

lemma frontCoefficientMajorant_nonneg (m : ℕ) {C t : ℝ} (hC : 0≤C) (k : ℕ) :
    0≤frontCoefficientMajorant m C t k := by unfold frontCoefficientMajorant; positivity

lemma frontMajorant_ratio_identity (m : ℕ) (C t : ℝ) (k : ℕ) :
    frontCoefficientMajorant m C t (k+1) =
      (2*|t| *((m+k+1:ℕ):ℝ)/(k+1:ℝ))*frontCoefficientMajorant m C t k := by
  unfold frontCoefficientMajorant
  simp only [Nat.add_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

lemma frontMajorant_summable (m : ℕ) {C t : ℝ} (hC : 0≤C) (ht : |t|<1/2) :
    Summable (frontCoefficientMajorant m C t) := by
  let r := (1+2*|t|)/2
  have hr : r<1 := by dsimp [r]; linarith
  have H : Tendsto (fun k : ℕ=>2*|t| *((m+k+1:ℕ):ℝ)/(k+1:ℝ)) atTop (𝓝 (2*|t|)) := by
    have T := tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have L := ((T.const_mul (m:ℝ)).const_add 1).const_mul (2*|t|)
    apply (by simpa using L : Tendsto (fun k : ℕ=>
      (2*|t|)*(1+(m:ℝ)*((k+1:ℕ):ℝ)⁻¹)) atTop (𝓝 (2*|t|))).congr
    intro k
    push_cast
    field_simp
    ring
  have hr' : 2*|t|<r := by dsimp [r]; linarith
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [H.eventually (gt_mem_nhds hr')] with k hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (frontCoefficientMajorant_nonneg m hC _),
    abs_of_nonneg (frontCoefficientMajorant_nonneg m hC _),frontMajorant_ratio_identity]
  exact mul_le_mul_of_nonneg_right hk.le (frontCoefficientMajorant_nonneg m hC _)

end FA1FFront
