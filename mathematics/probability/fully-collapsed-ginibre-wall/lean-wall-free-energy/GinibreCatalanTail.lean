import GinibreCriticalTrace
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Finset MeasureTheory Filter Set
open scoped BigOperators Topology

namespace GinibreWall

noncomputable def catalanScaled (n : ℕ) : ℝ := (catalan n:ℝ) / 4^n

theorem catalanScaled_nonneg (n : ℕ) : 0 ≤ catalanScaled n := by unfold catalanScaled; positivity

theorem catalanScaled_rec (n : ℕ) :
    catalanScaled (n+1) = (1/4:ℝ) * ∑ ij ∈ antidiagonal n,
      catalanScaled ij.1 * catalanScaled ij.2 := by
  unfold catalanScaled
  rw [catalan_succ', Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := mem_antidiagonal.mp hij
  push_cast
  rw [div_mul_div_comm, ← pow_add, he, pow_succ]
  field_simp

theorem catalanScaled_partial_bound (n : ℕ) : (∑ k ∈ range n, catalanScaled k) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P := fun ij : ℕ × ℕ => catalanScaled ij.1*catalanScaled ij.2
    let S := (range n).biUnion antidiagonal
    have hdis (i : ℕ) (_ : i ∈ range n) (j : ℕ) (_ : j ∈ range n) (h : i ≠ j) :
        Disjoint (antidiagonal i) (antidiagonal j) := by
      rw [Finset.disjoint_left]
      intro ij hi hj
      exact h ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
    have hS : S ⊆ (range n) ×ˢ (range n) := by
      intro ij h
      have hh : ij ∈ (range n).biUnion antidiagonal := h
      obtain ⟨k,hk,he⟩ := mem_biUnion.mp hh
      have hk' := mem_range.mp hk
      have he' := mem_antidiagonal.mp he
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    have hB : (∑ ij ∈ S, P ij) ≤ (∑ k ∈ range n, catalanScaled k)^2 := by
      refine (sum_le_sum_of_subset_of_nonneg hS (fun ij _ _ => mul_nonneg
        (catalanScaled_nonneg _) (catalanScaled_nonneg _))).trans_eq ?_
      rw [sum_product]
      simp only [P,sq,Finset.sum_mul,Finset.mul_sum]
      simp only [mul_comm]
    rw [sum_range_succ',show catalanScaled 0 = 1 by simp [catalanScaled]]
    simp_rw [catalanScaled_rec]
    rw [← mul_sum]
    have hE : (∑ i ∈ range n, ∑ ij ∈ antidiagonal i, catalanScaled ij.1*catalanScaled ij.2) =
        ∑ ij ∈ S, P ij := by
      unfold S P
      rw [sum_biUnion hdis]
    rw [hE]
    have hN : 0 ≤ ∑ k ∈ range n, catalanScaled k := sum_nonneg (fun i _ => catalanScaled_nonneg i)
    have hB' := hB.trans (show (∑ k ∈ range n, catalanScaled k)^2 ≤ (2:ℝ)^2 by gcongr)
    linarith

theorem catalanScaled_summable : Summable catalanScaled :=
  summable_of_sum_range_le catalanScaled_nonneg catalanScaled_partial_bound


noncomputable def criticalTerm (k : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(2*Real.sqrt 2*u)) * diskSeriesTerm u k

theorem criticalTerm_nonneg (k : ℕ) (u : ℝ) : 0 ≤ criticalTerm k u := by
  unfold criticalTerm diskSeriesTerm
  rw [mul_pow]
  positivity

theorem criticalTerm_integral (k : ℕ) :
    (∫ u in Ioi 0, criticalTerm k u) = (2*Real.sqrt 2)⁻¹ * catalanScaled k := by
  let r : ℝ := 2*Real.sqrt 2
  have hr : 0 < r := by positivity
  have hf (u : ℝ) : criticalTerm k u =
      (2^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))) *
        (u^(2*k) * Real.exp (-(r*u))) := by
    unfold criticalTerm diskSeriesTerm
    rw [mul_pow, pow_mul]
    ring
  simp_rw [hf]
  rw [integral_const_mul]
  have hk := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2*k+1:ℕ)) (r := r)
    (by exact_mod_cast (show 0 < 2*k+1 by omega)) hr
  have he : ((2*k+1:ℕ):ℝ) - 1 = ((2*k:ℕ):ℝ) := by push_cast; ring
  rw [he] at hk
  simp only [Real.rpow_natCast] at hk
  rw [hk,Nat.cast_succ,Real.Gamma_nat_eq_factorial,pow_succ,one_div]
  have hr2 : r^2 = 8 := by dsimp [r]; rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rw [pow_mul,inv_pow,hr2]
  unfold catalanScaled
  have hcat : (catalan k:ℝ) = ((2*k).factorial:ℝ)/((k.factorial:ℝ)*((k+1).factorial:ℝ)) := by
    have e := succ_mul_catalan_eq_centralBinom k
    unfold Nat.centralBinom at e
    have hs : (2*k)-k = k := by omega
    have hj := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
    rw [hs,← e] at hj
    rw [Nat.factorial_succ]
    push_cast
    apply (eq_div_iff (by positivity)).2
    exact_mod_cast (by nlinarith [hj] : catalan k * (k.factorial * ((k+1)*k.factorial)) = (2*k).factorial)
  rw [hcat]
  have hh : (2:ℝ)^k * (8:ℝ)⁻¹^k = (4:ℝ)⁻¹^k := by rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, ← mul_assoc]
  calc
    _ = ((2:ℝ)^k*(8:ℝ)⁻¹^k) * ((2*k).factorial:ℝ) / ((k.factorial:ℝ)*((k+1).factorial:ℝ)) * r⁻¹ := by ring
    _ = _ := by rw [hh,inv_pow]; ring

private theorem catalan_positive (k : ℕ) : 0 < catalan k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [catalan_succ]
    apply lt_of_lt_of_le (show 0 < catalan (0:Fin (k+1)) * catalan (k-(0:Fin (k+1))) by simpa using ih)
    exact Finset.single_le_sum (f := fun i : Fin (k+1) => catalan i * catalan (k-i.val))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (0:Fin (k+1)))

theorem criticalTerm_integrable (k : ℕ) : IntegrableOn (criticalTerm k) (Ioi 0) := by
  by_contra h
  have he := criticalTerm_integral k
  rw [integral_undef h] at he
  have hC : 0 < catalan k := catalan_positive k
  exact (ne_of_gt (by unfold catalanScaled; positivity : 0 < (2*Real.sqrt 2)⁻¹ * catalanScaled k)) he.symm

theorem criticalSeries_integrable :
    IntegrableOn (fun u : ℝ => ∑' k : ℕ, criticalTerm k u) (Ioi 0) := by
  have hs : Summable (fun k => ∫ u in Ioi 0, criticalTerm k u) := by
    simp_rw [criticalTerm_integral]
    exact catalanScaled_summable.mul_left _
  have hmeas (k : ℕ) : Measurable (criticalTerm k) := by unfold criticalTerm diskSeriesTerm; fun_prop
  have hSn (u : ℝ) : HasSum (fun k => diskSeriesTerm u k) (diskExpMoment u).re := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold diskSeriesTerm; positivity)]
    simpa only [Function.comp_apply,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (diskExpMoment_limit u)
  have hS (u : ℝ) : Summable (fun k => criticalTerm k u) :=
    (hSn u).summable.mul_left _
  constructor
  · apply Measurable.aestronglyMeasurable
    apply measurable_of_tendsto_metrizable (f := fun n u => ∑ k ∈ Finset.range n, criticalTerm k u)
    · intro n
      exact Finset.measurable_sum _ (fun k _ => hmeas k)
    · exact tendsto_pi_nhds.mpr (fun u => (hS u).hasSum.tendsto_sum_nat)
  · apply hasFiniteIntegral_iff_enorm.mpr
    have he (u : ℝ) : ‖∑' k, criticalTerm k u‖ₑ =
        ∑' k, ENNReal.ofReal (criticalTerm k u) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg (fun k => criticalTerm_nonneg k u))]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => criticalTerm_nonneg k u) (hS u)
    simp_rw [he, lintegral_tsum (fun k => (hmeas k).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (criticalTerm_integrable _) (Eventually.of_forall (criticalTerm_nonneg _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (criticalTerm_nonneg k)) hs]
    exact ENNReal.ofReal_lt_top

#print axioms criticalTerm_integral
#print axioms criticalSeries_integrable
end GinibreWall
