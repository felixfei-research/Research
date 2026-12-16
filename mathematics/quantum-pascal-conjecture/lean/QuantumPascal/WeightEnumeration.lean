import QuantumPascal.Binomial
import Mathlib.Algebra.Order.Antidiag.Pi

namespace QuantumPascal
namespace Weights

open Finset LaurentPolynomial

def weight (b a : ℕ) (m : Fin (b+1) → ℕ) : ℤ :=
  2*(∑ i : Fin (b+1), (i.val : ℤ) * (m i : ℤ)) - (b:ℤ)*a

noncomputable def generating (a b : ℕ) : Laurent :=
  ∑ m ∈ finAntidiagonal (b+1) a, T (weight b a m)

private lemma total_snoc {n : ℕ} (m : Fin n → ℕ) (k : ℕ) :
    ∑ i, (Fin.snoc m k : Fin (n+1) → ℕ) i = (∑ i, m i) + k := by
  simp [Fin.sum_univ_castSucc]

private lemma weight_snoc (a b : ℕ) (m : Fin (b+1) → ℕ) (k : ℕ) :
    weight (b+1) a (Fin.snoc m k) =
    2*((∑ i : Fin (b+1), (i.val:ℤ) * (m i : ℤ)) + ((b:ℤ)+1)*k) - ((b:ℤ)+1)*a := by
  unfold weight
  rw [Fin.sum_univ_castSucc]
  simp

private lemma generating_succ (a b : ℕ) :
    generating (a+1) (b+1) = T ((b:ℤ)+1) * generating a (b+1) +
      T (-((a:ℤ)+1)) * generating (a+1) b := by
  classical
  let N := b+1
  let last := Fin.last N
  let A := finAntidiagonal (N+1) (a+1)
  unfold generating
  rw [Finset.mul_sum, Finset.mul_sum]
  change (∑ m ∈ A, T (weight (b+1) (a+1) m)) = _
  rw [← sum_filter_add_sum_filter_not A (fun m => 0 < m last)]
  congr 1
  · symm
    apply sum_bij (fun (m : Fin (N+1) → ℕ) _ => Fin.snoc (Fin.init m) (m last+1))
    · intro m hm
      have ht := mem_finAntidiagonal.mp hm
      rw [Fin.sum_univ_castSucc] at ht
      simp only [A, mem_filter, mem_finAntidiagonal, total_snoc]
      simpa [last, Fin.init, ht, ← add_assoc]
    · intro m hm n hn h
      have e := Fin.snoc_inj.mp h
      have e' : m last = n last := by omega
      rw [← Fin.snoc_init_self m, ← Fin.snoc_init_self n, e.1, e']
    · intro m hm
      obtain ⟨ht,hp⟩ := mem_filter.mp hm
      have ht' := mem_finAntidiagonal.mp ht
      rw [Fin.sum_univ_castSucc] at ht'
      refine ⟨Fin.snoc (Fin.init m) (m last-1), mem_finAntidiagonal.mpr ?_, ?_⟩
      · rw [total_snoc]
        change (∑ i : Fin N, m i.castSucc) + (m last-1) = a
        change _ + m last = a+1 at ht'
        omega
      · simp [last, show m last - 1 + 1 = m last by omega]
    · intro m _
      conv_lhs => rw [← T_add]
      congr 1
      have hm : Fin.snoc (Fin.init m) (m last) = m := Fin.snoc_init_self m
      conv_lhs => arg 2; rw [← hm]
      rw [weight_snoc, weight_snoc]
      push_cast
      ring
  · symm
    apply sum_bij (fun (m : Fin N → ℕ) _ => Fin.snoc m 0)
    · intro m hm
      have ht := mem_finAntidiagonal.mp hm
      simpa only [A, mem_filter, mem_finAntidiagonal, total_snoc, add_zero, last, Fin.snoc_last, lt_self_iff_false, not_false_eq_true, and_true] using ht
    · intro m hm n hn h
      exact (Fin.snoc_inj.mp h).1
    · intro m hm
      obtain ⟨ht,hp⟩ := mem_filter.mp hm
      have hz : m last = 0 := by omega
      refine ⟨Fin.init m, mem_finAntidiagonal.mpr ?_, ?_⟩
      · have h := mem_finAntidiagonal.mp ht
        rwa [Fin.sum_univ_castSucc, show m (Fin.last N) = 0 from hz, add_zero] at h
      · rw [← hz, Fin.snoc_init_self]
    · intro m _
      rw [← T_add]
      congr 1
      rw [weight_snoc]
      unfold weight
      push_cast
      ring

theorem generating_eq_binomRect (a b : ℕ) : generating a b = binomRect a b := by
  induction a generalizing b with
  | zero =>
    have ant : finAntidiagonal (b+1) (0 : ℕ) = {0} := by
      ext m
      simp only [mem_finAntidiagonal, mem_singleton, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_implies]
      exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩
    simp [generating, ant, weight]
  | succ a ih =>
    induction b with
    | zero =>
      have ant : finAntidiagonal 1 (a+1) = {fun _ => a+1} := by
        ext m
        simp only [mem_finAntidiagonal, Fin.sum_univ_one, mem_singleton]
        exact ⟨fun h => funext (fun i => by simpa [Subsingleton.elim i 0] using h),
          fun h => congrFun h 0⟩
      simp [generating, ant, weight]
    | succ b hb =>
      rw [generating_succ, ih, hb, binomRect]

def slice (b a : ℕ) (d : ℤ) :=
  (finAntidiagonal (b+1) a).filter (fun m => weight b a m = d)

theorem coeff_eq_card (a b : ℕ) (d : ℤ) :
    binomRect a b d = ((slice b a d).card : ℤ) := by
  rw [← generating_eq_binomRect]
  unfold generating
  change (∑ m ∈ finAntidiagonal (b+1) a, (T (weight b a m) : ℤ →₀ ℤ)) d = _
  rw [Finsupp.finset_sum_apply]
  simp [T_apply, slice, sum_boole]

end Weights
end QuantumPascal
