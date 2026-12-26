import ChasmanActualBendingAngular
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxHeartbeats 1200000
namespace ChasmanFreePlate
noncomputable section
open Filter
open scoped BigOperators Topology

def actualAlternating (a : ℕ→ℝ) : ℝ := ∑' n, (-1:ℝ)^n*a n

lemma actual_alternating_pair_identity {a : ℕ→ℝ} (h : Summable a) :
    actualAlternating a = ∑' j, (a (2*j)-a (2*j+1)) := by
  have he : Summable (fun j:ℕ=>a (2*j)) := h.comp_injective (by intro i j E; change 2*i=2*j at E; omega)
  have ho : Summable (fun j:ℕ=>a (2*j+1)) := h.comp_injective (by intro i j E; change 2*i+1=2*j+1 at E; omega)
  have he' : Summable (fun j:ℕ=>(-1:ℝ)^(2*j)*a (2*j)) := by
    simpa [pow_mul] using he
  have ho' : Summable (fun j:ℕ=>(-1:ℝ)^(2*j+1)*a (2*j+1)) := by
    simpa [pow_add,pow_mul] using ho.neg
  unfold actualAlternating
  rw [← tsum_even_add_odd he' ho']
  simp only [pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one,neg_one_mul,tsum_neg]
  exact (he.tsum_sub ho).symm

lemma actual_alternating_nonneg {a : ℕ→ℝ} (h : Summable a)
    (hm : ∀ n,a (n+1)≤a n) : 0≤actualAlternating a := by
  rw [actual_alternating_pair_identity h]
  exact tsum_nonneg (fun n => sub_nonneg.mpr (hm (2*n)))

theorem actual_alternating_bounds {a : ℕ→ℝ} (h : Summable a)
    (ha : ∀ n,0≤a n) (hm : ∀ n,a (n+1)≤a n) :
    a 0-a 1≤actualAlternating a ∧ actualAlternating a≤a 0 ∧
      (a 3<a 2→0<actualAlternating a) := by
  have he : Summable (fun j:ℕ=>a (2*j)) := h.comp_injective (by intro i j E; change 2*i=2*j at E; omega)
  have ho : Summable (fun j:ℕ=>a (2*j+1)) := h.comp_injective (by intro i j E; change 2*i+1=2*j+1 at E; omega)
  have hp : Summable (fun j:ℕ=>a (2*j)-a (2*j+1)) := he.sub ho
  have hn : ∀ j:ℕ, 0≤a (2*j)-a (2*j+1) := fun j=>sub_nonneg.mpr (hm (2*j))
  have hs : Summable (fun j:ℕ=>(-1:ℝ)^j*a j) :=
    h.of_norm_bounded (fun j=>by rw [Real.norm_eq_abs,abs_mul,abs_pow];simp [abs_of_nonneg (ha j)])
  have hshift : Summable (fun j:ℕ=>a (j+1)) := h.comp_injective (by intro i j E; change i+1=j+1 at E; omega)
  have htail : 0≤actualAlternating (fun j=>a (j+1)) :=
    actual_alternating_nonneg hshift (fun j=>by simpa [Nat.add_assoc] using hm (j+1))
  have hdecomp : actualAlternating a = a 0-actualAlternating (fun j=>a (j+1)) := by
    unfold actualAlternating
    rw [hs.tsum_eq_zero_add]
    simp only [pow_zero,one_mul,pow_add,pow_one,mul_neg, mul_one,neg_mul,tsum_neg,sub_eq_add_neg]
  refine ⟨?_,?_,?_⟩
  · rw [actual_alternating_pair_identity h]
    simpa using hp.sum_le_tsum ({0}:Finset ℕ) (fun j hj=>hn j)
  · linarith
  · intro hstrict
    rw [actual_alternating_pair_identity h]
    exact hp.tsum_pos hn 1 (by norm_num; linarith)

/-- Normalized classical Bessel absolute series coefficients after factoring
the positive leading (x/2)^beta/Gamma(beta+1), with z=x^2. -/
def actualBesselTerm (β z : ℝ) : ℕ→ℝ
| 0 => 1
| n+1 => actualBesselTerm β z n*z/(4*((n:ℝ)+1)*((n:ℝ)+β+1))

lemma actual_bessel_term_positive {β z : ℝ} (hβ : 0≤β) (hz : 0<z) :
    ∀ n,0<actualBesselTerm β z n := by
  intro n
  induction n with
  | zero => simp [actualBesselTerm]
  | succ n h =>
    rw [actualBesselTerm]
    positivity

lemma actual_bessel_term_mono {β z : ℝ} (hβ : 0≤β) (hz : 0<z)
    (hbound : z≤4*(β+1)) (n:ℕ) :
    actualBesselTerm β z (n+1)≤actualBesselTerm β z n := by
  have hn : 0≤(n:ℝ):=by positivity
  have hd : 0<4*((n:ℝ)+1)*((n:ℝ)+β+1):=by positivity
  have hprod : 4*(β+1)≤4*((n:ℝ)+1)*((n:ℝ)+β+1):=by
    nlinarith [mul_nonneg hn (show 0≤(n:ℝ)+β+2 by linarith)]
  rw [actualBesselTerm]
  exact (div_le_iff₀ hd).2 (mul_le_mul_of_nonneg_left (hbound.trans hprod) (actual_bessel_term_positive hβ hz n).le)

lemma actual_bessel_term_half {β z : ℝ} (hβ : 0≤β) (hz : 0<z)
    (hbound : z≤4*(β+1)) (n:ℕ) :
    actualBesselTerm β z (n+2)≤actualBesselTerm β z (n+1)/2 := by
  have hn : 0≤(n:ℝ):=by positivity
  have hnp : 1≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hd : 0<4*(((n+1:ℕ):ℝ)+1)*(((n+1:ℕ):ℝ)+β+1):=by positivity
  have hprod : 2*z ≤4*(((n+1:ℕ):ℝ)+1)*(((n+1:ℕ):ℝ)+β+1):=by
    push_cast
    nlinarith [mul_nonneg hn (show 0≤(n:ℝ)+β+4 by linarith)]
  rw [show n+2=(n+1)+1 by omega,actualBesselTerm]
  apply (div_le_iff₀ hd).2
  have h := mul_le_mul_of_nonneg_left hprod (actual_bessel_term_positive hβ hz (n+1)).le
  linarith only [h]

theorem actual_bessel_term_summable {β z : ℝ} (hβ : 0≤β) (hz : 0<z)
    (hbound : z≤4*(β+1)) :
    Summable (actualBesselTerm β z) := by
  have hgeo : ∀ n:ℕ, actualBesselTerm β z (n+1) ≤ actualBesselTerm β z 1*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+1=n+2 by omega]
      calc
        _ ≤ actualBesselTerm β z (n+1)/2 := actual_bessel_term_half hβ hz hbound n
        _ ≤ _ := by rw [pow_succ]; linarith only [ih]
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm_bounded (g:=fun n:ℕ=>actualBesselTerm β z 1*(1/2:ℝ)^n)
    ((summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left _)
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_bessel_term_positive hβ hz (n+1)).le]
  exact hgeo n

/-- The radial Neumann root exclusion in the paper: every z>0 through
4(beta+1) gives a strictly positive normalized J_beta value, including
the edge where its first two terms cancel exactly. -/
theorem actual_normalized_bessel_positive {β z : ℝ} (hβ : 0≤β) (hz : 0<z)
    (hbound : z≤4*(β+1)) :
    0<actualAlternating (actualBesselTerm β z) := by
  have h := actual_alternating_bounds (actual_bessel_term_summable hβ hz hbound)
    (fun n=>(actual_bessel_term_positive hβ hz n).le) (actual_bessel_term_mono hβ hz hbound)
  apply h.2.2
  have hs := actual_bessel_term_half hβ hz hbound 1
  have hp := actual_bessel_term_positive hβ hz 2
  change actualBesselTerm β z 3≤actualBesselTerm β z 2/2 at hs
  linarith

theorem actual_normalized_bessel_bounds {β z : ℝ} (hβ : 0≤β) (hz : 0<z)
    (hbound : z≤4*(β+1)) :
    1-z/(4*(β+1))≤actualAlternating (actualBesselTerm β z) ∧
      actualAlternating (actualBesselTerm β z)≤1 := by
  have h := actual_alternating_bounds (actual_bessel_term_summable hβ hz hbound)
    (fun n=>(actual_bessel_term_positive hβ hz n).le) (actual_bessel_term_mono hβ hz hbound)
  constructor
  · simpa [actualBesselTerm] using h.1
  · simpa [actualBesselTerm] using h.2.1

theorem actual_radial_neumann_root_large {d : ℕ} (hd : 2≤d) {k : ℝ} (hk:0<k)
    (hzero : actualAlternating (actualBesselTerm ((d:ℝ)/2) (k^2))=0) :
    2*((d:ℝ)+2)<k^2 := by
  by_contra! H
  have hp:=actual_normalized_bessel_positive (show 0≤(d:ℝ)/2 by positivity)
    (sq_pos_of_pos hk) (show k^2≤4*((d:ℝ)/2+1) by linarith)
  linarith

#print axioms actual_alternating_pair_identity
#print axioms actual_alternating_bounds
#print axioms actual_bessel_term_summable
#print axioms actual_normalized_bessel_positive
#print axioms actual_normalized_bessel_bounds
#print axioms actual_radial_neumann_root_large
end
end ChasmanFreePlate
