import CapPrefactor
open Filter Set MeasureTheory Real
open scoped Topology
noncomputable section
namespace SphericalCap

def cappedCharge (a : ℝ) (n : ℕ) : ℝ :=
  exp (-a*n) * ∏ j ∈ Finset.range n, capBetaMoment n j a

theorem factorialRatio_window (m n : ℕ) (hm : m ≤ n) :
    (∏ k ∈ Finset.range (n-m), (k.factorial:ℝ)/((m+k).factorial:ℝ)) =
    ∏ k ∈ Finset.range m, (k.factorial:ℝ)/((n-(k+1)).factorial:ℝ) := by
  let F (k : ℕ) : ℝ := k.factorial
  have hp (r s : ℕ) : 0 < ∏ k ∈ Finset.range r, F (s+k) :=
    Finset.prod_pos fun _ _ => by unfold F; positivity
  have he : (∏ k ∈ Finset.range m, F (n-(k+1))) =
      ∏ k ∈ Finset.range m, F ((n-m)+k) := by
    rw [← Finset.prod_range_reflect (fun k => F (n-(k+1))) m]
    apply Finset.prod_congr rfl
    intro k hk
    congr 1
    have := Finset.mem_range.mp hk
    omega
  change (∏ k ∈ Finset.range (n-m), F k / F (m+k)) =
    ∏ k ∈ Finset.range m, F k / F (n-(k+1))
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, he,
    div_eq_div_iff (hp _ _).ne' (hp _ _).ne']
  rw [← Finset.prod_range_add F (n-m) m, ← Finset.prod_range_add F m (n-m)]
  rw [Nat.sub_add_cancel hm, Nat.add_sub_of_le hm]

theorem cappedCharge_finite_split (m n : ℕ) (b : ℝ) (hb : b < 1) (hm : m ≤ n) :
    cappedCharge ((m:ℝ)+b) n =
      (∏ j ∈ Finset.range m, capBetaMoment n j ((m:ℝ)+b)) *
        uncappedCharge b (n-m) * finiteIntegerFactor m n b *
        ∏ k ∈ Finset.range (n-m), finiteCapRatio m n k ((m:ℝ)+b) := by
  let a := (m:ℝ)+b
  have hN : m+(n-m) = n := Nat.add_sub_of_le hm
  have hp :
      (∏ j ∈ Finset.range n, capBetaMoment n j a) =
      (∏ j ∈ Finset.range m, capBetaMoment n j a) *
        ∏ k ∈ Finset.range (n-m), finiteCapRatio m n k a *
          (rawBetaMoment (n-m) k b * (n.descFactorial m:ℝ) *
            ((k.factorial:ℝ)/((m+k).factorial:ℝ))) := by
    have hs := Finset.prod_range_add (fun j => capBetaMoment n j a) m (n-m)
    rw [hN] at hs
    rw [hs]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hj : m+k < n := by have := Finset.mem_range.mp hk; omega
    rw [cap_raw_split m n k a hj (by dsimp [a]; linarith), rawBetaMoment_reindex m n k b hj hb]
  unfold cappedCharge uncappedCharge finiteIntegerFactor
  change exp (-a*n) * (∏ j ∈ Finset.range n, capBetaMoment n j a) = _
  rw [hp, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, factorialRatio_window m n hm]
  have he : -b*((n-m:ℕ):ℝ) + (-(m:ℝ)*n - b*m) = -a*n := by
    rw [Nat.cast_sub hm]
    unfold a
    ring
  -- Put the two exponential factors next to one another.
  rw [← he, exp_add]
  unfold rawBetaMoment
  ring

#print axioms factorialRatio_window
#print axioms cappedCharge_finite_split
end SphericalCap
