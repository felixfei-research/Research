import CapTailActual
import CapFactorial
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def rawBetaMoment (n j : ℕ) (a : ℝ) : ℝ :=
  (Gamma ((j:ℝ)+1-a) / Gamma ((j:ℝ)+1)) /
    (Gamma ((n:ℝ)+1-a) / Gamma ((n:ℝ)+1))

theorem cap_raw_split (m n k : ℕ) (a : ℝ) (hj : m+k < n)
    (ha : a < (m:ℝ)+1) :
    capBetaMoment n (m+k) a = finiteCapRatio m n k a * rawBetaMoment n (m+k) a := by
  let j := m+k
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : n-(j+1)+1 = n-j := by omega
  have hev : ((n-(j+1):ℕ):ℝ)+1 = ((n-j:ℕ):ℝ) := by
    exact_mod_cast he
  have hq : 0 < (j:ℝ)-a+1 := by dsimp [j]; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have hv : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have hB : baseScaled n j = (n:ℝ)^((j:ℝ)+1)*realBeta ((j:ℝ)+1) (n-j:ℕ) := by
    unfold baseScaled
    rw [tilted_scaled_beta n (j+1) (j:ℝ) hn, hev]
  have hnq : 0 < (n:ℝ)+1-a := by have h := (Nat.cast_lt (α := ℝ)).2 hj; change (j:ℝ) < n at h; linarith
  rw [capBetaMoment_scaled _ _ _ hj]
  unfold finiteCapRatio rawBetaMoment
  change (n:ℝ)^a * (capScaled n j a/baseScaled n j) = _
  rw [hB, tilted_scaled_beta n (j+1) ((j:ℝ)-a) hn, hev,
    realBeta_eq_gamma _ _ (by positivity) hv, realBeta_eq_gamma _ _ hq hv]
  have hjn : ((n-j:ℕ):ℝ) = (n:ℝ)-j := Nat.cast_sub (Nat.le_of_lt hj)
  have h1 : (j:ℝ)+1+((n-j:ℕ):ℝ) = (n:ℝ)+1 := by rw [hjn]; ring
  have h2 : (j:ℝ)-a+1+((n-j:ℕ):ℝ) = (n:ℝ)+1-a := by rw [hjn]; ring
  rw [h1,h2, show (j:ℝ)-a+1 = (j:ℝ)+1-a by ring, rpow_sub hn']
  have hg : 0 < Gamma ((j:ℝ)+1) := Gamma_pos_of_pos (by positivity)
  have hg' : 0 < Gamma ((j:ℝ)+1-a) := Gamma_pos_of_pos (by linarith)
  field_simp [hg.ne', hg'.ne', (Gamma_pos_of_pos hnq).ne', (Gamma_pos_of_pos hv).ne',
    (Gamma_pos_of_pos (show 0 < (n:ℝ)+1 by positivity)).ne',
    (rpow_pos_of_pos hn' a).ne', (rpow_pos_of_pos hn' ((j:ℝ)+1)).ne']
  <;> ring

theorem rawBetaMoment_reindex (m n k : ℕ) (b : ℝ) (hn : m+k < n) (hb : b < 1) :
    rawBetaMoment n (m+k) ((m:ℝ)+b) =
      rawBetaMoment (n-m) k b * (n.descFactorial m : ℝ) *
        ((k.factorial:ℝ)/((m+k).factorial:ℝ)) := by
  have hm : m ≤ n := by omega
  have hn' : 0 < ((n-m:ℕ):ℝ)+1-b := by linarith [show (0:ℝ) ≤ ((n-m:ℕ):ℝ) by positivity]
  have hk' : 0 < (k:ℝ)+1-b := by linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have h1 : ((m+k:ℕ):ℝ)+1-((m:ℝ)+b) = (k:ℝ)+1-b := by push_cast; ring
  have h2 : (n:ℝ)+1-((m:ℝ)+b) = ((n-m:ℕ):ℝ)+1-b := by rw [Nat.cast_sub hm]; ring
  have hF : ((n-m).factorial:ℝ)*(n.descFactorial m:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  unfold rawBetaMoment
  rw [h1,h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  rw [← hF]
  field_simp [(Gamma_pos_of_pos hn').ne', (Gamma_pos_of_pos hk').ne',
    (show (0:ℝ)<(k.factorial:ℝ) by positivity).ne',
    (show (0:ℝ)<((n-m).factorial:ℝ) by positivity).ne',
    (show (0:ℝ)<((m+k).factorial:ℝ) by positivity).ne']
  <;> ring

#print axioms cap_raw_split
#print axioms rawBetaMoment_reindex
end SphericalCap
