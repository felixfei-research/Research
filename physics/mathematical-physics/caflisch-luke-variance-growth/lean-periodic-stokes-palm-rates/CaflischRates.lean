import CaflischAmplify
import CaflischPalm
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace
namespace CaflischStokes

theorem frequency_normalization {m d : ℕ} {L A : ℝ}
    (hm : 0 < m) (hmL : (m:ℝ) ≤ L) (hL : 0 < L) (hA : 0 ≤ A) :
    4*A^2*L^4 ≤ ((A*L^(d+2))/((m:ℝ)^d/2))^2 := by
  have hmP : 0 < (m:ℝ)^d/2 := by positivity
  have hle : 2*A*L^2 ≤ (A*L^(d+2))/((m:ℝ)^d/2) := by
    apply (le_div_iff₀ hmP).2
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)) hmL d)
      (show 0 ≤ A*L^2 by positivity)
    rw [pow_add]
    nlinarith only [h]
  have h := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)*A*L^2 by positivity) hle 2
  nlinarith only [h]

theorem frobenius_growth_3 {m : ℕ} {L A c : ℝ} (hm : 0 < m) (hmL : (m:ℝ) ≤ L)
    (hL : 0 < L) (hA : 0 ≤ A) (hNyquist : 2*c*Real.sqrt L < m)
    (hc : 1 ≤ c*Real.sqrt L)
    (e : Fin 3 → ℝ) (he : ∑ i, (e i)^2 = 1)
    (φ : (Fin 3 → ℤ) → ℝ) (D : (Fin 3 → Fin m) → (Fin 3 → Fin m) → ℝ)
    (hD : ∀ i, D i i = 0)
    (hQ : ∀ k : Fin 3 → ℤ, 0 < length k → length k ≤ c*Real.sqrt L →
      |align e k| ≤ (3/4)*length k →
      A*L^(3+2)/(length k)^2 ≤ quadratic D (sineProbe (φ k) k)) :
    4*A^2*L^4 ≤ frob D := by
  obtain ⟨j,hj⟩ := square_coordinate_le_half he
  let k := axis 3 j
  have hlen : length k = 1 := by simp [k,axis,length,sqNorm,apply_ite]
  have hal : |align e k| ≤ (3/4)*length k := by
    simpa [hlen,k,axis,align,apply_ite] using hj
  have hneg : k ≠ fun i => -k i := by
    intro h
    have hh := congrFun h j
    norm_num [k,axis] at hh
  have h := actual_sine_frobenius_bound (K := Fin 1) hm (fun _ => k) (fun _ => φ k)
    (fun i j _ => Subsingleton.elim i j) (fun _ _ => hneg)
    (fun _ => by simp [hlen]) (fun _ => by rw [hlen]; linarith)
    D hD (by positivity : 0 ≤ A*L^(3+2)) (fun _ =>
      hQ k (by simp [hlen]) (hlen ▸ hc) hal)
  simp only [hlen,one_pow,inv_one,Fintype.sum_unique,mul_one] at h
  exact (frequency_normalization (d:=3) hm hmL hL hA).trans h

theorem frobenius_growth_4 {m : ℕ} {L A c : ℝ} (hm : 0 < m) (hmL : (m:ℝ) ≤ L)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hNyquist : 2*c*Real.sqrt L < m)
    (hc : 0 < c) (hLarge : (36/c)^4 ≤ L)
    (e : Fin 4 → ℝ) (he : ∑ i, (e i)^2 = 1)
    (φ : (Fin 4 → ℤ) → ℝ) (D : (Fin 4 → Fin m) → (Fin 4 → Fin m) → ℝ)
    (hD : ∀ i, D i i = 0)
    (hQ : ∀ k : Fin 4 → ℤ, 0 < length k → length k ≤ c*Real.sqrt L →
      |align e k| ≤ (3/4)*length k →
      A*L^(4+2)/(length k)^2 ≤ quadratic D (sineProbe (φ k) k)) :
    (4*A^2*L^4)*(Real.log L/(12*Real.log 2*36^4)) ≤ frob D := by
  obtain ⟨j,hj⟩ := square_coordinate_le_fourth he
  obtain ⟨M,hM,hcount,hband⟩ := dyadic_count_log_length hL hc hLarge
  let k (u : Shells M) := shellPoint j u
  have hcone (u : Shells M) := four_dimensional_cone_cube he hj (2^(u.1:ℕ)) u.2
  have hpos (u) : 0 < length (k u) := lt_of_lt_of_le (by positivity) (hcone u).1
  have held (u) : length (k u) ≤ c*Real.sqrt L := by
    have hh := (hcone u).2.1
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh.trans (hband u.1)
  have hF := actual_sine_frobenius_bound hm k (fun u => φ (k u))
    (shellPoint_injective j he hj) (shell_point_distinct_negative j) hpos
    (fun u => by linarith [held u]) D hD (by positivity : 0 ≤ A*L^(4+2))
    (fun u => hQ (k u) (hpos u) (held u) (hcone u).2.2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : Real.log L/(12*Real.log 2*36^4) ≤ (M:ℝ)/36^4 := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by linarith only [hcount]))
      (by positivity)
  have hs := hc'.trans (shellPoint_sum j he hj)
  have hs0 : 0 ≤ Real.log L/(12*Real.log 2*36^4) := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hb := frequency_normalization (d:=4) hm hmL (by linarith) hA
  exact (mul_le_mul hb hs hs0 (sq_nonneg _)).trans hF

end CaflischStokes
