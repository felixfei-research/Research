import LondonPacking

open MeasureTheory Set Metric Finset Filter
open scoped ENNReal Topology BigOperators
namespace LondonUniform
noncomputable section

theorem dyadic_card_bound {I : Type*} [DecidableEq I]
    (F : Finset I) (x : I → E3) (c : E3) (s R : ℝ)
    (hs : 0<s) (hR : s≤R)
    (m : ℕ)
    (hsep : ∀ i∈F,∀ j∈F,i≠j → s≤dist (x i) (x j))
    (hIn : ∀ i∈F, dist (x i) c ≤ 2^(m+1)*R) :
    (F.card : ℝ) ≤ 125 * (2:ℝ)^(3*m) * (R/s)^3 := by
  have hRp : 0<R := hs.trans_le hR
  have hh := packing_by_disjoint_balls F x c s (2^(m+1)*R) hs (by positivity) hsep hIn
  have hb : (2:ℝ)^(m+1)*R+s/2 ≤ (5/2)*(2:ℝ)^m*R := by
    have hLow : 1≤(2:ℝ)^m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hS : s≤(2:ℝ)^m*R := hR.trans (le_mul_of_one_le_left hRp.le hLow)
    rw [pow_succ]
    nlinarith only [hS]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(m+1)*R+s/2) hb 3
  have hc : (F.card : ℝ) ≤ (((5/2)*(2:ℝ)^m*R)/(s/2))^3 := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).2 (hh.trans hp)
  convert hc using 1
  rw [show (2:ℝ)^(3*m) = ((2:ℝ)^m)^3 by rw [Nat.mul_comm,pow_mul]]
  field_simp
  <;> ring

theorem dyadic_scale_cover (R : ℝ) (hR : 0<R) (r : ℝ) :
    ∃ m : ℕ, r < (2:ℝ)^(m+1)*R := by
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (r/R))).exists
  refine ⟨m,?_⟩
  calc r < (2:ℝ)^m*R := (div_lt_iff₀ hR).1 hm
       _ ≤ (2:ℝ)^(m+1)*R := mul_le_mul_of_nonneg_right
         (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hR.le

theorem shell_tail_row_sum {I : Type*} [DecidableEq I]
    (F : Finset I) (x : I → E3) (c : E3) (s R : ℝ)
    (hs : 0<s) (hR : s≤R) {k : ℕ} (hk : 4≤k)
    (hsep : ∀ i∈F,∀ j∈F,i≠j → s≤dist (x i) (x j))
    (hOut : ∀ i∈F, R ≤ dist (x i) c) :
    (∑ i∈F,((dist (x i) c)^k)⁻¹) ≤ 250 * (R/s)^3 / R^k := by
  classical
  have hRp : 0<R := hs.trans_le hR
  let E (i : I) := dyadic_scale_cover R hRp (dist (x i) c)
  let sh (i : I) := Nat.find (E i)
  let N := F.sup sh + 1
  have hN i (hi : i∈F) : sh i ∈ range N := mem_range.2 (Nat.lt_succ_of_le (le_sup hi))
  have hlo (i : I) (hi : i∈F) : (2:ℝ)^(sh i)*R ≤ dist (x i) c := by
    by_cases h : sh i = 0
    · simpa [h] using hOut i hi
    have hm : sh i-1 < sh i := by omega
    have hnm := Nat.find_min (E i) hm
    have he : sh i - 1 + 1 = sh i := by omega
    exact le_of_not_gt (by simpa only [he] using hnm)
  have hhi (i : I) : dist (x i) c < (2:ℝ)^(sh i+1)*R := Nat.find_spec (E i)
  rw [← sum_fiberwise_of_maps_to hN (fun i => ((dist (x i) c)^k)⁻¹)]
  have hratio : (0:ℝ) ≤ (2:ℝ)^3 / (2:ℝ)^k := by positivity
  have hratio' : (2:ℝ)^3 / (2:ℝ)^k ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^k)).2
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
    norm_num at hpow ⊢
    linarith
  have hcap (m : ℕ) :
      (∑ i ∈ F.filter (fun i => sh i = m), ((dist (x i) c)^k)⁻¹) ≤
        (125 * (R/s)^3/R^k) * (1/2:ℝ)^m := by
    let X := F.filter (fun i => sh i = m)
    have hX : (X.card : ℝ) ≤ 125*(2:ℝ)^(3*m)*(R/s)^3 :=
      dyadic_card_bound X x c s R hs hR m
        (fun i hi j hj hij => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij)
        (fun i hi => by simpa only [(mem_filter.1 hi).2] using (hhi i).le)
    have hW (i : I) (hi : i∈X) : ((dist (x i) c)^k)⁻¹ ≤ (((2:ℝ)^m*R)^k)⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [(mem_filter.1 hi).2] using hlo i (mem_filter.1 hi).1
    change (∑ i ∈ X, ((dist (x i) c)^k)⁻¹) ≤ _
    calc
      _ ≤ ∑ i ∈ X, (((2:ℝ)^m*R)^k)⁻¹ := sum_le_sum hW
      _ = (X.card : ℝ) * (((2:ℝ)^m*R)^k)⁻¹ := by simp
      _ ≤ (125*(2:ℝ)^(3*m)*(R/s)^3)*(((2:ℝ)^m*R)^k)⁻¹ :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = (125*(R/s)^3/R^k)*((2:ℝ)^3/(2:ℝ)^k)^m := by
        rw [pow_mul (2:ℝ) 3 m, mul_pow,div_pow, ← pow_mul (2:ℝ) m k,
          Nat.mul_comm m k, pow_mul (2:ℝ) k m]
        field_simp
        rw [← mul_pow, mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio hratio' m) (by positivity)
  calc
    _ ≤ ∑ m∈range N,(125*(R/s)^3/R^k)*(1/2:ℝ)^m := sum_le_sum (fun m _ => hcap m)
    _ = (125*(R/s)^3/R^k)*(∑ m∈range N,(1/2:ℝ)^m) := (mul_sum ..).symm
    _ ≤ (125*(R/s)^3/R^k)*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_sum_eq (by norm_num : (1/2:ℝ)≠1)]
      have hpow : 0≤(1/2:ℝ)^N := by positivity
      norm_num
      linarith
    _ = _ := by ring

#print axioms shell_tail_row_sum
end
end LondonUniform
