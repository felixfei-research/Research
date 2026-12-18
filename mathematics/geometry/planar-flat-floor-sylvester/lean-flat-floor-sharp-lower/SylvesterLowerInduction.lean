import SylvesterMainLower

open Set MeasureTheory intervalIntegral
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 2000000

def apexIntegrand (K : NormalBody) {m : ℕ} (b : Fin m → Bool) (p : Plane) : ℝ≥0∞ :=
  if 0 < p.2 then massSuccess (leftN b) (leftCap K.carrier (p.1/p.2) p.2) (0,0) p *
     massSuccess (rightN b) (rightCap K.carrier (p.1/p.2) p.2) (1,0) p else 0

def lowerBenchmark (K : NormalBody) {m : ℕ} (b : Fin m → Bool) (p : Plane) : ℝ :=
  K.horizontalBenchmark (fun y => K.baseline y^m*t (leftN b)*t (rightN b)) (leftN b) (rightN b) p

theorem caps_lower_product (K : NormalBody) {m : ℕ} (b : Fin m → Bool)
    (ih : ∀ n ≤ m, ∀ L : NormalBody, t n ≤ successProbability n L.carrier (0,0) (1,0))
    {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (lowerBenchmark K b p) ≤ apexIntegrand K b p := by
  let k := leftN b
  let j := rightN b
  have hsum : k+j=m := assignment_count _ b
  have he : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have hpEq : (p.1/p.2*p.2,p.2)=p := Prod.ext he rfl
  obtain ⟨⟨L,hL⟩,⟨R,hR⟩⟩ := normalize_both_caps K hy.1 hy.2.le (he.symm ▸ hx)
  rw [hpEq] at hL hR
  let C := leftCap K.carrier (p.1/p.2) p.2
  let D := rightCap K.carrier (p.1/p.2) p.2
  have hcl : volume C ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hy.1 (sub_pos.mpr hx.1)) (by norm_num)))
      (he ▸ K.left_cap_area_lower (a:=p.1/p.2) hy.1 hy.2.le (he.symm ▸ ⟨hx.1.le,hx.2.le⟩))).ne'
  have hdl : volume D ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hy.1 (sub_pos.mpr hx.2)) (by norm_num)))
      (he ▸ K.right_cap_area_lower (a:=p.1/p.2) hy.1 hy.2.le (he.symm ▸ ⟨hx.1.le,hx.2.le⟩))).ne'
  have hct : volume C ≠ ⊤ := ne_top_of_le_ne_top K.compact.measure_ne_top (measure_mono (fun _ h => h.1.1))
  have hdt : volume D ≠ ⊤ := ne_top_of_le_ne_top K.compact.measure_ne_top (measure_mono (fun _ h => h.1.1))
  have h₁ : t k ≤ successProbability k C (0,0) p := by
    rw [hL]
    exact ih k (by omega) L
  have h₂ : t j ≤ successProbability j D (1,0) p := by
    rw [hR]
    exact ih j (by omega) R
  have lift₁ : ENNReal.ofReal (t k) ≤ iidLaw k C (success (0,0) p) :=
    (ENNReal.ofReal_le_ofReal h₁).trans ENNReal.ofReal_toReal_le
  have lift₂ : ENNReal.ofReal (t j) ≤ iidLaw j D (success (1,0) p) :=
    (ENNReal.ofReal_le_ofReal h₂).trans ENNReal.ofReal_toReal_le
  have hu := K.unitX_between hy hx
  have hb := K.baseline_nonneg ⟨hy.1.le,hy.2.le⟩
  have hnon₁ := mul_nonneg hb hu.1.le
  have hnon₂ := mul_nonneg hb (sub_nonneg.mpr hu.2.le)
  change ENNReal.ofReal (K.baseline p.2^m*t k*t j * (K.unitX p^k*(1-K.unitX p)^j)) ≤ _
  have hpow : K.baseline p.2^m = K.baseline p.2^k*K.baseline p.2^j := by
    rw [←pow_add,hsum]
  rw [hpow]
  have hre :
      K.baseline p.2^k*K.baseline p.2^j*t k*t j*(K.unitX p^k*(1-K.unitX p)^j) =
        ((K.baseline p.2*K.unitX p)^k*t k)*((K.baseline p.2*(1-K.unitX p))^j*t j) := by
    rw [mul_pow,mul_pow]; ring
  rw [hre,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hnon₁ _) (t_pos _).le),ENNReal.ofReal_mul (pow_nonneg hnon₁ _),
    ENNReal.ofReal_mul (pow_nonneg hnon₂ _),ENNReal.ofReal_pow hnon₁,ENNReal.ofReal_pow hnon₂]
  unfold apexIntegrand
  rw [if_pos hy.1,massSuccess_times k C hcl hct,massSuccess_times j D hdl hdt]
  exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (K.left_scale_greater hy hx) _) lift₁)
    (mul_le_mul' (pow_le_pow_left' (K.right_scale_greater hy hx) _) lift₂)

theorem lowerBenchmark_integral (K : NormalBody) {m : ℕ} (b : Fin m → Bool) :
    (∫⁻ p in K.carrier, ENNReal.ofReal (lowerBenchmark K b p)) =
       ENNReal.ofReal ((2*((m+1).factorial:ℝ)*(m.factorial:ℝ)/((2*m+2).factorial:ℝ)) *
        betaWeight (leftN b) (rightN b)) := by
  have hf : Continuous (fun y => K.baseline y^m*t (leftN b)*t (rightN b)) :=
    ((K.baseline_continuous.pow m).mul continuous_const).mul continuous_const
  have hn (y : ℝ) (hy : y ∈ Icc 0 K.height) :
      0 ≤ K.baseline y^m*t (leftN b)*t (rightN b) :=
    mul_nonneg (mul_nonneg (pow_nonneg (K.baseline_nonneg hy) _) (t_pos _).le) (t_pos _).le
  change (∫⁻ p in K.carrier, ENNReal.ofReal (K.horizontalBenchmark _ _ _ p)) = _
  rw [K.integrate_benchmark _ hf hn]
  congr 1
  have F : (fun y => K.extendedWidth y*(K.baseline y ^ m*t (leftN b)*t (rightN b))) =
    fun y => (K.extendedWidth y*K.baseline y^m)*t (leftN b)*t (rightN b) := by ext y; ring
  rw [F,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  have hh := weighted_cap_baseline K m
  change (∫ z in 0..K.height, K.extendedWidth z*K.baseline z^m) = _ at hh
  rw [hh]
  unfold betaWeight
  rw [assignment_count m b]
  ring

theorem normalized_flat_floor_lower (m : ℕ) (K : NormalBody) :
    t m ≤ successProbability m K.carrier (0,0) (1,0) := by
  induction m using Nat.strong_induction_on generalizing K with
  | h m ih =>
    cases m with
    | zero =>
      have hU : success (m:=0) (0,0) (1,0) = univ := by ext x; simp [success]
      have hprob := iidLaw_probability 0 K.carrier (by simp [K.normalized]) (by simp [K.normalized])
      unfold successProbability
      rw [hU, hprob.measure_univ, ENNReal.toReal_one]
      simp [t]
    | succ m =>
      have hi : ∀ n ≤ m, ∀ L : NormalBody, t n ≤ successProbability n L.carrier (0,0) (1,0) :=
        fun n hn L => ih n (Nat.lt_succ_of_le hn) L
      have hN (b : Fin m → Bool) :
          ENNReal.ofReal ((2*((m+1).factorial:ℝ)*(m.factorial:ℝ)/((2*m+2).factorial:ℝ)) *
            betaWeight (leftN b) (rightN b)) ≤ ∫⁻ p in K.carrier, apexIntegrand K b p := by
        rw [← lowerBenchmark_integral]
        apply lintegral_mono_ae
        filter_upwards [K.interiors_ae] with p hp
        exact caps_lower_product K b hi hp.1 hp.2
      have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => hN b)
      have h := mul_le_mul_left' hsum (m+1 : ℝ≥0∞)
      have hrec := actual_highest_recurrence K m
      change massSuccess (m+1) K.carrier (0,0) (1,0) =
        (m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool, ∫⁻ p in K.carrier, apexIntegrand K b p at hrec
      rw [← hrec] at h
      have he : ENNReal.ofReal (t (m+1)) =
          (m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool,
            ENNReal.ofReal ((2*((m+1).factorial:ℝ)*(m.factorial:ℝ)/((2*m+2).factorial:ℝ)) *
              betaWeight (leftN b) (rightN b)) := by
        have ht : ∀ k j, 0 ≤ betaWeight k j := fun k j =>
          mul_nonneg (mul_nonneg (t_pos _).le (t_pos _).le) (by positivity)
        rw [← triangle_step_scalar m,mul_assoc,Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (by positivity) (ht _ _))]
        rw [show ENNReal.ofReal (m+1:ℝ) = (m+1:ℝ≥0∞) by norm_cast]
      rw [← he] at h
      have ht : massSuccess (m+1) K.carrier (0,0) (1,0) ≠ ⊤ := by
        unfold massSuccess
        rw [← true_iid_eq_massLaw]
        letI := iidLaw_probability (m+1) K.carrier (by simp [K.normalized]) (by simp [K.normalized])
        exact measure_ne_top _ _
      have htR := ENNReal.toReal_mono ht h
      rw [ENNReal.toReal_ofReal (t_pos _).le] at htR
      rw [successProbability,true_iid_eq_massLaw]
      exact htR

end SylvesterTriangle

#print axioms SylvesterTriangle.normalized_flat_floor_lower
