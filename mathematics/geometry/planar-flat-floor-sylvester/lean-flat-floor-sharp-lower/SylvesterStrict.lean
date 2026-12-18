import SylvesterLowerInduction
import SylvesterRigidity

open Set MeasureTheory intervalIntegral
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 2000000
namespace NormalBody
variable (K : NormalBody)
def rawHeight (z : ℝ) := z*K.extendedWidth z/2
theorem rawHeight_cont : Continuous K.rawHeight :=
  (continuous_id.mul K.extendedWidth_continuous).div_const _
theorem rawHeight_nonneg {z : ℝ} (hz : z ∈ Icc 0 K.height) : 0 ≤ K.rawHeight z := by
  have h : 0 ≤ K.extendedWidth z := by rw [K.extendedWidth_eq hz]; exact K.width_nonneg _ hz
  dsimp [rawHeight]
  exact div_nonneg (mul_nonneg hz.1 h) (by norm_num)

theorem left_scale_raw {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (K.rawHeight p.2*K.unitX p) ≤
      volume (leftCap K.carrier (p.1/p.2) p.2) := by
  have hp : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have h := K.left_cap_area_lower hy.1 hy.2.le (show p.1/p.2*p.2 ∈
    Icc (K.left p.2) (K.right p.2) from hp.symm ▸ ⟨hx.1.le,hx.2.le⟩)
  rw [hp] at h
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  have hu := K.unitX_between hy hx
  have hb := K.actual_equal_mass_bound ⟨hy.1.le,hy.2⟩
  have he : K.unitX p*K.width p.2 = p.1-K.left p.2 := by
    unfold unitX
    rw [K.extendL_eq ⟨hy.1.le,hy.2.le⟩,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩]
    exact div_mul_cancel₀ _ (K.width_positive ⟨hy.1.le,hy.2⟩).ne'
  calc
    _ = K.unitX p * K.rawHeight p.2 := mul_comm _ _
    _ ≤ K.unitX p * (p.2*K.width p.2/2) := by rw [rawHeight,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩]
    _ = p.2 * (K.unitX p*K.width p.2)/2 := by ring
    _ = _ := by rw [he]

theorem right_scale_raw {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (K.rawHeight p.2*(1-K.unitX p)) ≤
      volume (rightCap K.carrier (p.1/p.2) p.2) := by
  have hp : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have h := K.right_cap_area_lower hy.1 hy.2.le (show p.1/p.2*p.2 ∈
    Icc (K.left p.2) (K.right p.2) from hp.symm ▸ ⟨hx.1.le,hx.2.le⟩)
  rw [hp] at h
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  have hu := K.unitX_between hy hx
  have hb := K.actual_equal_mass_bound ⟨hy.1.le,hy.2⟩
  have he : (1-K.unitX p)*K.width p.2 = K.right p.2-p.1 := by
    unfold unitX
    rw [K.extendL_eq ⟨hy.1.le,hy.2.le⟩,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩,sub_mul,one_mul,
      div_mul_cancel₀ _ (K.width_positive ⟨hy.1.le,hy.2⟩).ne']
    unfold width
    ring
  calc
    _ = (1-K.unitX p) * K.rawHeight p.2 := mul_comm _ _
    _ ≤ (1-K.unitX p) * (p.2*K.width p.2/2) := by rw [rawHeight,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩]
    _ = p.2 * ((1-K.unitX p)*K.width p.2)/2 := by ring
    _ = _ := by rw [he]

end NormalBody
def rawBenchmark (K : NormalBody) {m : ℕ} (b : Fin m → Bool) (p : Plane) : ℝ :=
  K.horizontalBenchmark (fun y => K.rawHeight y^m*t (leftN b)*t (rightN b)) (leftN b) (rightN b) p

theorem caps_lower_product_raw (K : NormalBody) {m : ℕ} (b : Fin m → Bool)
    (ih : ∀ n ≤ m, ∀ L : NormalBody, t n ≤ successProbability n L.carrier (0,0) (1,0))
    {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (rawBenchmark K b p) ≤ apexIntegrand K b p := by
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
  have hb : 0 ≤ K.rawHeight p.2 := K.rawHeight_nonneg ⟨hy.1.le,hy.2.le⟩
  have hnon₁ := mul_nonneg hb hu.1.le
  have hnon₂ := mul_nonneg hb (sub_nonneg.mpr hu.2.le)
  change ENNReal.ofReal (K.rawHeight p.2^m*t k*t j * (K.unitX p^k*(1-K.unitX p)^j)) ≤ _
  have hpow : K.rawHeight p.2^m = K.rawHeight p.2^k*K.rawHeight p.2^j := by
    rw [←pow_add,hsum]
  rw [hpow]
  have hre :
      K.rawHeight p.2^k*K.rawHeight p.2^j*t k*t j*(K.unitX p^k*(1-K.unitX p)^j) =
        ((K.rawHeight p.2*K.unitX p)^k*t k)*((K.rawHeight p.2*(1-K.unitX p))^j*t j) := by
    rw [mul_pow,mul_pow]; ring
  rw [hre,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hnon₁ _) (t_pos _).le),ENNReal.ofReal_mul (pow_nonneg hnon₁ _),
    ENNReal.ofReal_mul (pow_nonneg hnon₂ _),ENNReal.ofReal_pow hnon₁,ENNReal.ofReal_pow hnon₂]
  unfold apexIntegrand
  rw [if_pos hy.1,massSuccess_times k C hcl hct,massSuccess_times j D hdl hdt]
  exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (K.left_scale_raw hy hx) _) lift₁)
    (mul_le_mul' (pow_le_pow_left' (K.right_scale_raw hy hx) _) lift₂)

theorem rawBenchmark_integral (K : NormalBody) {m : ℕ} (b : Fin m → Bool) :
    (∫⁻ p in K.carrier, ENNReal.ofReal (rawBenchmark K b p)) =
       ENNReal.ofReal ((∫ z in 0..K.height, K.extendedWidth z*K.rawHeight z^m) *
        betaWeight (leftN b) (rightN b)) := by
  have hf : Continuous (fun y => K.rawHeight y^m*t (leftN b)*t (rightN b)) :=
    ((K.rawHeight_cont.pow m).mul continuous_const).mul continuous_const
  have hn (y : ℝ) (hy : y ∈ Icc 0 K.height) :
      0 ≤ K.rawHeight y^m*t (leftN b)*t (rightN b) :=
    mul_nonneg (mul_nonneg (pow_nonneg (K.rawHeight_nonneg hy) _) (t_pos _).le) (t_pos _).le
  change (∫⁻ p in K.carrier, ENNReal.ofReal (K.horizontalBenchmark _ _ _ p)) = _
  rw [K.integrate_benchmark _ hf hn]
  congr 1
  have F : (fun y => K.extendedWidth y*(K.rawHeight y^m*t (leftN b)*t (rightN b))) =
    fun y => (K.extendedWidth y*K.rawHeight y^m)*t (leftN b)*t (rightN b) := by ext y; ring
  rw [F,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  unfold betaWeight
  ring

theorem wider_integral_strict (K : NormalBody) {m : ℕ} (hm : 0 < m) (hK : ¬ K.isTriangle) :
    (∫ z in 0..K.height, K.extendedWidth z*K.baseline z^m) <
      ∫ z in 0..K.height, K.extendedWidth z*K.rawHeight z^m := by
  have c₁ : Continuous fun y => K.extendedWidth y*K.baseline y^m :=
    K.extendedWidth_continuous.mul (K.baseline_continuous.pow _)
  have c₂ : Continuous fun y => K.extendedWidth y*K.rawHeight y^m :=
    K.extendedWidth_continuous.mul (K.rawHeight_cont.pow _)
  have hle (y : ℝ) (hy : y ∈ Ioc 0 K.height) :
      K.extendedWidth y*K.baseline y^m ≤ K.extendedWidth y*K.rawHeight y^m := by
    have hz := Ioc_subset_Icc_self hy
    have hw : 0 ≤ K.extendedWidth y := by rw [K.extendedWidth_eq hz]; exact K.width_nonneg _ hz
    by_cases h : y = K.height
    · subst y
      simp [NormalBody.baseline,capArea,zero_pow hm.ne']
      exact mul_nonneg hw (pow_nonneg (K.rawHeight_nonneg hz) _)
    · have hq := K.actual_equal_mass_bound ⟨hy.1.le,lt_of_le_of_ne hy.2 h⟩
      apply mul_le_mul_of_nonneg_left _ hw
      apply pow_le_pow_left₀ (K.baseline_nonneg hz) _ _
      dsimp [NormalBody.baseline,NormalBody.rawHeight]
      rw [K.extendedWidth_eq hz]
      nlinarith
  obtain ⟨y,hy,hs⟩ := K.nontriangle_exists_strict hK
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt K.height_pos
    c₁.continuousOn c₂.continuousOn hle ⟨y,⟨hy.1.le,hy.2.le⟩,?_⟩
  have hz : y ∈ Icc 0 K.height := ⟨hy.1.le,hy.2.le⟩
  have hh : K.baseline y < K.rawHeight y := by
    dsimp [NormalBody.rawHeight]; rw [K.extendedWidth_eq hz]; linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh (K.baseline_nonneg hz) hm.ne')
    (by rw [K.extendedWidth_eq hz]; exact K.width_positive ⟨hy.1.le,hy.2⟩)

theorem normalized_flat_floor_strict (K : NormalBody) {m : ℕ} (hm : 2 ≤ m)
    (hK : ¬ K.isTriangle) : t m < successProbability m K.carrier (0,0) (1,0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hn : 0 < n := by omega
  have hArt (b : Fin n → Bool) :
      (∫⁻ p in K.carrier, ENNReal.ofReal (lowerBenchmark K b p)) <
        ∫⁻ p in K.carrier, apexIntegrand K b p := by
    refine lt_of_lt_of_le (b:=∫⁻ p in K.carrier, ENNReal.ofReal (rawBenchmark K b p)) ?_ (lintegral_mono_ae ?_)
    · rw [lowerBenchmark_integral,rawBenchmark_integral]
      have hh := wider_integral_strict K hn hK
      have E := weighted_cap_baseline K n
      change (∫ y in 0..K.height,K.extendedWidth y*K.baseline y^n) = _ at E
      rw [← E]
      have hp (k j : ℕ) : 0 < betaWeight k j := by
        unfold betaWeight
        exact mul_pos (mul_pos (t_pos _) (t_pos _)) (by positivity)
      have heP : 0 < ∫ z in 0..K.height, K.extendedWidth z*K.rawHeight z^n := lt_of_le_of_lt
        (le_of_lt (by rw [E]; positivity)) hh
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos heP (hp _ _))).2
        (mul_lt_mul_of_pos_right hh (hp _ _))
    · filter_upwards [K.interiors_ae] with p hp
      exact caps_lower_product_raw K b (fun k _ L => normalized_flat_floor_lower k L) hp.1 hp.2
  have Hsum : (∑ b : Fin n → Bool, ∫⁻ p in K.carrier, ENNReal.ofReal (lowerBenchmark K b p)) <
      ∑ b : Fin n → Bool, ∫⁻ p in K.carrier, apexIntegrand K b p := by
    exact ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hArt b)
  have hn0 : (n+1 : ℝ≥0∞) ≠ 0 := by simp
  have H := (ENNReal.mul_lt_mul_left hn0 (by simp : (n+1:ℝ≥0∞) ≠ ⊤)).2 Hsum
  have hrec := actual_highest_recurrence K n
  change massSuccess (n+1) K.carrier (0,0) (1,0) =
    (n+1 : ℝ≥0∞) * ∑ b : Fin n → Bool, ∫⁻ p in K.carrier, apexIntegrand K b p at hrec
  rw [← hrec] at H
  have he : ENNReal.ofReal (t (n+1)) =
      (n+1 : ℝ≥0∞) * ∑ b : Fin n → Bool,
        ENNReal.ofReal ((2*((n+1).factorial:ℝ)*(n.factorial:ℝ)/((2*n+2).factorial:ℝ)) *
          betaWeight (leftN b) (rightN b)) := by
    have ht : ∀ k j, 0 ≤ betaWeight k j := fun k j =>
      mul_nonneg (mul_nonneg (t_pos _).le (t_pos _).le) (by positivity)
    rw [← triangle_step_scalar n,mul_assoc,Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (by positivity) (ht _ _))]
    rw [show ENNReal.ofReal (n+1:ℝ) = (n+1:ℝ≥0∞) by norm_cast]
  simp_rw [lowerBenchmark_integral] at H
  rw [← he] at H
  have ht : massSuccess (n+1) K.carrier (0,0) (1,0) ≠ ⊤ := by
    unfold massSuccess
    rw [← true_iid_eq_massLaw]
    letI := iidLaw_probability (n+1) K.carrier (by simp [K.normalized]) (by simp [K.normalized])
    exact measure_ne_top _ _
  have htR := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ht).2 H
  rw [ENNReal.toReal_ofReal (t_pos _).le] at htR
  rw [successProbability,true_iid_eq_massLaw]
  exact htR

end SylvesterTriangle
#print axioms SylvesterTriangle.normalized_flat_floor_strict
