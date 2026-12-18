import SylvesterLowerInduction
import SylvesterTriangleTransport

open Set MeasureTheory intervalIntegral
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 2000000

theorem triangle_apex_exact (K : NormalBody) (hK : K.isTriangle) {m : ℕ} (b : Fin m → Bool)
    (ih : ∀ n ≤ m, ∀ L : NormalBody, L.isTriangle →
      successProbability n L.carrier (0,0) (1,0) = t n)
    {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    apexIntegrand K b p = ENNReal.ofReal (lowerBenchmark K b p) := by
  let k := leftN b
  let j := rightN b
  have hsum : k+j=m := assignment_count _ b
  have he : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have hpEq : (p.1/p.2*p.2,p.2)=p := Prod.ext he rfl
  obtain ⟨⟨L,hLt,hL⟩,⟨R,hRt,hR⟩⟩ := K.triangle_caps hK hy.1 hy.2 (he.symm ▸ hx)
  rw [hpEq] at hL hR
  let C := leftCap K.carrier (p.1/p.2) p.2
  let D := rightCap K.carrier (p.1/p.2) p.2
  have Hvol := K.triangle_cap_volumes hK hy.1 hy.2 (he.symm ▸ hx)
  rw [he] at Hvol
  have hcl : volume C ≠ 0 := by
    rw [Hvol.1]
    exact (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hy.1 (sub_pos.mpr hx.1)) (by norm_num))).ne'
  have hdl : volume D ≠ 0 := by
    rw [Hvol.2]
    exact (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hy.1 (sub_pos.mpr hx.2)) (by norm_num))).ne'
  have hct : volume C ≠ ⊤ := by rw [Hvol.1]; exact ENNReal.ofReal_ne_top
  have hdt : volume D ≠ ⊤ := by rw [Hvol.2]; exact ENNReal.ofReal_ne_top
  have h₁ : successProbability k C (0,0) p = t k := by
    rw [hL]
    exact ih k (by omega) L hLt
  have h₂ : successProbability j D (1,0) p = t j := by
    rw [hR]
    exact ih j (by omega) R hRt
  have lift₁ : iidLaw k C (success (0,0) p) = ENNReal.ofReal (t k) := by
    letI := iidLaw_probability k C hcl hct
    rw [←h₁,successProbability,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have lift₂ : iidLaw j D (success (1,0) p) = ENNReal.ofReal (t j) := by
    letI := iidLaw_probability j D hdl hdt
    rw [←h₂,successProbability,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hu := K.unitX_between hy hx
  have hb := K.baseline_nonneg ⟨hy.1.le,hy.2.le⟩
  have hnon₁ := mul_nonneg hb hu.1.le
  have hnon₂ := mul_nonneg hb (sub_nonneg.mpr hu.2.le)
  have eg : K.baseline p.2 = p.2*K.width p.2/2 :=
    K.triangle_match_baseline hK ⟨hy.1.le,hy.2.le⟩
  have eqC : K.baseline p.2 * K.unitX p = p.2*(p.1-K.left p.2)/2 := by
    have hh : K.width p.2*K.unitX p = p.1-K.left p.2 := by
      unfold NormalBody.unitX
      rw [K.extendL_eq ⟨hy.1.le,hy.2.le⟩,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩,mul_comm]
      exact div_mul_cancel₀ _ (K.width_positive ⟨hy.1.le,hy.2⟩).ne'
    rw [eg]
    calc
      _ = p.2*(K.width p.2*K.unitX p)/2 := by ring
      _ = _ := by rw [hh]
  have eqD : K.baseline p.2 * (1-K.unitX p) = p.2*(K.right p.2-p.1)/2 := by
    rw [mul_sub, mul_one, eqC, eg]
    dsimp [NormalBody.width]
    ring
  change _ = ENNReal.ofReal (K.baseline p.2^m*t k*t j * (K.unitX p^k*(1-K.unitX p)^j))
  have hpow : K.baseline p.2^m = K.baseline p.2^k*K.baseline p.2^j := by
    rw [←pow_add,hsum]
  rw [hpow]
  have hre :
      K.baseline p.2^k*K.baseline p.2^j*t k*t j*(K.unitX p^k*(1-K.unitX p)^j) =
        ((K.baseline p.2*K.unitX p)^k*t k)*((K.baseline p.2*(1-K.unitX p))^j*t j) := by
    rw [mul_pow,mul_pow]; ring
  rw [hre,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hnon₁ _) (t_pos _).le),
    ENNReal.ofReal_mul (pow_nonneg hnon₁ _), ENNReal.ofReal_mul (pow_nonneg hnon₂ _),
    ENNReal.ofReal_pow hnon₁,ENNReal.ofReal_pow hnon₂]
  unfold apexIntegrand
  rw [if_pos hy.1,massSuccess_times k C hcl hct,massSuccess_times j D hdl hdt,
    lift₁,lift₂,eqC,eqD,Hvol.1,Hvol.2]

theorem normalized_triangle_probability (m : ℕ) (K : NormalBody) (hT : K.isTriangle) :
    successProbability m K.carrier (0,0) (1,0) = t m := by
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
      have hi : ∀ n ≤ m, ∀ L : NormalBody, L.isTriangle →
          successProbability n L.carrier (0,0) (1,0) = t n :=
        fun n hn L hL => ih n (Nat.lt_succ_of_le hn) L hL
      have hrec := actual_highest_recurrence K m
      change massSuccess (m+1) K.carrier (0,0) (1,0) =
        (m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool, ∫⁻ p in K.carrier, apexIntegrand K b p at hrec
      have hI (b : Fin m → Bool) : (∫⁻ p in K.carrier, apexIntegrand K b p) =
           ∫⁻ p in K.carrier, ENNReal.ofReal (lowerBenchmark K b p) := by
        apply lintegral_congr_ae
        filter_upwards [K.interiors_ae] with p hp
        exact triangle_apex_exact K hT b hi hp.1 hp.2
      simp_rw [hI,lowerBenchmark_integral] at hrec
      have he : ENNReal.ofReal (t (m+1)) =
          (m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool,
            ENNReal.ofReal ((2*((m+1).factorial:ℝ)*(m.factorial:ℝ)/((2*m+2).factorial:ℝ)) *
              betaWeight (leftN b) (rightN b)) := by
        have ht : ∀ k j, 0 ≤ betaWeight k j := fun k j =>
          mul_nonneg (mul_nonneg (t_pos _).le (t_pos _).le) (by positivity)
        rw [← triangle_step_scalar m,mul_assoc,Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (by positivity) (ht _ _))]
        rw [show ENNReal.ofReal (m+1:ℝ) = (m+1:ℝ≥0∞) by norm_cast]
      rw [← he] at hrec
      rw [successProbability,true_iid_eq_massLaw]
      change (massSuccess (m+1) K.carrier (0,0) (1,0)).toReal = _
      rw [hrec,ENNReal.toReal_ofReal (t_pos _).le]

end SylvesterTriangle
#print axioms SylvesterTriangle.normalized_triangle_probability
