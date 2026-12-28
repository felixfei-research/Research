import RubinsteinDukePoissonCountConcentration
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_attempt_word_expectation_mono_length (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (F G:List (RDAttempt n)→ℝ)(h:∀ as,as.length=k→F as≤G as):
    rdAttemptWordExpectation n d k F≤rdAttemptWordExpectation n d k G:=by
  induction k generalizing F G with
  | zero=>exact h [] rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation]
    apply div_le_div_of_nonneg_right _ (rdAttemptTotalRate_pos n d hd).le
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (rdAttemptRate_nonneg d hd a)
    apply ih
    intro as has
    exact h (a::as) (by simp [has])

noncomputable def rdNativeBracketDeviation (n:ℕ)(d T η:ℝ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℝ:=
    if η < |rdNativeWordBracket d S as/(rdLength n)^2-2*occDensity d*(1-occDensity d)*T| then 1 else 0

theorem rd_native_bracket_deviation_bounds (n:ℕ)(d T η:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdNativeBracketDeviation n d T η S as ∧ rdNativeBracketDeviation n d T η S as≤1:=by
  unfold rdNativeBracketDeviation
  split_ifs <;> norm_num

theorem rd_native_word_bracket_deviation_bound (n:ℕ)(hn:1≤n)(d ε T δ η:ℝ)
    (hd:0≤d)(hε:0≤ε)(hT:0≤T)(hδ:0<δ)
    (hη:(T+δ)*(2*ε+4/rdLength n)+2*δ≤η)
    (k:ℕ)(S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (rdNativeBracketDeviation n d T η S)≤
      rdHitProbability n d (rdBadConfiguration n d ε) k S+
      (if rdAttemptTotalRate n d*(rdLength n)^3*δ <
        |(k:ℝ)-rdAttemptTotalRate n d*(rdLength n)^3*T| then 1 else 0):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  let c:ℝ:=if A*δ < |(k:ℝ)-A*T| then 1 else 0
  let B:=fun as:List (RDAttempt n)=>if rdWordHit (rdBadConfiguration n d ε) S as then (1:ℝ) else 0
  have H:∀ as:List (RDAttempt n),as.length=k → rdNativeBracketDeviation n d T η S as≤B as+c:=by
    intro as has
    by_cases hb:rdWordHit (rdBadConfiguration n d ε) S as
    · have hC:0≤c:=by unfold c;split_ifs <;> norm_num
      have hF:=(rd_native_bracket_deviation_bounds n d T η S as).2
      change rdNativeBracketDeviation n d T η S as≤(if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0)+c
      rw [if_pos hb]
      linarith
    · by_cases hc:A*δ < |(k:ℝ)-A*T|
      · have hF:=(rd_native_bracket_deviation_bounds n d T η S as).2
        simp only [B,hb,if_false,c,hc,if_true,zero_add]
        exact hF
      · have hcount:|(as.length:ℝ)/A-T|≤δ:=by
          rw [has,show (k:ℝ)/A-T=((k:ℝ)-A*T)/A by field_simp [hA.ne'],
            abs_div,abs_of_pos hA,div_le_iff₀ hA]
          simpa [mul_comm] using le_of_not_gt hc
        have H:=rd_actual_word_bracket_time_error n hn d ε T δ hd hε hT hδ.le S as hb hcount
        have hno:¬η < |rdNativeWordBracket d S as/(rdLength n)^2-
          2*occDensity d*(1-occDensity d)*T|:=not_lt.mpr (H.trans hη)
        simp [rdNativeBracketDeviation,hno,B,hb,c,hc]
  have HH:=rd_attempt_word_expectation_mono_length n d hd k _ _ H
  rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
  have hB:rdAttemptWordExpectation n d k B=rdHitProbability n d (rdBadConfiguration n d ε) k S:=
    rd_word_hit_probability_exact n d hd _ k S
  rw [hB] at HH
  exact HH

/-- Stationary predictable-compensator deviation for the actual native
word law at the independent Poisson number of cubic-clock attempts. -/
noncomputable def rdStationaryNativeBracketDeviation (n:ℕ)(d T η:ℝ):ℝ:=
    ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*(rdLength n)^3*T) k*
      rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (rdNativeBracketDeviation n d T η S))

theorem rd_stationary_native_bracket_deviation_bounds (n:ℕ)(d T η:ℝ)(hd:0≤d)(hT:0≤T):
    0≤rdStationaryNativeBracketDeviation n d T η ∧ rdStationaryNativeBracketDeviation n d T η≤1:=by
  let lam:=rdAttemptTotalRate n d*(rdLength n)^3*T
  have hlam:0≤lam:=mul_nonneg (mul_nonneg (rdAttemptTotalRate_pos n d hd).le (pow_nonneg (rd_length_pos n).le _)) hT
  let F:=fun k:ℕ=>rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (rdNativeBracketDeviation n d T η S))
  have hρ:=rdOccDensity_interval d hd
  have H:∀ k,0≤F k ∧ F k≤1:=by
    intro k
    have hF:=fun S=>rd_attempt_word_expectation_bounds n d hd k _ (rd_native_bracket_deviation_bounds n d T η S)
    have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _=>0) _ (fun S=>(hF S).1)
    have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ (fun _=>1) (fun S=>(hF S).2)
    change 0≤F k ∧ F k≤1
    have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
    rw [hz] at h1
    rw [rdExpectation_one] at h2
    exact ⟨h1,h2⟩
  have hs:=rd_poisson_weighted_bounded_summable lam hlam F H
  change 0≤(∑' k,rdPoissonMass lam k*F k) ∧ (∑' k,rdPoissonMass lam k*F k)≤1
  constructor
  · exact tsum_nonneg (fun k=>mul_nonneg (rdPoissonMass_nonnegative lam hlam k) (H k).1)
  · have HH:=Summable.tsum_le_tsum (fun k=>mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hlam k) (H k).2)
      hs (rdPoissonMass_summable lam)
    rwa [rdPoissonMass_total lam hlam] at HH

theorem rd_stationary_native_bracket_deviation_bound (n:ℕ)(hn:1≤n)(d ε T δ η:ℝ)
    (hd:0≤d)(hε:0≤ε)(hT:0≤T)(hδ:0<δ)
    (hη:(T+δ)*(2*ε+4/rdLength n)+2*δ≤η):
    rdStationaryNativeBracketDeviation n d T η≤
      rdPoissonHit n d (rdAttemptTotalRate n d*(rdLength n)^3*T) (rdBadConfiguration n d ε)+
      T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  let lam:=A*T
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hlam:0≤lam:=mul_nonneg hA.le hT
  let F:=fun k:ℕ=>rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (rdNativeBracketDeviation n d T η S))
  let B:=fun k:ℕ=>rdExpectation (occDensity d) (rdHitProbability n d (rdBadConfiguration n d ε) k)
  let C:=fun k:ℕ=>if A*δ < |(k:ℝ)-lam| then (1:ℝ) else 0
  have hρ:=rdOccDensity_interval d hd
  have hF:∀ k,0≤F k ∧ F k≤1:=by
    intro k
    have hF:=fun S=>rd_attempt_word_expectation_bounds n d hd k _ (rd_native_bracket_deviation_bounds n d T η S)
    have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _=>0) _ (fun S=>(hF S).1)
    have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ (fun _=>1) (fun S=>(hF S).2)
    have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
    rw [hz] at h1
    rw [rdExpectation_one] at h2
    exact ⟨h1,h2⟩
  have hB:∀ k,0≤B k ∧ B k≤1:=fun k=>rd_stationary_hit_probability_bounds n d hd _ k
  have hC:∀ k,0≤C k ∧ C k≤1:=by intro k;unfold C;split_ifs <;> norm_num
  have sf:=rd_poisson_weighted_bounded_summable lam hlam F hF
  have sb:=rd_poisson_weighted_bounded_summable lam hlam B hB
  have sc:=rd_poisson_weighted_bounded_summable lam hlam C hC
  have H:∀ k,F k≤B k+C k:=by
    intro k
    have HH:=rdExpectation_mono (occDensity d) hρ.1 hρ.2
      (fun S=>rdAttemptWordExpectation n d k (rdNativeBracketDeviation n d T η S))
      (rdHitProbability n d (rdBadConfiguration n d ε) k+(fun _=>C k))
      (fun S=>rd_native_word_bracket_deviation_bound n hn d ε T δ η hd hε hT hδ hη k S)
    have ec:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>C k)=C k:=by
      rw [show (fun _:Finset (Fin (n+1))=>C k)=C k • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
      rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
    rw [map_add,ec] at HH
    exact HH
  have HH:=Summable.tsum_le_tsum (fun k=>by
    have Hk:=mul_le_mul_of_nonneg_left (H k) (rdPoissonMass_nonnegative lam hlam k)
    simpa [mul_add] using Hk) sf (sb.add sc)
  rw [Summable.tsum_add sb sc] at HH
  have HC:=rd_poisson_count_chebyshev lam (A*δ) hlam (mul_pos hA hδ)
  change (∑' k,rdPoissonMass lam k*C k)≤lam/(A*δ)^2 at HC
  have HR:lam/(A*δ)^2=T/(A*δ^2):=by unfold lam;field_simp [hA.ne',hδ.ne']
  rw [HR] at HC
  change (∑' k,rdPoissonMass lam k*F k)≤(∑' k,rdPoissonMass lam k*B k)+T/(A*δ^2)
  exact HH.trans (add_le_add_left HC _)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_attempt_word_expectation_mono_length
#print axioms RubinsteinDuke.rd_native_word_bracket_deviation_bound
#print axioms RubinsteinDuke.rd_stationary_native_bracket_deviation_bounds
#print axioms RubinsteinDuke.rd_stationary_native_bracket_deviation_bound
