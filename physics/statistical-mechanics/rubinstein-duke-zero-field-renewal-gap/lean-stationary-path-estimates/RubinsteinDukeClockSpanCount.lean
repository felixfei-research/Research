import RubinsteinDukeClockSpanWordComparison
open Finset
namespace RubinsteinDuke

theorem rd_weighted_span_fraction_arbitrary_counts (n:ℕ)(hn:1≤n)(d η τ:ℝ)(hd:0<d)(hη:0<η)(hτ:0≤τ)
    (k m:ℕ)(hcount:|(k:ℝ)-(m:ℝ)|≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    |rdAttemptWordExpectation n d k (rdWeightedSpanFraction d S (occDensity d*rdLength n))-
      rdAttemptWordExpectation n d m (rdWeightedSpanFraction d S (occDensity d*rdLength n))|≤
      2*η/occDensity d+64*(1+2*(2*d+1))^2*τ^2/η^4:=by
  rcases le_total m k with hmk|hkm
  · have H:((k-m:ℕ):ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
      rw [Nat.cast_sub hmk]
      exact (le_abs_self _).trans hcount
    have HH:=rd_weighted_span_fraction_count_comparison n hn d η τ hd hη hτ m (k-m) H S
    rwa [Nat.add_sub_of_le hmk] at HH
  · have H:((m-k:ℕ):ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
      rw [Nat.cast_sub hkm]
      rw [abs_sub_comm] at hcount
      exact (le_abs_self _).trans hcount
    have HH:=rd_weighted_span_fraction_count_comparison n hn d η τ hd hη hτ k (m-k) H S
    rw [Nat.add_sub_of_le hkm,abs_sub_comm] at HH
    exact HH

theorem rd_weighted_threshold_value_mono {n:ℕ}(d K K':ℝ)(h:K≤K')(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdWeightedSpanThresholdValue d S K as≤rdWeightedSpanThresholdValue d S K' as:=by
  unfold rdWeightedSpanThresholdValue
  split_ifs with h1 h2 h2
  · norm_num
  · exact False.elim (h2 (h1.trans h))
  · norm_num
  · norm_num

theorem rd_weighted_span_threshold_arbitrary_counts (n:ℕ)(hn:1≤n)(d η τ K:ℝ)(hd:0≤d)(hη:0<η)(hτ:0≤τ)
    (k m:ℕ)(hcount:|(k:ℝ)-(m:ℝ)|≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d m (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n))+
        64*(1+2*(2*d+1))^2*τ^2/η^4 ∧
    rdAttemptWordExpectation n d m (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n))+
        64*(1+2*(2*d+1))^2*τ^2/η^4:=by
  let Q:=64*(1+2*(2*d+1))^2*τ^2/η^4
  have hQ:0≤Q:=by positivity
  have hK:K≤K+2*η*rdLength n:=by have HP:0≤2*η*rdLength n:=mul_nonneg (by positivity) (rd_length_pos n).le;linarith
  have HM:∀ k:ℕ,rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n)):=
    fun k=>rd_attempt_word_expectation_mono n d hd k _ _ (rd_weighted_threshold_value_mono d K _ hK S)
  rcases le_total m k with hmk|hkm
  · have H:((k-m:ℕ):ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
      rw [Nat.cast_sub hmk];exact (le_abs_self _).trans hcount
    have HH:=rd_weighted_span_threshold_count_shift n hn d η τ K hd hη hτ m (k-m) H S
    rw [Nat.add_sub_of_le hmk] at HH
    refine ⟨?_,HH.2⟩
    exact HH.1.trans ((HM m).trans (by linarith))
  · have H:((m-k:ℕ):ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
      rw [Nat.cast_sub hkm]
      rw [abs_sub_comm] at hcount
      exact (le_abs_self _).trans hcount
    have HH:=rd_weighted_span_threshold_count_shift n hn d η τ K hd hη hτ k (m-k) H S
    rw [Nat.add_sub_of_le hkm] at HH
    refine ⟨HH.2,?_⟩
    exact HH.1.trans ((HM k).trans (by linarith))

theorem rd_poisson_count_close_to_floor (n:ℕ)(d T δ:ℝ)(hd:0≤d)(hT:0≤T)(hδ:0<δ)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ)(k:ℕ)
    (hk:|(k:ℝ)-rdAttemptTotalRate n d*(rdLength n)^3*T|≤rdAttemptTotalRate n d*(rdLength n)^3*δ):
    |(k:ℝ)-(rdCubicClockAttemptCount n d T:ℝ)|≤rdAttemptTotalRate n d*(rdLength n)^3*(2*δ):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have h1:(rdCubicClockAttemptCount n d T:ℝ)≤A*T:=Nat.floor_le (mul_nonneg hA.le hT)
  have h2:A*T<(rdCubicClockAttemptCount n d T:ℝ)+1:=Nat.lt_floor_add_one _
  change |(k:ℝ)-A*T|≤A*δ at hk
  change 1≤A*δ at hAδ
  change |(k:ℝ)-(rdCubicClockAttemptCount n d T:ℝ)|≤A*(2*δ)
  rw [show (k:ℝ)-(rdCubicClockAttemptCount n d T:ℝ)=((k:ℝ)-A*T)+(A*T-(rdCubicClockAttemptCount n d T:ℝ)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith [hk]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_weighted_span_fraction_arbitrary_counts
#print axioms RubinsteinDuke.rd_weighted_span_threshold_arbitrary_counts
#print axioms RubinsteinDuke.rd_poisson_count_close_to_floor
