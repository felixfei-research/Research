import RubinsteinDukeNativeGridSpan
open Finset
namespace RubinsteinDuke

theorem rd_native_grid_word_fraction_bound (n:ℕ)(hn:1≤n)(d τ η:ℝ)(hd:0<d)(hτ:0≤τ)(hη:0<η)
    (m r:ℕ)(hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    |rdAttemptWordExpectation n d (r*m) (rdWeightedSpanFraction d S (occDensity d*rdLength n))-
      rdAttemptWordExpectation n d (r*m) (rdNativeGridRangeFraction d m r S (occDensity d*rdLength n))|≤
      2*η/occDensity d+(r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=by
  let F:=rdWeightedSpanFraction d S (occDensity d*rdLength n)
  let G:=rdNativeGridRangeFraction d m r S (occDensity d*rdLength n)
  let B:=fun as:List (RDAttempt n)=>if rdNativeBlockMaxHit d η m S as r then (1:ℝ) else 0
  let e:=2*η/occDensity d
  have H:∀ as:List (RDAttempt n),as.length=r*m → |F as-G as|≤e+B as:=
    fun as hlen=>rd_native_grid_fraction_comparison d η hd hη m r S as hlen
  have H1:=rd_attempt_word_expectation_mono_length n d hd.le (r*m) F _ (fun as hlen=>by
    have HH:=(abs_le.mp (H as hlen)).2
    show F as≤G as+(e+B as)
    linarith)
  have H2:=rd_attempt_word_expectation_mono_length n d hd.le (r*m) G _ (fun as hlen=>by
    have HH:=(abs_le.mp (H as hlen)).1
    show G as≤F as+(e+B as)
    linarith)
  simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd.le] at H1 H2
  have HB:rdAttemptWordExpectation n d (r*m) B≤(r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=
    rd_native_cubic_block_max_union_bound n hn d τ η hd.le hτ hη m r hm S
  change |rdAttemptWordExpectation n d (r*m) F-rdAttemptWordExpectation n d (r*m) G|≤e+_
  rw [abs_le];constructor <;> linarith

theorem rd_native_grid_word_threshold_bound (n:ℕ)(hn:1≤n)(d τ η K:ℝ)(hd:0≤d)(hτ:0≤τ)(hη:0<η)
    (m r:ℕ)(hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d (r*m) (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d (r*m) (rdNativeGridThreshold d m r S (K+2*η*rdLength n))+
      (r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4) ∧
    rdAttemptWordExpectation n d (r*m) (rdNativeGridThreshold d m r S K)≤
      rdAttemptWordExpectation n d (r*m) (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n))+
      (r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=by
  let B:=fun as:List (RDAttempt n)=>if rdNativeBlockMaxHit d η m S as r then (1:ℝ) else 0
  have H1:=rd_attempt_word_expectation_mono_length n d hd (r*m) _ _
    (fun as hlen=>(rd_native_grid_threshold_comparison d η K hη.le m r S as hlen).1)
  have H2:=rd_attempt_word_expectation_mono_length n d hd (r*m) _ _
    (fun as hlen=>(rd_native_grid_threshold_comparison d η K hη.le m r S as hlen).2)
  rw [rd_attempt_word_expectation_add] at H1 H2
  have HB:rdAttemptWordExpectation n d (r*m) B≤(r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=
    rd_native_cubic_block_max_union_bound n hn d τ η hd hτ hη m r hm S
  exact ⟨H1.trans (add_le_add_left HB _),H2.trans (add_le_add_left HB _)⟩

noncomputable def rdDeterministicGridRangeSurvival (n:ℕ)(d T:ℝ)(r:ℕ)(S:Finset (Fin (n+1))):ℝ:=
    let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
    rdAttemptWordExpectation n d (r*m) (rdNativeGridRangeFraction d m r S (occDensity d*rdLength n))

noncomputable def rdDeterministicGridSpanThreshold (n:ℕ)(d T K:ℝ)(r:ℕ)(S:Finset (Fin (n+1))):ℝ:=
    let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
    rdAttemptWordExpectation n d (r*m) (rdNativeGridThreshold d m r S K)

theorem rd_actual_grid_count_rounding (n:ℕ)(d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r):
    |(rdCubicClockAttemptCount n d T:ℝ)-
      ((r*rdCubicClockAttemptCount n d (T/(r:ℝ)):ℕ):ℝ)|≤(r:ℝ)+1:=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  let k:=rdCubicClockAttemptCount n d T
  let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hk1:(k:ℝ)≤A*T:=Nat.floor_le (mul_nonneg hA.le hT)
  have hk2:A*T<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have hm1:(m:ℝ)≤A*(T/(r:ℝ)):=Nat.floor_le (mul_nonneg hA.le (div_nonneg hT hr'.le))
  have hm2:A*(T/(r:ℝ))<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have H1:=mul_le_mul_of_nonneg_left hm1 hr'.le
  have H2:=mul_lt_mul_of_pos_left hm2 hr'
  rw [show (r:ℝ)*(A*(T/(r:ℝ)))=A*T by field_simp [hr'.ne']] at H1 H2
  change |(k:ℝ)-((r*m:ℕ):ℝ)|≤_
  push_cast
  rw [abs_le];constructor <;> linarith

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_grid_word_fraction_bound
#print axioms RubinsteinDuke.rd_native_grid_word_threshold_bound
#print axioms RubinsteinDuke.rd_actual_grid_count_rounding
