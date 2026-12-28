import RubinsteinDukeNativeGridComparison
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_grid_max_error_normalize (d T η:ℝ)(r:ℕ)(hr:0<r)(hη:0<η):
    (r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2/η^4)=
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4):=by
  have hr':(r:ℝ)≠0:=by exact_mod_cast hr.ne'
  field_simp [hr',hη.ne']

theorem rd_actual_grid_close_counts_eventually (d T τ:ℝ)(hd:0≤d)(hT:0≤T)(hτ:0<τ)(r:ℕ)(hr:0<r):
    ∀ᶠ n:ℕ in atTop,
    |(rdCubicClockAttemptCount n d T:ℝ)-
      ((r*rdCubicClockAttemptCount n d (T/(r:ℝ)):ℕ):ℝ)|≤
      rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
  have hR:0<(r:ℝ)+1:=by positivity
  have H:=rd_cubic_count_scale_eventually_large d (τ/((r:ℝ)+1)) hd (by positivity)
  filter_upwards [H] with n hn
  have HH:=rd_actual_grid_count_rounding n d T hd hT r hr
  exact HH.trans (by
    have h:(rdAttemptTotalRate n d*(rdLength n)^3*τ)/((r:ℝ)+1)≥1:=by
      simpa [mul_div_assoc] using hn
    have h':(1:ℝ)*((r:ℝ)+1)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=(le_div_iff₀ hR).mp h
    simpa using h')

/-- Explicit deterministic full-horizon span is approximated by the
actual equal-grid endpoint span, uniformly in initial occupations.
The small arbitrary ζ absorbs the finite floor-count rounding. -/
theorem rd_deterministic_grid_fraction_asymptotic (d T η ζ:ℝ)
    (hd:0<d)(hT:0≤T)(hη:0<η)(hζ:0<ζ)(r:ℕ)(hr:0<r):
    ∀ᶠ n:ℕ in atTop,∀ S:Finset (Fin (n+1)),
    |rdDeterministicWeightedRangeSurvival n d T S-rdDeterministicGridRangeSurvival n d T r S|≤
      4*η/occDensity d+64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ:=by
  let C:=1+2*(2*d+1)
  have hC:0<C:=by unfold C;positivity
  let τ:=min 1 (ζ*η^4/(64*C^2))
  have hτ:0<τ:=lt_min (by norm_num) (by positivity)
  have hτ1:τ≤1:=min_le_left _ _
  have hτ2:τ≤ζ*η^4/(64*C^2):=min_le_right _ _
  have hQ:64*C^2*τ^2/η^4≤ζ:=by
    have Hτ:τ^2≤τ:=by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    have H:=Hτ.trans hτ2
    apply (div_le_iff₀ (pow_pos hη _)).mpr
    calc
      _≤64*C^2*(ζ*η^4/(64*C^2)):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by field_simp [hC.ne']
  have Hcount:=rd_actual_grid_close_counts_eventually d T τ hd.le hT hτ r hr
  filter_upwards [Hcount,eventually_ge_atTop (1:ℕ)] with n hcount hn S
  let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
  let k:=rdCubicClockAttemptCount n d T
  let F:=rdWeightedSpanFraction d S (occDensity d*rdLength n)
  let G:=rdNativeGridRangeFraction d m r S (occDensity d*rdLength n)
  have hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*(T/(r:ℝ)):=Nat.floor_le
    (mul_nonneg (mul_nonneg (rdAttemptTotalRate_pos n d hd.le).le (pow_nonneg (rd_length_pos n).le _)) (div_nonneg hT (Nat.cast_nonneg _)))
  have H1:=rd_weighted_span_fraction_arbitrary_counts n hn d η τ hd hη hτ.le k (r*m) hcount S
  have H2:=rd_native_grid_word_fraction_bound n hn d (T/(r:ℝ)) η hd
    (div_nonneg hT (Nat.cast_nonneg _)) hη m r hm S
  rw [rd_grid_max_error_normalize d T η r hr hη] at H2
  change |rdAttemptWordExpectation n d k F-rdAttemptWordExpectation n d (r*m) G|≤_
  rw [show rdAttemptWordExpectation n d k F-rdAttemptWordExpectation n d (r*m) G=
    (rdAttemptWordExpectation n d k F-rdAttemptWordExpectation n d (r*m) F)+
    (rdAttemptWordExpectation n d (r*m) F-rdAttemptWordExpectation n d (r*m) G) by ring]
  change |rdAttemptWordExpectation n d k F-rdAttemptWordExpectation n d (r*m) F|≤_ at H1
  change |rdAttemptWordExpectation n d (r*m) F-rdAttemptWordExpectation n d (r*m) G|≤_ at H2
  refine (abs_add_le _ _).trans ((add_le_add H1 H2).trans ?_)
  change (2*η/occDensity d+64*C^2*τ^2/η^4)+(2*η/occDensity d+64*C^2*T^2/((r:ℝ)*η^4))≤_
  rw [show (2*η/occDensity d+64*C^2*τ^2/η^4)+(2*η/occDensity d+64*C^2*T^2/((r:ℝ)*η^4))=
    (4*η/occDensity d+64*C^2*T^2/((r:ℝ)*η^4))+64*C^2*τ^2/η^4 by ring]
  exact add_le_add_left hQ _

theorem rd_deterministic_grid_threshold_asymptotic (d T η ζ:ℝ)
    (hd:0≤d)(hT:0≤T)(hη:0<η)(hζ:0<ζ)(r:ℕ)(hr:0<r)(K:ℕ→ℝ):
    ∀ᶠ n:ℕ in atTop,∀ S:Finset (Fin (n+1)),
    rdDeterministicWeightedSpanThreshold n d T (K n) S≤
      rdDeterministicGridSpanThreshold n d T (K n+4*η*rdLength n) r S+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ ∧
    rdDeterministicGridSpanThreshold n d T (K n) r S≤
      rdDeterministicWeightedSpanThreshold n d T (K n+4*η*rdLength n) S+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ:=by
  let C:=1+2*(2*d+1)
  have hC:0<C:=by unfold C;positivity
  let τ:=min 1 (ζ*η^4/(64*C^2))
  have hτ:0<τ:=lt_min (by norm_num) (by positivity)
  have hτ1:τ≤1:=min_le_left _ _
  have hτ2:τ≤ζ*η^4/(64*C^2):=min_le_right _ _
  have hQ:64*C^2*τ^2/η^4≤ζ:=by
    have Hτ:τ^2≤τ:=by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    have H:=Hτ.trans hτ2
    apply (div_le_iff₀ (pow_pos hη _)).mpr
    calc
      _≤64*C^2*(ζ*η^4/(64*C^2)):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by field_simp [hC.ne']
  filter_upwards [rd_actual_grid_close_counts_eventually d T τ hd hT hτ r hr,eventually_ge_atTop (1:ℕ)] with n hcount hn S
  let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
  let k:=rdCubicClockAttemptCount n d T
  let K':=K n+2*η*rdLength n
  have hK:K'+2*η*rdLength n=K n+4*η*rdLength n:=by unfold K';ring
  have hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*(T/(r:ℝ)):=Nat.floor_le
    (mul_nonneg (mul_nonneg (rdAttemptTotalRate_pos n d hd).le (pow_nonneg (rd_length_pos n).le _)) (div_nonneg hT (Nat.cast_nonneg _)))
  have H1:=(rd_weighted_span_threshold_arbitrary_counts n hn d η τ (K n) hd hη hτ.le k (r*m) hcount S).1
  have H2:=(rd_native_grid_word_threshold_bound n hn d (T/(r:ℝ)) η K' hd
    (div_nonneg hT (Nat.cast_nonneg _)) hη m r hm S).1
  have H3:=(rd_native_grid_word_threshold_bound n hn d (T/(r:ℝ)) η (K n) hd
    (div_nonneg hT (Nat.cast_nonneg _)) hη m r hm S).2
  have H4:=(rd_weighted_span_threshold_arbitrary_counts n hn d η τ K' hd hη hτ.le k (r*m) hcount S).2
  rw [rd_grid_max_error_normalize d T η r hr hη,hK] at H2
  rw [rd_grid_max_error_normalize d T η r hr hη] at H3
  rw [hK] at H4
  unfold rdDeterministicWeightedSpanThreshold rdDeterministicGridSpanThreshold
  change rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S (K n))≤
    rdAttemptWordExpectation n d (r*m) (rdNativeGridThreshold d m r S (K n+4*η*rdLength n))+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ ∧
    rdAttemptWordExpectation n d (r*m) (rdNativeGridThreshold d m r S (K n))≤
    rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S (K n+4*η*rdLength n))+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ
  unfold C at hQ
  exact ⟨by linarith [H1,H2,hQ],by linarith [H3,H4,hQ]⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_grid_close_counts_eventually
#print axioms RubinsteinDuke.rd_deterministic_grid_fraction_asymptotic
#print axioms RubinsteinDuke.rd_deterministic_grid_threshold_asymptotic
