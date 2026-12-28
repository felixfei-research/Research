import RubinsteinDukePoissonDeterministicSpan
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_stationary_poisson_deterministic_range_bound (n:ℕ)(hn:1≤n)(d T δ η:ℝ)
    (hd:0<d)(hT:0≤T)(hδ:0<δ)(hη:0<η)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ):
    |rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))-
      rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)|≤
      2*η/occDensity d+64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+
      T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2):=by
  let F:=rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T)
  let G:=rdDeterministicWeightedRangeSurvival n d T
  let e:=2*η/occDensity d+64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+
    T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2)
  have hρ:=rdOccDensity_interval d hd.le
  have H:∀ S,|F S-G S|≤e:=rd_poisson_deterministic_weighted_range_bound n hn d T δ η hd hT hδ hη hAδ
  have HF:∀ S,F S≤G S+e:=by intro S;have h:=(abs_le.mp (H S)).2;linarith
  have HG:∀ S,G S≤F S+e:=by intro S;have h:=(abs_le.mp (H S)).1;linarith
  have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 F (G+(fun _=>e)) HF
  have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 G (F+(fun _=>e)) HG
  have eE:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>e)=e:=by
    rw [show (fun _:Finset (Fin (n+1))=>e)=e • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  simp only [map_add,eE] at h1 h2
  change |rdExpectation (occDensity d) F-rdExpectation (occDensity d) G|≤e
  rw [abs_le];constructor <;> linarith

theorem rd_stationary_poisson_deterministic_threshold_bound (n:ℕ)(hn:1≤n)(d T δ η K:ℝ)
    (hd:0≤d)(hT:0≤T)(hδ:0<δ)(hη:0<η)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ):
    rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) K)≤
      rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K+2*η*rdLength n))+
      64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2) ∧
    rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T K)≤
      rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) (K+2*η*rdLength n))+
      64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2):=by
  let Q:=64*(1+2*(2*d+1))^2*(2*δ)^2/η^4
  let E:=T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2)
  have hρ:=rdOccDensity_interval d hd
  have H:=fun S=>rd_poisson_deterministic_weighted_threshold_bound n hn d T δ η K hd hT hδ hη hAδ S
  have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2
    (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) K)
    (rdDeterministicWeightedSpanThreshold n d T (K+2*η*rdLength n)+(fun _=>Q)+(fun _=>E))
    (fun S=>(H S).1)
  have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2
    (rdDeterministicWeightedSpanThreshold n d T K)
    (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) (K+2*η*rdLength n)+(fun _=>Q)+(fun _=>E))
    (fun S=>(H S).2)
  have eE (e:ℝ):rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>e)=e:=by
    rw [show (fun _:Finset (Fin (n+1))=>e)=e • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  simp only [map_add,eE] at h1 h2
  exact ⟨h1,h2⟩

theorem rd_cubic_count_scale_eventually_large (d δ:ℝ)(hd:0≤d)(hδ:0<δ):
    ∀ᶠ n:ℕ in atTop,1≤rdAttemptTotalRate n d*(rdLength n)^3*δ:=by
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have H:=Filter.Tendsto.eventually_ge_atTop hL (1/δ)
  filter_upwards [H] with n Hn
  have hN:1≤rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
  have ha:1≤rdAttemptTotalRate n d:=by unfold rdAttemptTotalRate;linarith [show 0≤(n:ℝ) by positivity]
  have hNδ:1≤rdLength n*δ:=(div_le_iff₀ hδ).mp Hn
  have hN3:rdLength n≤(rdLength n)^3:=by
    have H:=one_le_pow₀ hN (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_left H (rd_length_pos n).le]
  have H2:=mul_le_mul_of_nonneg_right ha (pow_nonneg (rd_length_pos n).le 3)
  have H3:rdLength n≤rdAttemptTotalRate n d*(rdLength n)^3:=hN3.trans (by simpa using H2)
  exact hNδ.trans (mul_le_mul_of_nonneg_right H3 hδ.le)

theorem rd_cubic_count_deviation_error_limit (d T δ:ℝ)(hd:0≤d)(hT:0≤T)(hδ:0<δ):
    Tendsto (fun n:ℕ=>T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2)) atTop (𝓝 0):=by
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI:Tendsto (fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hL
  have H:Tendsto (fun n:ℕ=>(T/δ^2)/rdLength n) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using hI.const_mul (T/δ^2)
  apply squeeze_zero' _ _ H
  · filter_upwards with n
    exact div_nonneg hT (mul_nonneg (mul_nonneg (rdAttemptTotalRate_pos n d hd).le (pow_nonneg (rd_length_pos n).le _)) (sq_nonneg _))
  · filter_upwards with n
    have hN:1≤rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
    have ha:1≤rdAttemptTotalRate n d:=by unfold rdAttemptTotalRate;linarith [show 0≤(n:ℝ) by positivity]
    rw [div_div]
    apply div_le_div_of_nonneg_left hT (mul_pos (pow_pos hδ _) (rd_length_pos n))
    have hN3:rdLength n≤(rdLength n)^3:=by
      have H:=one_le_pow₀ hN (n:=2)
      nlinarith only [mul_le_mul_of_nonneg_left H (rd_length_pos n).le]
    have H2:=mul_le_mul_of_nonneg_right ha (pow_nonneg (rd_length_pos n).le 3)
    have H3:rdLength n≤rdAttemptTotalRate n d*(rdLength n)^3:=hN3.trans (by simpa using H2)
    nlinarith [mul_le_mul_of_nonneg_right H3 (sq_nonneg δ)]

/-- Actual stationary normalized positive-part span expectation at
independent Poisson cubic horizon and at explicit floor(aL³T) are
asymptotically equal. No stochastic time-change premise. -/
theorem rd_stationary_poisson_deterministic_range_limit (d T:ℝ)(hd:0<d)(hT:0≤T):
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))-
      rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)) atTop (𝓝 0):=by
  let ρ:=occDensity d
  let C:=1+2*(2*d+1)
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have hC:0<C:=by unfold C;positivity
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  let η:=ζ*ρ/8
  have hη:0<η:=by positivity
  let δ:=min 1 (ζ*η^4/(1024*C^2))
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2:δ≤ζ*η^4/(1024*C^2):=min_le_right _ _
  have he:2*η/ρ=ζ/4:=by unfold η;field_simp [hρ.ne'];norm_num
  have hQ:64*C^2*(2*δ)^2/η^4≤ζ/4:=by
    have Hδ:δ^2≤δ:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have H:δ^2≤ζ*η^4/(1024*C^2):=Hδ.trans hδ2
    have HH:=mul_le_mul_of_nonneg_left H (show 0≤256*C^2 by positivity)
    apply (div_le_iff₀ (pow_pos hη _)).mpr
    calc
      _=256*C^2*δ^2:=by ring
      _≤256*C^2*(ζ*η^4/(1024*C^2)):=HH
      _=ζ/4*η^4:=by field_simp [hC.ne'];ring
  have Htail:=Metric.tendsto_nhds.mp (rd_cubic_count_deviation_error_limit d T δ hd.le hT hδ) (ζ/2) (by positivity)
  filter_upwards [Htail,rd_cubic_count_scale_eventually_large d δ hd.le hδ,eventually_ge_atTop (1:ℕ)] with n ht hAδ hn
  have H:=rd_stationary_poisson_deterministic_range_bound n hn d T δ η hd hT hδ hη hAδ
  rw [Real.dist_eq,sub_zero] at ht ⊢
  change _≤2*η/ρ+64*C^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2) at H
  exact H.trans_lt (by rw [he];linarith [hQ,(le_abs_self _).trans_lt ht])

/-- With any fixed positive threshold enlargement, both stationary
Poisson/deterministic span event comparisons hold up to an error
arbitrarily small for all sufficiently long chains. -/
theorem rd_stationary_poisson_deterministic_threshold_asymptotic (d T η ζ:ℝ)
    (hd:0≤d)(hT:0≤T)(hη:0<η)(hζ:0<ζ)(K:ℕ→ℝ):
    ∀ᶠ n:ℕ in atTop,
    rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) (K n))≤
      rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n+2*η*rdLength n))+ζ ∧
    rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n))≤
      rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) (K n+2*η*rdLength n))+ζ:=by
  let C:=1+2*(2*d+1)
  have hC:0<C:=by unfold C;positivity
  let δ:=min 1 (ζ*η^4/(1024*C^2))
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2:δ≤ζ*η^4/(1024*C^2):=min_le_right _ _
  have hQ:64*C^2*(2*δ)^2/η^4≤ζ/4:=by
    have Hδ:δ^2≤δ:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have H:δ^2≤ζ*η^4/(1024*C^2):=Hδ.trans hδ2
    have HH:=mul_le_mul_of_nonneg_left H (show 0≤256*C^2 by positivity)
    apply (div_le_iff₀ (pow_pos hη _)).mpr
    calc
      _=256*C^2*δ^2:=by ring
      _≤256*C^2*(ζ*η^4/(1024*C^2)):=HH
      _=ζ/4*η^4:=by field_simp [hC.ne'];ring
  have Htail:=Metric.tendsto_nhds.mp (rd_cubic_count_deviation_error_limit d T δ hd hT hδ) (ζ/2) (by positivity)
  filter_upwards [Htail,rd_cubic_count_scale_eventually_large d δ hd hδ,eventually_ge_atTop (1:ℕ)] with n ht hAδ hn
  have H:=rd_stationary_poisson_deterministic_threshold_bound n hn d T δ η (K n) hd hT hδ hη hAδ
  rw [Real.dist_eq,sub_zero] at ht
  have HE:64*C^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2)≤ζ:=by
    linarith [hQ,(le_abs_self _).trans_lt ht]
  constructor
  · exact H.1.trans (by unfold C at HE;linarith)
  · exact H.2.trans (by unfold C at HE;linarith)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_poisson_deterministic_range_bound
#print axioms RubinsteinDuke.rd_stationary_poisson_deterministic_threshold_bound
#print axioms RubinsteinDuke.rd_stationary_poisson_deterministic_range_limit
#print axioms RubinsteinDuke.rd_stationary_poisson_deterministic_threshold_asymptotic
