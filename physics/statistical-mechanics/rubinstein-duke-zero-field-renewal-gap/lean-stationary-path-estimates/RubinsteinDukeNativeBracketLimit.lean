import RubinsteinDukeNativeBracketConcentration
open Filter
open scoped Topology
namespace RubinsteinDuke

/-- At each fixed cubic horizon, the actual accumulated embedded
predictable quadratic compensation converges in probability, under the
stationary native independent Poisson-count word law, to 2ρ(1−ρ)T.
The full stochastic process and martingale FCLT are not asserted. -/
theorem rd_native_stationary_bracket_concentration_limit (d T η:ℝ)
    (hd:0≤d)(hT:0≤T)(hη:0<η):
    Tendsto (fun n:ℕ=>rdStationaryNativeBracketDeviation n d T η) atTop (𝓝 0):=by
  let δ:=min 1 (η/16)
  let ε:=η/(16*(T+1))
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδη:δ≤η/16:=min_le_right _ _
  have hε:0<ε:=by positivity
  have hTδ:0≤T+δ:=by positivity
  have hE:(T+δ)*(2*ε)≤η/8:=by
    have H: (T+δ)*(2*ε)≤(T+1)*(2*ε):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have HH:(T+1)*(2*ε)=η/8:=by dsimp [ε];field_simp [show T+1≠0 by positivity];ring
    exact H.trans_eq HH
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hL
  have hsmall:Tendsto (fun n:ℕ=>4*(T+δ)/rdLength n) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using hinv.const_mul (4*(T+δ))
  have hsmallEvent:=Metric.tendsto_nhds.mp hsmall (η/2) (by positivity)
  have hbad:=rd_actual_cubic_path_concentration_tends_zero d ε T hd hε hT
  have hcount:Tendsto (fun n:ℕ=>(T/δ^2)/rdLength n) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using hinv.const_mul (T/δ^2)
  have Hsum:=hbad.add hcount
  simp only [add_zero] at Hsum
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  have HsumEvent:=Metric.tendsto_nhds.mp Hsum ζ hζ
  filter_upwards [hsmallEvent,HsumEvent,eventually_ge_atTop (1:ℕ)] with n he hs hn
  have hN:=rd_length_pos n
  have hA:0<rdAttemptTotalRate n d:=rdAttemptTotalRate_pos n d hd
  have hN1:1≤rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
  have hA1:1≤rdAttemptTotalRate n d:=by unfold rdAttemptTotalRate;linarith [show 0≤(n:ℝ) by positivity]
  have hc:T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2)≤(T/δ^2)/rdLength n:=by
    rw [div_div]
    apply div_le_div_of_nonneg_left hT (mul_pos (pow_pos hδ _) hN)
    have hN2:(rdLength n)^2≥1:=one_le_pow₀ hN1
    have hN3:rdLength n≤(rdLength n)^3:=by nlinarith [mul_le_mul_of_nonneg_left hN2 hN.le]
    have H:=mul_le_mul_of_nonneg_right hA1 (pow_nonneg hN.le 3)
    have HH:rdLength n≤rdAttemptTotalRate n d*(rdLength n)^3:=hN3.trans (by simpa using H)
    nlinarith [mul_le_mul_of_nonneg_right HH (pow_nonneg hδ.le 2)]
  rw [Real.dist_eq,sub_zero] at he hs ⊢
  change |rdPoissonHit n d (rdAttemptTotalRate n d*(rdLength n^3*T)) (rdBadConfiguration n d ε)+T/δ^2/rdLength n|<ζ at hs
  rw [← mul_assoc] at hs
  have he':4*(T+δ)/rdLength n<η/2:=(le_abs_self _).trans_lt he
  have hηn:(T+δ)*(2*ε+4/rdLength n)+2*δ≤η:=by
    rw [mul_add,show (T+δ)*(4/rdLength n)=4*(T+δ)/rdLength n by ring]
    linarith
  have H:=rd_stationary_native_bracket_deviation_bound n hn d ε T δ η hd hε.le hT hδ hηn
  have hnonneg:0≤rdStationaryNativeBracketDeviation n d T η:=
    (rd_stationary_native_bracket_deviation_bounds n d T η hd hT).1
  rw [abs_of_nonneg hnonneg]
  exact H.trans_lt ((add_le_add_left hc _).trans_lt ((le_abs_self _).trans_lt hs))

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_stationary_bracket_concentration_limit
