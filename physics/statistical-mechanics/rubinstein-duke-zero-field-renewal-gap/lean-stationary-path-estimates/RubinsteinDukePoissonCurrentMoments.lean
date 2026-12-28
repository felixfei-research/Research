import RubinsteinDukeNativeCurrentMoments
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdStationaryPoissonCurrentMoment (n:ℕ)(d t:ℝ)(q:ℕ):ℝ:=
  ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*
    rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k
      (fun as=>(rdWeightedWordTotal d S as)^q))

theorem rd_native_stationary_poisson_first (n:ℕ)(d t:ℝ)(hd:0≤d):
    rdStationaryPoissonCurrentMoment n d t 1=0:=by
  unfold rdStationaryPoissonCurrentMoment
  have H:∀ k:ℕ,(fun S=>rdAttemptWordExpectation n d k
      (fun as=>(rdWeightedWordTotal d S as)^1))=(0:Finset (Fin (n+1))→ℝ):=by
    intro k;funext S;simp only [pow_one,Pi.zero_apply]
    exact (rd_native_word_total_first_second n d hd k S).1
  simp_rw [H,map_zero,mul_zero,tsum_zero]

theorem rd_native_stationary_poisson_second (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t):
    rdStationaryPoissonCurrentMoment n d t 2=
      t*(2*occDensity d*(1-occDensity d)/((n:ℝ)+2/(2*d+1))):=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  let B:=2*occDensity d*(1-occDensity d)/((n:ℝ)+2/(2*d+1))
  let a:=rdAttemptTotalRate n d
  have ha:a≠0:=(rdAttemptTotalRate_pos n d hd).ne'
  unfold rdStationaryPoissonCurrentMoment
  simp_rw [rd_native_stationary_word_second n d hd]
  change (∑' k:ℕ,rdPoissonMass lam k*((k:ℝ)*B/a))=t*B
  have H:∀ k:ℕ,rdPoissonMass lam k*((k:ℝ)*B/a)=((k:ℝ)*rdPoissonMass lam k)*(B/a):=by
    intro k;ring
  simp_rw [H]
  rw [tsum_mul_right,rdPoissonCount_mean lam hlam]
  dsimp [lam]
  field_simp [ha]
  ring

/-- Exact finite physical variance and a quantitative diffusion-scale
moment limit. This does not imply convergence of sample paths. -/
theorem rd_native_cubic_scaled_second_error (n:ℕ)(hn:1≤n)(d T:ℝ)(hd:0≤d)(hT:0≤T):
    |rdStationaryPoissonCurrentMoment n d ((rdLength n)^3*T) 2/(rdLength n)^2-
      2*occDensity d*(1-occDensity d)*T|≤4*T/rdLength n:=by
  let L:=rdLength n
  let R:=(n:ℝ)+2/(2*d+1)
  let χ:=2*occDensity d*(1-occDensity d)
  have hL:0<L:=rd_length_pos n
  have hR:0<R:=by unfold R;positivity
  have hρ:=rdOccDensity_interval d hd
  have hχ:0≤χ:=by unfold χ;exact mul_nonneg (mul_nonneg (by norm_num) hρ.1) (sub_nonneg.mpr hρ.2)
  have hχ2:χ≤2:=by unfold χ;nlinarith [sq_nonneg (occDensity d),hρ.1,hρ.2]
  have hRatio:= (rdResistanceRatio_bound n hn d hd).2.2
  change |L/R-1|≤2/L at hRatio
  rw [rd_native_stationary_poisson_second n d _ hd (mul_nonneg (pow_nonneg hL.le _) hT)]
  change |L^3*T*(χ/R)/L^2-χ*T|≤4*T/L
  rw [show L^3*T*(χ/R)/L^2-χ*T=(L/R-1)*(χ*T) by field_simp [hL.ne',hR.ne'],
    abs_mul,abs_of_nonneg (mul_nonneg hχ hT)]
  calc
    _≤(2/L)*(χ*T):=mul_le_mul_of_nonneg_right hRatio (mul_nonneg hχ hT)
    _≤(2/L)*(2*T):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ2 hT) (by positivity)
    _=4*T/L:=by ring

theorem rd_native_cubic_scaled_second_limit (d T:ℝ)(hd:0≤d)(hT:0≤T):
    Tendsto (fun n:ℕ=>rdStationaryPoissonCurrentMoment n d ((rdLength n)^3*T) 2/(rdLength n)^2)
      atTop (𝓝 (2*occDensity d*(1-occDensity d)*T)):=by
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he:Tendsto (fun n:ℕ=>4*T/rdLength n) atTop (𝓝 0):=by
    have H:=tendsto_inv_atTop_zero.comp hL
    simpa [div_eq_mul_inv] using H.const_mul (4*T)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have H:=Metric.tendsto_nhds.mp he δ hδ
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn h1
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq]
  exact (rd_native_cubic_scaled_second_error n h1 d T hd hT).trans_lt ((le_abs_self _).trans_lt hn)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_stationary_poisson_first
#print axioms RubinsteinDuke.rd_native_stationary_poisson_second
#print axioms RubinsteinDuke.rd_native_cubic_scaled_second_error
#print axioms RubinsteinDuke.rd_native_cubic_scaled_second_limit
