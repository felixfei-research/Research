import RubinsteinDukeStationarySpanComparison
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_one_mark_tv_cost_tends_zero (d:ℝ)(hd:0<d):
    Tendsto (fun n:ℕ=>Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n))
      atTop (𝓝 0):=by
  let ρ:=occDensity d
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have hN:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=by
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi:Tendsto (fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hN
  have hs:Tendsto (fun n:ℕ=>Real.sqrt ((rdLength n)⁻¹)) atTop (𝓝 0):=by
    change Tendsto ((fun x:ℝ=>Real.sqrt x) ∘ fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hi)
  have hh: Tendsto (fun n:ℕ=>(Real.sqrt (ρ*(1-ρ))/(2*ρ))*Real.sqrt ((rdLength n)⁻¹)) atTop (𝓝 0):=by
    simpa using hs.const_mul (Real.sqrt (ρ*(1-ρ))/(2*ρ))
  apply hh.congr
  intro n
  have hn:=rd_length_pos n
  have hnS:0<Real.sqrt (rdLength n):=Real.sqrt_pos.mpr hn
  change Real.sqrt (ρ*(1-ρ))/(2*ρ)*Real.sqrt ((rdLength n)⁻¹)=Real.sqrt (rdLength n*ρ*(1-ρ))/(2*ρ*rdLength n)
  rw [Real.sqrt_inv,show rdLength n*ρ*(1-ρ)=rdLength n*(ρ*(1-ρ)) by ring,Real.sqrt_mul hn.le]
  field_simp [hρ.ne',hn.ne',hnS.ne']
  rw [Real.sq_sqrt hn.le]

/-- At every fixed macroscopic block T, the actual reversible killed
mean survival and the actual product-start normalized left-current span
positive-part expectation are asymptotically equal. The Brownian limit
of that current-span expectation is still a separate stochastic input. -/
theorem rd_actual_cubic_mean_survival_span_difference_tends_zero (d T:ℝ)(hd:0<d)(hT:0≤T):
    Tendsto (fun n:ℕ=>rdOneMarkMeanSurvival n d ((rdLength n)^3*T)-
      rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d ((rdLength n)^3*T))) atTop (𝓝 0):=by
  let ρ:=occDensity d
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε:=min (ρ/2) (δ*ρ/8)
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have hερ:ε<ρ:=(min_le_left _ _).trans_lt (by linarith)
  have hsmall:2*ε/ρ≤δ/4:=by
    apply (div_le_iff₀ hρ).mpr
    have H:ε≤δ*ρ/8:=min_le_right _ _
    linarith
  have hb:=rd_actual_cubic_path_concentration_tends_zero d ε T hd.le hε hT
  have ht:=rd_one_mark_tv_cost_tends_zero d hd
  have hsum:=ht.add hb
  simp only [add_zero] at hsum
  have hevent:=Metric.tendsto_nhds.mp hsum (δ/2) (by positivity)
  filter_upwards [hevent] with n hn
  have hh:=rd_actual_mean_survival_current_range_comparison n d ((rdLength n)^3*T) ε hd
    (mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT) hε hερ
  rw [Real.dist_eq,sub_zero] at hn ⊢
  change |(Real.sqrt (rdLength n*ρ*(1-ρ))/(2*ρ*rdLength n))+
    rdPoissonHit n d (rdAttemptTotalRate n d*(rdLength n^3*T)) (rdBadConfiguration n d ε)|<δ/2 at hn
  have hsumlt:=lt_of_le_of_lt (le_abs_self _) hn
  change |rdOneMarkMeanSurvival n d (rdLength n^3*T)-
    rdExpectation ρ (rdPoissonCurrentRangeSurvival n d (rdLength n^3*T))|<δ
  exact hh.trans_lt (by linarith)

#print axioms rd_one_mark_tv_cost_tends_zero
#print axioms rd_actual_cubic_mean_survival_span_difference_tends_zero
end RubinsteinDuke
