import RubinsteinDukeGridBoundedTestLimit
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_complex_word_expectation_ofReal (n:ℕ)(d:ℝ)(k:ℕ)(F:List (RDAttempt n)→ℝ):
    rdComplexWordExpectation n d k (fun as=>(F as:ℂ))=(rdAttemptWordExpectation n d k F:ℂ):=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>
    simp only [rdComplexWordExpectation,rdAttemptWordExpectation,ih,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_div,rdAttemptProbability]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    unfold rdAttemptTotalRate
    ring

theorem rd_complex_stationary_word_ofReal (n:ℕ)(d:ℝ)(k:ℕ)
    (F:Finset (Fin (n+1))→List (RDAttempt n)→ℝ):
    rdComplexStationaryWordExpectation n d k (fun S as=>(F S as:ℂ))=
      (rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (F S)):ℂ):=by
  unfold rdComplexStationaryWordExpectation
  simp only [rd_complex_word_expectation_ofReal]
  change _=(↑(∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*rdAttemptWordExpectation n d k (F S)):ℂ)
  push_cast
  rfl

theorem rd_stationary_grid_survival_limit_exists (d T:ℝ)(hd:0<d)(hT:0≤T)(r:ℕ)(hr:0<r):
    ∃ z:ℝ,Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r))
      atTop (𝓝 z):=by
  let ρ:=occDensity d
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  let f:=rdGridPositivePartTest ρ
  obtain ⟨z,hz⟩:=rd_actual_grid_bounded_lipschitz_limit d T hd.le hT r hr f (2/ρ)
    (by positivity) (fun xs _=>rd_grid_positive_part_range ρ hρ xs)
    (fun xs ys hx hy=>rd_grid_positive_part_lipschitz ρ hρ xs ys (hx.trans hy.symm))
  have H:=Complex.continuous_re.continuousAt.tendsto.comp hz
  refine ⟨z.re,H.congr ?_⟩
  intro n
  change (rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))).re=_
  unfold rdComplexGridExpectation
  rw [rd_complex_stationary_word_ofReal,Complex.ofReal_re]
  unfold rdDeterministicGridRangeSurvival
  congr 1
  funext S
  congr 1
  funext as
  exact (rd_native_grid_range_test_exact d hd _ r S as).symm

/-- Actual stationary normalized deterministic-clock span survival
expectation has a limit. Fixed-grid Lipschitz tests and native grid
refinement suffice; its identification with Brownian range is separate. -/
theorem rd_stationary_deterministic_survival_limit_exists (d T:ℝ)(hd:0<d)(hT:0≤T):
    ∃ z:ℝ,Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T))
      atTop (𝓝 z):=by
  let u:=fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)
  have H:CauchySeq u:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r,hr,HG⟩:=rd_stationary_grid_fraction_refinement d T (ε/4) hd hT (by positivity)
    have HG':∀ᶠ n:ℕ in atTop,dist (u n) (rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r))<ε/4:=by
      simpa [u,Real.dist_eq] using HG r le_rfl
    obtain ⟨N,hN⟩:=eventually_atTop.mp HG'
    let v:=fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)
    obtain ⟨z,hz⟩:=rd_stationary_grid_survival_limit_exists d T hd hT r hr
    obtain ⟨J,hJ⟩:=Metric.cauchySeq_iff.mp hz.cauchySeq (ε/4) (by positivity)
    refine ⟨max N J,?_⟩
    intro m hm n hn
    have H1:=hN m (le_trans (le_max_left ..) hm)
    have H2:=hN n (le_trans (le_max_left ..) hn)
    have H3:=hJ m (le_trans (le_max_right ..) hm) n (le_trans (le_max_right ..) hn)
    have H4:=dist_triangle (u m) (v m) (u n)
    have H5:=dist_triangle (v m) (v n) (u n)
    rw [dist_comm (v n) (u n)] at H5
    change dist (u m) (v m)<ε/4 at H1
    change dist (u n) (v n)<ε/4 at H2
    change dist (v m) (v n)<ε/4 at H3
    linarith
  exact cauchySeq_tendsto_of_complete H

theorem rd_stationary_poisson_survival_limit_exists (d T:ℝ)(hd:0<d)(hT:0≤T):
    ∃ z:ℝ,Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T)))
      atTop (𝓝 z) ∧ Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T))
      atTop (𝓝 z):=by
  obtain ⟨z,hz⟩:=rd_stationary_deterministic_survival_limit_exists d T hd hT
  have H:=(rd_stationary_poisson_deterministic_range_limit d T hd hT).add hz
  simp only [sub_add_cancel,zero_add] at H
  exact ⟨z,H,hz⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_grid_survival_limit_exists
#print axioms RubinsteinDuke.rd_stationary_deterministic_survival_limit_exists
#print axioms RubinsteinDuke.rd_stationary_poisson_survival_limit_exists
