import RubinsteinDukeBurnSubcubic
open Filter
open scoped Topology
namespace RubinsteinDuke

/-- Remaining stochastic inputs in terms of the actual native unmarked
Poisson-word current span, not killed survival or a spectral rate.
For each positive rate slack the upper enlarged span threshold and
the lower normalized positive-part span mean have exponential
fixed-block bounds, with positive prefactors independent of T.
Each eventual quantifier is only for that fixed macroscopic T. -/
def RDSpanBlockComparisons (d γ:ℝ):Prop:=
  (∀ δ:ℝ,0<δ→∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      rdExpectation (occDensity d) (rdPoissonSpanThreshold n d ((rdLength n)^3*T) ((occDensity d+ε)*rdLength n))≤
        C*Real.exp (-(γ-δ)*T)) ∧
  (∀ δ:ℝ,0<δ→∃ c:ℝ,0<c ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      c*Real.exp (-(γ+δ)*T)≤
      rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d ((rdLength n)^3*T)))

/-- Quantitative RD estimates and actual concrete burn-in transfer the
remaining unmarked span comparisons into the needed killed survival
comparisons, without assuming a Brownian limit or eigenvalue equality. -/
theorem rd_survival_blocks_from_current_span (d γ:ℝ)(hd:0<d)(h:RDSpanBlockComparisons d γ):
    RDSurvivalBlockComparisons d γ rdOccupancyBurnIn:=by
  constructor
  · intro δ hδ
    obtain ⟨ε,C,hε,hC,hUpper⟩:=h.1 δ hδ
    refine ⟨2*C,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    have hTn:∀ n:ℕ,0≤(rdLength n)^3*T:=fun n=>mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT0
    have hbad:=rd_actual_cubic_path_concentration_tends_zero d ε T hd.le hε hT0
    have htv:=rd_occupancy_burn_in_tv_tends_zero
    have herr:=hbad.add htv
    simp only [add_zero] at herr
    let A:=C*Real.exp (-(γ-δ)*T)
    have hA:0<A:=mul_pos hC (Real.exp_pos _)
    have HH:=Metric.tendsto_nhds.mp herr A hA
    filter_upwards [hUpper T hT,HH] with n hn he p
    have H:=rd_worst_start_after_burn_span n d ((rdLength n)^3*T) ε hd (hTn n) hε.le p
    rw [Real.dist_eq,sub_zero] at he
    change |rdPoissonHit n d (rdAttemptTotalRate n d*((rdLength n)^3*T)) (rdBadConfiguration n d ε)+2/((n:ℝ)+2)|<A at he
    have he' := (le_abs_self _).trans_lt he
    dsimp [A] at he'
    linarith
  · intro δ hδ
    obtain ⟨c,hc,hLower⟩:=h.2 δ hδ
    refine ⟨c/2,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    have hdiff:=rd_actual_cubic_mean_survival_span_difference_tends_zero d T hd hT0
    let A:=c/2*Real.exp (-(γ+δ)*T)
    have hA:0<A:=mul_pos (by positivity) (Real.exp_pos _)
    have H:=Metric.tendsto_nhds.mp hdiff A hA
    filter_upwards [hLower T hT,H] with n hn he
    rw [Real.dist_eq,sub_zero] at he
    dsimp [A] at he
    have hneg:-(c/2*Real.exp (-(γ+δ)*T))≤
      rdOneMarkMeanSurvival n d ((rdLength n)^3*T)-
      rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d ((rdLength n)^3*T)):=
      (neg_le_neg he.le).trans (neg_abs_le _)
    linarith

/-- Complete physical finite-to-spectral and analytic passage from the
actual unmarked current-span fixed-block comparisons above. The only
new external stochastic premises are those comparisons; the concrete
burn-in, rank survival, finite spectrum and full signed gap reduction
are native Lean results. -/
theorem rd_actual_full_signed_cubic_limit_from_current_span (d:ℝ)(hd:0<d)
    (h:RDSpanBlockComparisons d (Real.pi^2/(2*d))):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=
  rd_actual_full_signed_cubic_limit_from_survival d hd rdOccupancyBurnIn
    rd_occupancy_burn_in_nonnegative rd_occupancy_burn_in_subcubic
    (rd_survival_blocks_from_current_span d _ hd h)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_survival_blocks_from_current_span
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_limit_from_current_span
