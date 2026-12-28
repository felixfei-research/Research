import RubinsteinDukeWeightedStationarySpan
open Filter
open scoped Topology
namespace RubinsteinDuke

/-- Remaining stochastic block comparisons are now formulated for
the actual resistance-weighted embedded martingale span. -/
def RDWeightedSpanBlockComparisons (d γ:ℝ):Prop:=
  (∀ δ:ℝ,0<δ→∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) ((occDensity d+ε)*rdLength n))≤
        C*Real.exp (-(γ-δ)*T)) ∧
  (∀ δ:ℝ,0<δ→∃ c:ℝ,0<c ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      c*Real.exp (-(γ+δ)*T)≤
      rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T)))

theorem rd_survival_blocks_from_weighted_span (d γ:ℝ)(hd:0<d)(h:RDWeightedSpanBlockComparisons d γ):
    RDSurvivalBlockComparisons d γ rdOccupancyBurnIn:=by
  constructor
  · intro δ hδ
    obtain ⟨ε,C,hε,hC,hUpper⟩:=h.1 δ hδ
    let e:=ε/3
    have he:0<e:=by positivity
    refine ⟨2*C,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    have hTn:∀ n:ℕ,0≤(rdLength n)^3*T:=fun n=>mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT0
    have hbad:=rd_actual_cubic_path_concentration_tends_zero d e T hd.le he hT0
    have htv:=rd_occupancy_burn_in_tv_tends_zero
    have herr:=(hbad.add hbad).add htv
    simp only [add_zero] at herr
    let A:=C*Real.exp (-(γ-δ)*T)
    have hA:0<A:=mul_pos hC (Real.exp_pos _)
    have HH:=Metric.tendsto_nhds.mp herr A hA
    filter_upwards [hUpper T hT,HH] with n hn hh p
    have H:=rd_worst_start_after_burn_span n d ((rdLength n)^3*T) e hd (hTn n) he.le p
    have HW:=
      (rd_stationary_weighted_span_threshold_transfer n d ((rdLength n)^3*T) e
      ((occDensity d+e)*rdLength n) hd.le (hTn n)).1
    have hK:(occDensity d+e)*rdLength n+2*e*rdLength n=(occDensity d+ε)*rdLength n:=by dsimp [e];ring
    rw [hK] at HW
    rw [Real.dist_eq,sub_zero] at hh
    change |(rdPoissonHit n d (rdAttemptTotalRate n d*((rdLength n)^3*T)) (rdBadConfiguration n d e)+
      rdPoissonHit n d (rdAttemptTotalRate n d*((rdLength n)^3*T)) (rdBadConfiguration n d e))+
      2/((n:ℝ)+2)|<A at hh
    have hh' := (le_abs_self _).trans_lt hh
    dsimp [A] at hh'
    linarith
  · intro δ hδ
    obtain ⟨c,hc,hLower⟩:=h.2 δ hδ
    refine ⟨c/2,by positivity,?_⟩
    intro T hT
    have Hdiff:=rd_actual_cubic_mean_survival_weighted_span_difference_tends_zero d T hd (zero_le_one.trans hT)
    let A:=c/2*Real.exp (-(γ+δ)*T)
    have hA:0<A:=mul_pos (by positivity) (Real.exp_pos _)
    have H:=Metric.tendsto_nhds.mp Hdiff A hA
    filter_upwards [hLower T hT,H] with n hn he
    rw [Real.dist_eq,sub_zero] at he
    dsimp [A] at he
    have hneg:-(c/2*Real.exp (-(γ+δ)*T))≤
      rdOneMarkMeanSurvival n d ((rdLength n)^3*T)-
      rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T)):=
      (neg_le_neg he.le).trans (neg_abs_le _)
    linarith

theorem rd_actual_full_signed_cubic_limit_from_weighted_span (d:ℝ)(hd:0<d)
    (h:RDWeightedSpanBlockComparisons d (Real.pi^2/(2*d))):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=
  rd_actual_full_signed_cubic_limit_from_survival d hd rdOccupancyBurnIn
    rd_occupancy_burn_in_nonnegative rd_occupancy_burn_in_subcubic
    (rd_survival_blocks_from_weighted_span d _ hd h)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_survival_blocks_from_weighted_span
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_limit_from_weighted_span
