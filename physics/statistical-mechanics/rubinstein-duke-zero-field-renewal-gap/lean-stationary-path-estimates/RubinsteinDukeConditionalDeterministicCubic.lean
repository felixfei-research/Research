import RubinsteinDukePoissonDeterministicSpanLimit
open Filter
open scoped Topology
namespace RubinsteinDuke

/-- Remaining span inputs can be taken entirely at explicit
deterministic floor(aL³T) count. No stochastic time-change input. -/
def RDDeterministicSpanBlockComparisons (d γ:ℝ):Prop:=
  (∀ δ:ℝ,0<δ→∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T ((occDensity d+ε)*rdLength n))≤
        C*Real.exp (-(γ-δ)*T)) ∧
  (∀ δ:ℝ,0<δ→∃ c:ℝ,0<c ∧ ∀ T:ℝ,1≤T→
    ∀ᶠ n:ℕ in atTop,
      c*Real.exp (-(γ+δ)*T)≤
      rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T))

theorem rd_poisson_span_blocks_from_deterministic (d γ:ℝ)(hd:0<d)(h:RDDeterministicSpanBlockComparisons d γ):
    RDWeightedSpanBlockComparisons d γ:=by
  constructor
  · intro δ hδ
    obtain ⟨ε,C,hε,hC,hUpper⟩:=h.1 δ hδ
    refine ⟨ε/2,2*C,by positivity,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    let A:=C*Real.exp (-(γ-δ)*T)
    have hA:0<A:=mul_pos hC (Real.exp_pos _)
    have H:=rd_stationary_poisson_deterministic_threshold_asymptotic d T (ε/4) A hd.le hT0
      (by positivity) hA (fun n=>(occDensity d+ε/2)*rdLength n)
    filter_upwards [hUpper T hT,H] with n hn HH
    have H1:=HH.1
    have hK:(occDensity d+ε/2)*rdLength n+2*(ε/4)*rdLength n=(occDensity d+ε)*rdLength n:=by ring
    rw [hK] at H1
    change _≤_+A at H1
    dsimp [A] at H1
    linarith
  · intro δ hδ
    obtain ⟨c,hc,hLower⟩:=h.2 δ hδ
    refine ⟨c/2,by positivity,?_⟩
    intro T hT
    have hdiff:=rd_stationary_poisson_deterministic_range_limit d T hd (zero_le_one.trans hT)
    let A:=c/2*Real.exp (-(γ+δ)*T)
    have hA:0<A:=mul_pos (by positivity) (Real.exp_pos _)
    have H:=Metric.tendsto_nhds.mp hdiff A hA
    filter_upwards [hLower T hT,H] with n hn he
    rw [Real.dist_eq,sub_zero] at he
    dsimp [A] at he
    have hneg:-(c/2*Real.exp (-(γ+δ)*T))≤
      rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))-
        rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T):=
          (neg_le_neg he.le).trans (neg_abs_le _)
    linarith

/-- Actual microscopic full signed cubic limit conditional only on
explicit deterministic-clock span block comparisons, with no separate
Poisson time-change, killed survival or spectral asymptotic input. -/
theorem rd_actual_full_signed_cubic_limit_from_deterministic_span (d:ℝ)(hd:0<d)
    (h:RDDeterministicSpanBlockComparisons d (Real.pi^2/(2*d))):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=
    rd_actual_full_signed_cubic_limit_from_weighted_span d hd
      (rd_poisson_span_blocks_from_deterministic d _ hd h)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_poisson_span_blocks_from_deterministic
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_limit_from_deterministic_span
