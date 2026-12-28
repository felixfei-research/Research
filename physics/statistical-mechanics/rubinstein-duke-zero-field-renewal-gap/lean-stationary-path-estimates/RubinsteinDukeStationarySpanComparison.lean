import RubinsteinDukePoissonSpanComparison
open Finset
namespace RubinsteinDuke

/-- The genuine stationary product-start rank-window law and the
current-range law differ only by the deterministic good-path error and
the actual stationary probability of hitting a bad occupation. -/
theorem rd_stationary_poisson_span_comparison (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0<ε)(hε':ε<occDensity d):
    |rdExpectation (occDensity d) (rdPoissonWindowSurvival n d t)-
      rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d t)|≤
    2*ε/occDensity d+rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=by
  let F:=rdPoissonWindowSurvival n d t
  let G:=rdPoissonCurrentRangeSurvival n d t
  let B:=rdPoissonWordHit n d t (rdBadConfiguration n d ε)
  let e:=2*ε/occDensity d
  let ρ:=occDensity d
  have hρ:=rdOccDensity_interval d hd.le
  have H:∀ S,|F S-G S|≤e+B S:=rd_poisson_word_mean_span_error n d t ε hd ht hε hε'
  have HF:∀ S,F S≤G S+(e+B S):=by intro S;have h:=(abs_le.mp (H S)).2;linarith
  have HG:∀ S,G S≤F S+(e+B S):=by intro S;have h:=(abs_le.mp (H S)).1;linarith
  have h1:=rdExpectation_mono ρ hρ.1 hρ.2 F (G+((fun _=>e)+B)) HF
  have h2:=rdExpectation_mono ρ hρ.1 hρ.2 G (F+((fun _=>e)+B)) HG
  have eE:rdExpectation (ι:=Fin (n+1)) ρ (fun _=>e)=e:=by
    rw [show (fun _:Finset (Fin (n+1))=>e)=e • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one ρ,mul_one]
  have bE:rdExpectation ρ B=rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=
    rd_stationary_poisson_word_hit_eq n d t hd.le ht _
  simp only [map_add,eE,bE] at h1 h2
  change |rdExpectation ρ F-rdExpectation ρ G|≤e+_
  rw [abs_le]
  constructor <;> linarith

/-- The actual reversible killed survival is controlled by a stationary
product-start positive-part current-range expectation and explicit errors.
This uses the exact discrete word law and Poisson mixture, not a presumed
continuous-time sample-path current FCLT. -/
theorem rd_actual_mean_survival_current_range_comparison (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0<ε)(hε':ε<occDensity d):
    |rdOneMarkMeanSurvival n d t-rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d t)|≤
    Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n)+
    2*ε/occDensity d+rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=by
  have H1:=rd_actual_mean_survival_poisson_window_tv n d t hd ht
  have H2:=rd_stationary_poisson_span_comparison n d t ε hd ht hε hε'
  have E:rdOneMarkMeanSurvival n d t-rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d t)=
    (rdOneMarkMeanSurvival n d t-rdExpectation (occDensity d) (rdPoissonWindowSurvival n d t))+
    (rdExpectation (occDensity d) (rdPoissonWindowSurvival n d t)-rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d t)):=by ring
  rw [E]
  exact (abs_add_le _ _).trans (by linarith)

theorem rd_actual_cubic_mean_survival_current_range_error (n:ℕ)(hn:1≤n)(d T ε:ℝ)(hd:0<d)(hT:0≤T)
    (hε:0<ε)(hε':ε<occDensity d):
    |rdOneMarkMeanSurvival n d ((rdLength n)^3*T)-
      rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d ((rdLength n)^3*T))|≤
    Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n)+
    2*ε/occDensity d+
    (1+rdAttemptTotalRate n d*(((n:ℝ)+1)^3*T))*6*
      Real.exp (-(rdConcentrationParameter ε*ε/4)*((n:ℝ)+1)):=by
  have ht:0≤(rdLength n)^3*T:=mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT
  have H:=rd_actual_mean_survival_current_range_comparison n d ((rdLength n)^3*T) ε hd ht hε hε'
  have C:=rd_actual_time_concentration n hn d ε T hd.le hε hT
  have HH:=add_le_add_left C (Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n)+2*ε/occDensity d)
  exact H.trans (by simpa [rdLength] using HH)

#print axioms rd_stationary_poisson_span_comparison
#print axioms rd_actual_mean_survival_current_range_comparison
#print axioms rd_actual_cubic_mean_survival_current_range_error
end RubinsteinDuke
