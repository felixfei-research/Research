import RubinsteinDukeWeightedPoissonTransfer
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_stationary_weighted_span_fraction_comparison (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0<ε):
    |rdExpectation (occDensity d) (rdPoissonCurrentRangeSurvival n d t)-
      rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d t)|≤
    2*ε/occDensity d+rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=by
  let F:=rdPoissonCurrentRangeSurvival n d t
  let G:=rdPoissonWeightedRangeSurvival n d t
  let B:=rdPoissonWordHit n d t (rdBadConfiguration n d ε)
  let e:=2*ε/occDensity d
  let ρ:=occDensity d
  have hρ:=rdOccDensity_interval d hd.le
  have H:∀ S,|F S-G S|≤e+B S:=rd_poisson_weighted_span_fraction_comparison n d t ε hd ht hε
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

theorem rd_stationary_weighted_span_threshold_transfer (n:ℕ)(d t ε K:ℝ)(hd:0≤d)(ht:0≤t):
    rdExpectation (occDensity d) (rdPoissonSpanThreshold n d t K)≤
      rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d t (K+2*ε*rdLength n))+
      rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε) ∧
    rdExpectation (occDensity d) (rdPoissonWeightedSpanThreshold n d t K)≤
      rdExpectation (occDensity d) (rdPoissonSpanThreshold n d t (K+2*ε*rdLength n))+
      rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=by
  let ρ:=occDensity d
  let B:=rdPoissonWordHit n d t (rdBadConfiguration n d ε)
  have hρ:=rdOccDensity_interval d hd
  have bE:rdExpectation ρ B=rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε):=
    rd_stationary_poisson_word_hit_eq n d t hd ht _
  have h1:=rdExpectation_mono ρ hρ.1 hρ.2 (rdPoissonSpanThreshold n d t K)
    (rdPoissonWeightedSpanThreshold n d t (K+2*ε*rdLength n)+B)
    (fun S=>(rd_poisson_weighted_span_threshold_transfer n d t ε hd ht S K).1)
  have h2:=rdExpectation_mono ρ hρ.1 hρ.2 (rdPoissonWeightedSpanThreshold n d t K)
    (rdPoissonSpanThreshold n d t (K+2*ε*rdLength n)+B)
    (fun S=>(rd_poisson_weighted_span_threshold_transfer n d t ε hd ht S K).2)
  simp only [map_add,bE] at h1 h2
  exact ⟨h1,h2⟩

/-- The reversible killed survival and the actual resistance-weighted
martingale span positive-part expectation differ by o(1) at fixed cubic
time. This is a comparison of native Poisson-word laws, not a FCLT. -/
theorem rd_actual_cubic_mean_survival_weighted_span_difference_tends_zero (d T:ℝ)(hd:0<d)(hT:0≤T):
    Tendsto (fun n:ℕ=>rdOneMarkMeanSurvival n d ((rdLength n)^3*T)-
      rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))) atTop (𝓝 0):=by
  let ρ:=occDensity d
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have H:=rd_actual_cubic_mean_survival_span_difference_tends_zero d T hd hT
  have HW:Tendsto (fun n:ℕ=>rdExpectation ρ (rdPoissonCurrentRangeSurvival n d ((rdLength n)^3*T))-
      rdExpectation ρ (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let ε:=δ*ρ/8
    have hε:0<ε:=by positivity
    have he:2*ε/ρ=δ/4:=by dsimp [ε];field_simp [hρ.ne'];ring
    have hb:=rd_actual_cubic_path_concentration_tends_zero d ε T hd.le hε hT
    have HH:=Metric.tendsto_nhds.mp hb (δ/2) (by positivity)
    filter_upwards [HH] with n hn
    have ht:0≤(rdLength n)^3*T:=mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT
    have h:=rd_stationary_weighted_span_fraction_comparison n d ((rdLength n)^3*T) ε hd ht hε
    rw [Real.dist_eq,sub_zero] at hn ⊢
    change |rdPoissonHit n d (rdAttemptTotalRate n d*(rdLength n^3*T)) (rdBadConfiguration n d ε)|<δ/2 at hn
    change |rdExpectation ρ (rdPoissonCurrentRangeSurvival n d (rdLength n^3*T))-
      rdExpectation ρ (rdPoissonWeightedRangeSurvival n d (rdLength n^3*T))|<δ
    exact h.trans_lt (by rw [he];linarith [le_abs_self (rdPoissonHit n d (rdAttemptTotalRate n d*(rdLength n^3*T)) (rdBadConfiguration n d ε))])
  have HH:=H.add HW
  simp only [add_zero] at HH
  apply HH.congr
  intro n
  ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_weighted_span_fraction_comparison
#print axioms RubinsteinDuke.rd_stationary_weighted_span_threshold_transfer
#print axioms RubinsteinDuke.rd_actual_cubic_mean_survival_weighted_span_difference_tends_zero
