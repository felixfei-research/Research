import RubinsteinDukeGaussianGridThresholdUpper
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdGaussianIntervalRate (d b:ℝ):ℝ:=
  Real.pi^2*occDensity d*(1-occDensity d)/b^2

theorem rd_gaussian_interval_rate_at_density (d:ℝ)(hd:0<d):
    rdGaussianIntervalRate d (occDensity d)=Real.pi^2/(2*d):=by
  unfold rdGaussianIntervalRate occDensity
  field_simp
  ring

/-- External comparator data are exclusively Gaussian increment Fourier
integration, continuum grid refinement, and Gaussian interval survival
rate bounds (e.g. sine stopped martingale in intervals). No assertion
about actual microscopic dynamics, distribution or gap is an input. -/
def RDGaussianRangeComparatorFacts (d:ℝ)(g:ℝ→ℝ→ℕ→ℝ)(G:ℝ→ℝ→ℝ):Prop:=
  (∀ b T:ℝ,0<b→0≤T→∀ r:ℕ,0<r→
    RDGaussianGridTestComparator d T r (rdGridPositivePartTest b) (2/b) (g b T r)) ∧
  (∀ b T:ℝ,0<b→0≤T→Tendsto (g b T) atTop (𝓝 (G b T))) ∧
  (∀ b ξ:ℝ,0<b→0<ξ→∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ T:ℝ,1≤T→
    c*Real.exp (-(rdGaussianIntervalRate d b+ξ)*T)≤G b T ∧
    G b T≤C*Real.exp (-(rdGaussianIntervalRate d b-ξ)*T))

theorem rd_deterministic_span_blocks_from_gaussian_comparator (d:ℝ)(hd:0<d)
    (g:ℝ→ℝ→ℕ→ℝ)(G:ℝ→ℝ→ℝ)(h:RDGaussianRangeComparatorFacts d g G):
    RDDeterministicSpanBlockComparisons d (Real.pi^2/(2*d)):=by
  let ρ:=occDensity d
  let γ:=Real.pi^2/(2*d)
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have hγ:0<γ:=by unfold γ;positivity
  have hγeq:rdGaussianIntervalRate d ρ=γ:=rd_gaussian_interval_rate_at_density d hd
  constructor
  · intro δ hδ
    have Hcont:ContinuousAt (rdGaussianIntervalRate d) ρ:=by
      unfold rdGaussianIntervalRate
      exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hρ.ne')
    have HC:=Metric.continuousAt_iff.mp Hcont (δ/4) (by positivity)
    obtain ⟨s,hs,hS⟩:=HC
    let b:=ρ+s/2
    have hb:0<b:=by unfold b;positivity
    have hbρ:ρ<b:=by unfold b;linarith
    have hbnear:dist b ρ<s:=by rw [Real.dist_eq];unfold b;rw [add_sub_cancel_left,abs_of_nonneg (show 0≤s/2 by positivity)];linarith
    have Hrate:=hS hbnear
    rw [Real.dist_eq,hγeq] at Hrate
    have hrate:γ-δ/2≤rdGaussianIntervalRate d b-δ/4:=by linarith [(neg_abs_le (rdGaussianIntervalRate d b-γ)),Hrate]
    let ε:=(b-ρ)/4
    let η:=(b-ρ)/16
    have hε:0<ε:=by unfold ε;exact div_pos (sub_pos.mpr hbρ) (by norm_num)
    have hη:0<η:=by unfold η;exact div_pos (sub_pos.mpr hbρ) (by norm_num)
    have hbκ:ρ+ε+4*η<b:=by unfold ε η;linarith
    let a:=b/(b-(ρ+ε+4*η))
    have ha:0<a:=div_pos hb (sub_pos.mpr hbκ)
    obtain ⟨c,C,hc,hC,hB⟩:=h.2.2 b (δ/4) hb (by positivity)
    refine ⟨ε,4*a*C,hε,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    let E:=C*Real.exp (-(γ-δ)*T)
    have hE:0<E:=by unfold E;positivity
    have Hupper:(G b T)≤E:=by
      refine (hB T hT).2.trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hrate hT0, mul_nonneg hδ.le hT0]
    have HG:∀ᶠ r:ℕ in atTop,g b T r≤2*E:=by
      have H:=Metric.tendsto_nhds.mp (h.2.1 b T hb hT0) E hE
      filter_upwards [H] with r hr
      rw [Real.dist_eq] at hr
      linarith [(le_abs_self _).trans_lt hr]
    have H:=rd_actual_deterministic_threshold_upper_from_grid_mean d T (ρ+ε) b η hd.le hT0 hb hη hbκ
      (g b T) (2*E) HG (h.1 b T hb hT0) (a*E) (by positivity)
    filter_upwards [H] with n hn
    change _≤a*(2*E)+a*E at hn
    change _≤4*a*C*Real.exp (-(γ-δ)*T)
    unfold E at hn
    nlinarith only [hn,mul_nonneg ha.le (mul_nonneg hC.le (Real.exp_pos (-(γ-δ)*T)).le)]
  · intro δ hδ
    obtain ⟨c,C,hc,hC,hB⟩:=h.2.2 ρ (δ/2) hρ (by positivity)
    refine ⟨c/2,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    have Hlower:c*Real.exp (-(γ+δ)*T)≤G ρ T:=by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le).trans (hB T hT).1
      rw [hγeq]
      nlinarith only [mul_nonneg hδ.le hT0]
    have Hcmp:∀ r:ℕ,∃ D:ℝ,0≤D ∧ (0<r→∀ K R δ N P,0<K→0<R→R≤K→0<δ→0<N→
       (∀ t∈P,t.2.length=r)→
       (∀ xs:List ℝ,xs.length=r→
          (rdSineBernsteinApprox r N K (rdGridPositivePartTest ρ) xs:ℂ)=rdFourierSum P xs)→
       ‖rdGaussianFourierPolynomialValue d T r P-(g ρ T r:ℂ)‖≤
          (r:ℝ)*(2*K*(2/ρ))*(δ+1/(4*δ*(N:ℝ)))+
          (r:ℝ)*(2/ρ)*(R^3/K^2)+D/R^4):=by
      intro r
      by_cases hr:0<r
      · obtain ⟨D,hD,hG⟩:=h.1 ρ T hρ hT0 r hr
        exact ⟨D,hD,fun _=>hG⟩
      · exact ⟨0,le_rfl,fun hh=>(hr hh).elim⟩
    choose D hD hcmp using Hcmp
    have HL:=(rd_actual_survival_mean_gaussian_comparator d T hd hT0 (g ρ T) (G ρ T)
      (h.2.1 ρ T hρ hT0) D hD
      (fun r N K R δ P hr hK hR hRK hδ hN hP hEq=>hcmp r hr K R δ N P hK hR hRK hδ hN hP hEq)).1
    let E:=c/2*Real.exp (-(γ+δ)*T)
    have hE:0<E:=by unfold E;positivity
    have H:=Metric.tendsto_nhds.mp HL E hE
    filter_upwards [H] with n hn
    rw [Real.dist_eq] at hn
    change E≤_
    unfold E at hn ⊢
    linarith [(neg_abs_le (rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)-G ρ T)),Hlower]

theorem rd_actual_full_signed_cubic_from_gaussian_comparator (d:ℝ)(hd:0<d)
    (g:ℝ→ℝ→ℕ→ℝ)(G:ℝ→ℝ→ℝ)(h:RDGaussianRangeComparatorFacts d g G):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=
  rd_actual_full_signed_cubic_limit_from_deterministic_span d hd
    (rd_deterministic_span_blocks_from_gaussian_comparator d hd g G h)

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_gaussian_interval_rate_at_density
#print axioms RubinsteinDuke.rd_deterministic_span_blocks_from_gaussian_comparator
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_from_gaussian_comparator
