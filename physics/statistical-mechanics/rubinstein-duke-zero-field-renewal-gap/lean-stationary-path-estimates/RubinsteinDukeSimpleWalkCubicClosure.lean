import RubinsteinDukeSimpleWalkGridRate
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_grid_test_density_exact (n:ℕ)(d T:ℝ)(hd:0<d)(r:ℕ):
    rdStationaryGridTestExpectation n d T r (rdGridPositivePartTest (occDensity d))=
      rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r):=by
  unfold rdStationaryGridTestExpectation rdDeterministicGridRangeSurvival
  congr 1
  funext S
  congr 1
  funext as
  exact (rd_native_grid_range_test_exact d hd _ r S as).symm

theorem rd_walk_grid_error_arbitrarily_small (d T b ξ:ℝ)(hb:0<b)(hξ:0<ξ):
    ∃ η:ℝ,0<η ∧ ∃ r₀:ℕ,0<r₀ ∧ ∀ r≥r₀,
      2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4)≤ξ:=by
  let η:=ξ*b/8
  have hη:0<η:=by positivity
  let r₀:=Nat.ceil (6*(rdWalkVariance d*T)^2/(ξ*η^4))+1
  have hr₀:0<r₀:=by dsimp [r₀];omega
  refine ⟨η,hη,r₀,hr₀,?_⟩
  intro r hr
  have hr':0<(r:ℝ):=by exact_mod_cast hr₀.trans_le hr
  have hceil:6*(rdWalkVariance d*T)^2/(ξ*η^4)≤(r:ℝ):=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hr)
  have hQ:3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4)≤ξ/2:=by
    have H:6*(rdWalkVariance d*T)^2≤(r:ℝ)*(ξ*η^4):=(div_le_iff₀ (by positivity)).mp hceil
    apply (div_le_iff₀ (mul_pos hr' (pow_pos hη _))).mpr
    nlinarith only [H]
  have he:2*η/b=ξ/4:=by dsimp [η];field_simp;ring
  rw [he]
  linarith

/-- The deterministic-clock native span block comparisons are proved
without any external Brownian, Gaussian measure or stochastic process
convergence premise, by an explicitly calibrated finite symmetric walk,
its sine eigenfunction, finite interval covers, Fourier comparison and
maximal fourth-moment grid refinement. -/
theorem rd_actual_deterministic_span_blocks_unconditional (d:ℝ)(hd:0<d):
    RDDeterministicSpanBlockComparisons d (Real.pi^2/(2*d)):=by
  let ρ:=occDensity d
  let γ:=Real.pi^2/(2*d)
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have hγeq:rdGaussianIntervalRate d ρ=γ:=rd_gaussian_interval_rate_at_density d hd
  have Hcont:ContinuousAt (rdGaussianIntervalRate d) ρ:=by
    unfold rdGaussianIntervalRate
    exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hρ.ne')
  constructor
  · intro δ hδ
    obtain ⟨u,hu,hU⟩:=Metric.continuousAt_iff.mp Hcont (δ/2) (by positivity)
    let t:=u/8
    let b:=ρ+t
    let s:=t
    let p:=t
    let B:=b+s+2*p
    let ε:=t/4
    let η₀:=t/16
    have ht:0<t:=by unfold t;positivity
    have hb:0<b:=by unfold b;positivity
    have hε:0<ε:=by unfold ε;positivity
    have hη₀:0<η₀:=by unfold η₀;positivity
    have hbκ:ρ+ε+4*η₀<b:=by dsimp [b,ε,η₀];linarith
    have hB:0<B:=by dsimp [B,s,p];positivity
    have hBnear:dist B ρ<u:=by rw [Real.dist_eq];dsimp [B,b,s,p,t];rw [show ρ+u/8+u/8+2*(u/8)-ρ=u/2 by ring,abs_of_pos (by positivity)];linarith
    have HR:=hU hBnear
    rw [Real.dist_eq,hγeq] at HR
    have hrate:γ-δ≤rdGaussianIntervalRate d B:=by linarith [neg_abs_le (rdGaussianIntervalRate d B-γ)]
    let N:=Nat.ceil (b/s)
    have hN:b≤(N:ℝ)*s:=(div_le_iff₀ ht).mp (Nat.le_ceil _)
    have hsin:0<Real.sin (Real.pi*p/B):=by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      apply (div_lt_iff₀ hB).mpr
      apply mul_lt_mul_of_pos_left _ Real.pi_pos
      dsimp [B,s,p];linarith
    let C:=((N:ℝ)+1)/Real.sin (Real.pi*p/B)
    let a:=b/(b-(ρ+ε+4*η₀))
    have hC:0<C:=by dsimp [C];positivity
    have ha:0<a:=div_pos hb (sub_pos.mpr hbκ)
    refine ⟨ε,4*a*C,hε,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    let E:=C*Real.exp (-(γ-δ)*T)
    have hE:0<E:=by dsimp [E];positivity
    have Hexp:C*Real.exp (-(rdGaussianIntervalRate d B)*T)≤E:=by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hrate hT0]
    obtain ⟨η,hη,r₀,hr₀,hR⟩:=rd_walk_grid_error_arbitrarily_small d T b (E/4) hb (by positivity)
    obtain ⟨r₁,hr₁,hRef⟩:=rd_stationary_grid_threshold_refinement d T η₀ (a*E/4)
      hd.le hT0 hη₀ (by positivity) (fun n=>(ρ+ε)*rdLength n)
    let r:=max r₀ r₁
    have hr:0<r:=hr₀.trans_le (le_max_left ..)
    obtain ⟨z,hz,hactual⟩:=rd_walk_grid_range_mean_limit_exists d T b hd.le hT0 hb r hr
    have Hupper:=rd_walk_grid_limit_upper d T b s p η hd.le hT0 hb ht ht hη r hr N hN z hz
    change z≤C*Real.exp (-(rdGaussianIntervalRate d B)*T)+_+_ at Hupper
    have HE:=hR r (le_max_left ..)
    have hzupper:z≤5*E/4:=by linarith
    have Hactual:=Metric.tendsto_nhds.mp hactual (E/4) (by positivity)
    filter_upwards [Hactual,hRef r (le_max_right ..)] with n hactual hn
    rw [Real.dist_eq] at hactual
    have HG:rdStationaryGridTestExpectation n d T r (rdGridPositivePartTest b)≤3*E/2:=by
      linarith [(le_abs_self _).trans_lt hactual]
    have Href:=hn.1
    rw [show (ρ+ε)*rdLength n+4*η₀*rdLength n=(ρ+ε+4*η₀)*rdLength n by ring] at Href
    have Hdom:=rd_stationary_grid_threshold_dominated n d T (ρ+ε+4*η₀) b hd.le hb hbκ r
    change _≤a*_ at Hdom
    have HGa:=mul_le_mul_of_nonneg_left HG ha.le
    change _≤4*a*C*Real.exp (-(γ-δ)*T)
    unfold E at *
    nlinarith only [Href,Hdom,HGa,mul_nonneg ha.le (mul_nonneg hC.le (Real.exp_pos (-(γ-δ)*T)).le)]
  · intro δ hδ
    obtain ⟨u,hu,hU⟩:=Metric.continuousAt_iff.mp Hcont (δ/2) (by positivity)
    let t:=min (u/2) (ρ/2)
    have ht:0<t:=lt_min (by positivity) (by positivity)
    let w:=ρ-t
    have hw:0<w:=by dsimp [w,t];linarith [min_le_right (u/2) (ρ/2)]
    have hwρ:w<ρ:=by unfold w;linarith
    have hwnear:dist w ρ<u:=by
      rw [Real.dist_eq];unfold w
      rw [show ρ-t-ρ= -t by ring,abs_neg,abs_of_pos ht]
      exact (min_le_left ..).trans_lt (by linarith)
    have HR:=hU hwnear
    rw [Real.dist_eq,hγeq] at HR
    have hrate:rdGaussianIntervalRate d w≤γ+δ:=by linarith [le_abs_self (rdGaussianIntervalRate d w-γ)]
    let c:=(ρ-w)/ρ
    have hc:0<c:=div_pos (sub_pos.mpr hwρ) hρ
    refine ⟨c/4,by positivity,?_⟩
    intro T hT
    have hT0:0≤T:=zero_le_one.trans hT
    let E:=c*Real.exp (-(γ+δ)*T)
    have hE:0<E:=by dsimp [E];positivity
    have Hexp:E≤c*Real.exp (-(rdGaussianIntervalRate d w)*T):=by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hrate hT0]
    obtain ⟨η,hη,r₀,hr₀,hR⟩:=rd_walk_grid_error_arbitrarily_small d T ρ (E/4) hρ (by positivity)
    obtain ⟨r₁,hr₁,hRef⟩:=rd_stationary_grid_fraction_refinement d T (E/4) hd hT0 (by positivity)
    let r:=max r₀ r₁
    have hr:0<r:=hr₀.trans_le (le_max_left ..)
    obtain ⟨z,hz,hactual⟩:=rd_walk_grid_range_mean_limit_exists d T ρ hd.le hT0 hρ r hr
    have Hlower:=rd_walk_grid_limit_lower d T ρ w η hd.le hT0 hρ hw hwρ hη r hr z hz
    change c*Real.exp (-(rdGaussianIntervalRate d w)*T)≤_ at Hlower
    have HE:=hR r (le_max_left ..)
    have hzlower:3*E/4≤z:=by linarith
    have Hactual:=Metric.tendsto_nhds.mp hactual (E/4) (by positivity)
    filter_upwards [Hactual,hRef r (le_max_right ..)] with n hactual hn
    rw [Real.dist_eq,rd_grid_test_density_exact n d T hd r] at hactual
    have HG:E/2≤rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r):=by
      linarith [neg_abs_le (rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)-z)]
    change c/4*Real.exp (-(γ+δ)*T)≤_
    unfold E at *
    linarith [neg_abs_le (rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)-
      rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r))]

theorem rd_actual_full_signed_cubic_limit_unconditional (d:ℝ)(hd:0<d):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=
  rd_actual_full_signed_cubic_limit_from_deterministic_span d hd (rd_actual_deterministic_span_blocks_unconditional d hd)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_deterministic_span_blocks_unconditional
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_limit_unconditional
