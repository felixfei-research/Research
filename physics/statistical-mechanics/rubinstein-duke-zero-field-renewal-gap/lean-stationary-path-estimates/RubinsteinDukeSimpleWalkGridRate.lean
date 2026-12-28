import RubinsteinDukeSimpleWalkIntervalLimits
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_walk_rate_identity (d w T:ℝ):
    -(rdWalkVariance d*T*(Real.pi/w)^2/2)= -(rdGaussianIntervalRate d w)*T:=by
  unfold rdWalkVariance rdGaussianIntervalRate
  ring

theorem rd_walk_grid_limit_lower (d T b w η:ℝ)(hd:0≤d)(hT:0≤T)(hb:0<b)(hw:0<w)(hwb:w<b)(hη:0<η)
    (r:ℕ)(hr:0<r)(z:ℝ)(hz:Tendsto (fun n=>rdWalkGridRangeMean n d T b r) atTop (𝓝 z)):
    (b-w)/b*Real.exp (-(rdGaussianIntervalRate d w)*T)≤
      z+2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4):=by
  let j:=fun n=>Nat.floor (w/2*rdWalkDen n)
  let W:=fun n=>2*j n
  let k:=fun n=>r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  have hW:Tendsto (fun n=>(W n:ℝ)/rdWalkDen n) atTop (𝓝 w):=by
    have H:=(tendsto_const_nhds (x:=(2:ℝ))).mul (rd_walk_floor_linear_limit (w/2) (by positivity))
    convert H using 1
    · funext n;dsimp [W,j];push_cast;ring
    · ring
  have hjpos:∀ᶠ n in atTop,0<j n:=by
    have H:=Metric.tendsto_nhds.mp (rd_walk_floor_linear_limit (w/2) (by positivity)) (w/4) (by positivity)
    filter_upwards [H] with n hn
    rw [Real.dist_eq] at hn
    change |(j n:ℝ)/rdWalkDen n-w/2|<w/4 at hn
    have hp:0<(j n:ℝ)/rdWalkDen n:=by linarith [neg_abs_le ((j n:ℝ)/rdWalkDen n-w/2)]
    have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    have hj:0<(j n:ℝ):=(div_pos_iff.mp hp).resolve_right (fun hh=>(not_lt_of_ge hD.le) hh.2) |>.1
    exact_mod_cast hj
  have HC:=rd_walk_cos_interval_limit k W (rdWalkVariance d*T) w hw
    (rd_walk_grid_count_scaling d T hd hT r hr) hW
  rw [rd_walk_rate_identity d w T] at HC
  have HCL:Tendsto (fun n=>(b-w)/b*Real.cos (Real.pi/(W n:ℝ))^(k n)) atTop
      (𝓝 ((b-w)/b*Real.exp (-(rdGaussianIntervalRate d w)*T))):=tendsto_const_nhds.mul HC
  have HZ:Tendsto (fun n=>rdWalkGridRangeMean n d T b r+2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4))
    atTop (𝓝 (z+2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4))):=(hz.add tendsto_const_nhds).add tendsto_const_nhds
  apply le_of_tendsto_of_tendsto HCL HZ
  filter_upwards [hjpos] with n hj
  have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
  have hjbound:2*(j n:ℝ)/rdWalkDen n≤w:=by
    apply (div_le_iff₀ hD).mpr
    have H:(j n:ℝ)≤w/2*rdWalkDen n:=Nat.floor_le (by positivity)
    linarith
  have H:=rd_walk_centered_lower_mean b w (rdWalkDen n) hb hw hwb hD (j n) (k n) hjbound
  have HS:rdSignSine (W n) (j n:ℤ)=1:=by
    have hW0:0<W n:=by dsimp [W];omega
    rw [rd_sign_sine_on_closed _ hW0 _ (by omega) (by dsimp [W];push_cast;omega)]
    have hj':(j n:ℝ)≠0:=by exact_mod_cast hj.ne'
    push_cast [W]
    rw [show Real.pi*(j n:ℝ)/(2*(j n:ℝ))=Real.pi/2 by field_simp,Real.sin_pi_div_two]
  change _*rdSignSine (W n) (j n:ℤ)≤_ at H
  rw [HS,mul_one] at H
  have H2:=rd_walk_grid_fraction_scaled_error n d T b η hd hT hb hη r hr
  change |rdWalkFullRangeMean (rdWalkDen n) b (k n)-_|≤_ at H2
  change (b-w)/b*Real.cos (Real.pi/(W n:ℝ))^(k n)≤rdWalkGridRangeMean n d T b r+2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4)
  change (b-w)/b*Real.cos (Real.pi/(W n:ℝ))^(k n)≤_ at H
  linarith [(le_abs_self _).trans H2]

theorem rd_walk_grid_limit_upper (d T b s p η:ℝ)(hd:0≤d)(hT:0≤T)(hb:0<b)(hs:0<s)(hp:0<p)(hη:0<η)
    (r:ℕ)(hr:0<r)(N:ℕ)(hN:b≤(N:ℝ)*s)(z:ℝ)(hz:Tendsto (fun n=>rdWalkGridRangeMean n d T b r) atTop (𝓝 z)):
    z≤ ((N:ℝ)+1)/Real.sin (Real.pi*p/(b+s+2*p))*Real.exp (-(rdGaussianIntervalRate d (b+s+2*p))*T)+
      2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4):=by
  let q:=fun n=>Nat.ceil (p*rdWalkDen n)
  let W:=fun n=>Nat.ceil ((b+s)*rdWalkDen n)+3+2*q n
  let k:=fun n=>r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  let B:=b+s+2*p
  have hB:0<B:=by dsimp [B];positivity
  have hq:Tendsto (fun n=>(q n:ℝ)/rdWalkDen n) atTop (𝓝 p):=rd_walk_ceil_linear_limit p hp.le
  have hW:Tendsto (fun n=>(W n:ℝ)/rdWalkDen n) atTop (𝓝 B):=by
    have H:=(rd_walk_ceil_linear_limit (b+s) (by positivity)).add
      ((tendsto_const_nhds (x:=(3:ℝ))).mul rd_walk_inv_den_limit) |>.add
       ((tendsto_const_nhds (x:=(2:ℝ))).mul hq)
    convert H using 1
    · funext n;dsimp [W,q];push_cast;ring
    · dsimp [B];ring
  have hα:0<Real.sin (Real.pi*p/B):=by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    apply (div_lt_iff₀ hB).mpr
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    dsimp [B];linarith
  have Hsin:Tendsto (fun n=>Real.sin (Real.pi*(q n:ℝ)/(W n:ℝ))) atTop (𝓝 (Real.sin (Real.pi*p/B))):=by
    have H:=(tendsto_const_nhds (x:=Real.pi)).mul hq |>.div hW hB.ne'
    apply (Real.continuous_sin.continuousAt.tendsto.comp H).congr
    intro n
    have hD:rdWalkDen n≠0:=by unfold rdWalkDen;positivity
    have hWn:(W n:ℝ)≠0:=by exact_mod_cast (show W n≠0 by dsimp [W];omega)
    dsimp
    congr 1
    field_simp
  have HC:=rd_walk_cos_interval_limit k W (rdWalkVariance d*T) B hB
    (rd_walk_grid_count_scaling d T hd hT r hr) hW
  rw [rd_walk_rate_identity d B T] at HC
  have HCL:Tendsto (fun n=>((N:ℝ)+1)*(Real.cos (Real.pi/(W n:ℝ)))^(k n)/
      Real.sin (Real.pi*(q n:ℝ)/(W n:ℝ))) atTop
      (𝓝 (((N:ℝ)+1)/Real.sin (Real.pi*p/B)*Real.exp (-(rdGaussianIntervalRate d B)*T))):=by
    convert ((tendsto_const_nhds (x:=((N:ℝ)+1))).mul HC).div Hsin hα.ne' using 1
    ring
  have HH:= (HCL.add (tendsto_const_nhds (x:=2*η/b))).add (tendsto_const_nhds (x:=3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4)))
  apply le_of_tendsto_of_tendsto hz HH
  filter_upwards with n
  have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
  have hq0:0<q n:=by
    have H:0<p*rdWalkDen n:=mul_pos hp hD
    have H1:=Nat.le_ceil (p*rdWalkDen n)
    exact_mod_cast (show 0<(q n:ℝ) from H.trans_le H1)
  have H:=rd_walk_cover_interval_mean_upper b s (rdWalkDen n) hb hs hD N (k n) (q n) hN hq0 (by omega)
  have H2:=rd_walk_grid_fraction_scaled_error n d T b η hd hT hb hη r hr
  change |rdWalkFullRangeMean (rdWalkDen n) b (k n)-_|≤_ at H2
  change _≤((N:ℝ)+1)*Real.cos (Real.pi/(W n:ℝ))^(k n)/Real.sin (Real.pi*(q n:ℝ)/(W n:ℝ)) at H
  linarith [neg_abs_le (rdWalkFullRangeMean (rdWalkDen n) b (k n)-rdWalkGridRangeMean n d T b r)]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_limit_lower
#print axioms RubinsteinDuke.rd_walk_grid_limit_upper
