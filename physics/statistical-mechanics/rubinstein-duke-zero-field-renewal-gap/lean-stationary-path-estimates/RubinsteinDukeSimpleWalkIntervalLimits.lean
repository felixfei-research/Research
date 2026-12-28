import RubinsteinDukeSimpleWalkIntervalUpper
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_cos_arbitrary_count_limit (k:ℕ→ℕ)(v:ℝ)(HC:Tendsto (fun n=>(k n:ℝ)/(rdWalkDen n)^2) atTop (𝓝 v))(θ:ℕ→ℝ)(a:ℝ)
    (hθ:Tendsto θ atTop (𝓝 a)):
    Tendsto (fun n=>Real.cos (θ n/rdWalkDen n)^(k n)) atTop (𝓝 (Real.exp (-(v*a^2/2)))):=by
  let u:=fun n=>θ n/rdWalkDen n
  have hu:Tendsto u atTop (𝓝 0):=by
    simpa [u,div_eq_mul_inv,one_div] using hθ.mul rd_walk_inv_den_limit
  have hsmall:∀ᶠ n in atTop,|u n|≤1:=by
    have H:=Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [H] with n hn
    simpa [Real.dist_eq] using hn.le
  have hE:Tendsto (fun n=>Real.exp (-((k n:ℝ)*(u n)^2/2))) atTop
      (𝓝 (Real.exp (-(v*a^2/2)))):=by
    have H: Tendsto (fun n=> -(((k n:ℝ)/(rdWalkDen n)^2)*(θ n)^2/2)) atTop
        (𝓝 (-(v*a^2/2))):=((HC.mul (hθ.pow 2)).div_const 2).neg
    apply (Real.continuous_exp.continuousAt.tendsto.comp H).congr
    intro n
    dsimp [u]
    congr 2
    ring
  have herror:Tendsto (fun n=>2*(k n:ℝ)*|u n|^3) atTop (𝓝 0):=by
    have H: Tendsto (fun n=>2*((k n:ℝ)/(rdWalkDen n)^2)*(|θ n|^3)*(1/rdWalkDen n)) atTop (𝓝 0):=by
      simpa using (((tendsto_const_nhds.mul HC).mul (hθ.abs.pow 3)).mul rd_walk_inv_den_limit)
    apply H.congr
    intro n
    dsimp [u]
    rw [abs_div,abs_of_pos (by unfold rdWalkDen;positivity : 0<rdWalkDen n)]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H1:=Metric.tendsto_nhds.mp hE (ε/2) (by positivity)
  have H2:=Metric.tendsto_nhds.mp herror (ε/2) (by positivity)
  filter_upwards [H1,H2,hsmall] with n h1 h2 h3
  have H3:=rd_cos_power_gaussian_error (u n) h3 (k n)
  rw [Real.dist_eq] at h1 h2 ⊢
  simp only [sub_zero] at h2
  have H4:|Real.cos (u n)^k n-Real.exp (-(v*a^2/2))|≤
      |Real.cos (u n)^k n-Real.exp (-((k n:ℝ)*(u n)^2/2))|+
      |Real.exp (-((k n:ℝ)*(u n)^2/2))-Real.exp (-(v*a^2/2))|:=abs_sub_le _ _ _
  exact H4.trans_lt (by linarith [H3,(le_abs_self _).trans_lt h2])

theorem rd_walk_floor_linear_limit (w:ℝ)(hw:0≤w):
    Tendsto (fun n=>(Nat.floor (w*rdWalkDen n):ℝ)/rdWalkDen n) atTop (𝓝 w):=by
  have H:Tendsto (fun n=>w-1/rdWalkDen n) atTop (𝓝 w):=by simpa using tendsto_const_nhds.sub rd_walk_inv_den_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards with n
    have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    apply (le_div_iff₀ hD).mpr
    have E:(w-1/rdWalkDen n)*rdWalkDen n=w*rdWalkDen n-1:=by field_simp
    rw [E]
    linarith [Nat.lt_floor_add_one (w*rdWalkDen n)]
  · filter_upwards with n
    have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    exact (div_le_iff₀ hD).mpr (Nat.floor_le (mul_nonneg hw hD.le))

theorem rd_walk_ceil_linear_limit (w:ℝ)(hw:0≤w):
    Tendsto (fun n=>(Nat.ceil (w*rdWalkDen n):ℝ)/rdWalkDen n) atTop (𝓝 w):=by
  have H:Tendsto (fun n=>w+1/rdWalkDen n) atTop (𝓝 w):=by simpa using tendsto_const_nhds.add rd_walk_inv_den_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards with n
    have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    exact (le_div_iff₀ hD).mpr (Nat.le_ceil _)
  · filter_upwards with n
    have hD:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    apply (div_le_iff₀ hD).mpr
    have E:(w+1/rdWalkDen n)*rdWalkDen n=w*rdWalkDen n+1:=by field_simp
    rw [E]
    exact (Nat.ceil_lt_add_one (mul_nonneg hw hD.le)).le

theorem rd_walk_grid_count_scaling (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r):
    Tendsto (fun n=>((r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n:ℕ):ℝ)/(rdWalkDen n)^2)
      atTop (𝓝 (rdWalkVariance d*T)):=by
  have hr':(r:ℝ)≠0:=by exact_mod_cast hr.ne'
  have H:=(tendsto_const_nhds (x:=(r:ℝ))).mul (rd_walk_count_scaling (rdWalkVariance d) (T/(r:ℝ))
    (rd_walk_variance_nonnegative d hd) (div_nonneg hT (Nat.cast_nonneg _)))
  convert H using 1
  · funext n;push_cast;ring
  · field_simp

theorem rd_walk_cos_interval_limit (k W:ℕ→ℕ)(v w:ℝ)(hw:0<w)
    (hk:Tendsto (fun n=>(k n:ℝ)/(rdWalkDen n)^2) atTop (𝓝 v))
    (hW:Tendsto (fun n=>(W n:ℝ)/rdWalkDen n) atTop (𝓝 w)):
    Tendsto (fun n=>Real.cos (Real.pi/(W n:ℝ))^(k n)) atTop (𝓝 (Real.exp (-(v*(Real.pi/w)^2/2)))):=by
  let θ:=fun n=>Real.pi/((W n:ℝ)/rdWalkDen n)
  have Hθ:Tendsto θ atTop (𝓝 (Real.pi/w)):=tendsto_const_nhds.div hW hw.ne'
  apply (rd_cos_arbitrary_count_limit k v hk θ (Real.pi/w) Hθ).congr
  intro n
  dsimp [θ]
  congr 2
  have hD:rdWalkDen n≠0:=by unfold rdWalkDen;positivity
  by_cases h:(W n:ℝ)=0
  · simp [h]
  · field_simp

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_count_scaling
#print axioms RubinsteinDuke.rd_walk_cos_interval_limit
