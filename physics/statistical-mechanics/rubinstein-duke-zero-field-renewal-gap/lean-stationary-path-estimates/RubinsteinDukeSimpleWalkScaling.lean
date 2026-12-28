import RubinsteinDukeSimpleWalkKilledBounds
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdWalkDen (n:ℕ):ℝ:=(n:ℝ)+1

noncomputable def rdWalkCount (s T:ℝ)(n:ℕ):ℕ:=Nat.floor (s*T*(rdWalkDen n)^2)

theorem rd_walk_den_atTop:Tendsto rdWalkDen atTop atTop:=by
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem rd_walk_inv_den_limit:Tendsto (fun n=>1/rdWalkDen n) atTop (𝓝 0):=by
  simpa [one_div] using tendsto_inv_atTop_zero.comp rd_walk_den_atTop

theorem rd_walk_count_scaling (s T:ℝ)(hs:0≤s)(hT:0≤T):
    Tendsto (fun n=>(rdWalkCount s T n:ℝ)/(rdWalkDen n)^2) atTop (𝓝 (s*T)):=by
  have h1:Tendsto (fun n=>1/(rdWalkDen n)^2) atTop (𝓝 0):=by
    simpa [one_div,pow_succ] using rd_walk_inv_den_limit.pow 2
  have H:Tendsto (fun n=>s*T-1/(rdWalkDen n)^2) atTop (𝓝 (s*T)):=by simpa using tendsto_const_nhds.sub h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards with n
    have hn:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    have HH:=Nat.lt_floor_add_one (s*T*(rdWalkDen n)^2)
    have HH':s*T*(rdWalkDen n)^2-1≤(rdWalkCount s T n:ℝ):=by unfold rdWalkCount;linarith
    apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
    have he:(s*T-1/(rdWalkDen n)^2)*(rdWalkDen n)^2=s*T*(rdWalkDen n)^2-1:=by field_simp
    rw [he]
    exact HH'
  · filter_upwards with n
    have hn:0<rdWalkDen n:=by unfold rdWalkDen;positivity
    exact (div_le_iff₀ (sq_pos_of_pos hn)).mpr (Nat.floor_le (by positivity))

theorem rd_cos_scaled_power_limit (s T:ℝ)(hs:0≤s)(hT:0≤T)(θ:ℕ→ℝ)(a:ℝ)
    (hθ:Tendsto θ atTop (𝓝 a)):
    Tendsto (fun n=>Real.cos (θ n/rdWalkDen n)^(rdWalkCount s T n)) atTop (𝓝 (Real.exp (-(s*T*a^2/2)))):=by
  let u:=fun n=>θ n/rdWalkDen n
  have hu:Tendsto u atTop (𝓝 0):=by
    simpa [u,div_eq_mul_inv,one_div] using hθ.mul rd_walk_inv_den_limit
  have hsmall:∀ᶠ n in atTop,|u n|≤1:=by
    have H:=Metric.tendsto_nhds.mp hu 1 (by norm_num)
    filter_upwards [H] with n hn
    simpa [Real.dist_eq] using hn.le
  have HC:=rd_walk_count_scaling s T hs hT
  have hE:Tendsto (fun n=>Real.exp (-((rdWalkCount s T n:ℝ)*(u n)^2/2))) atTop
      (𝓝 (Real.exp (-(s*T*a^2/2)))):=by
    have H: Tendsto (fun n=> -(((rdWalkCount s T n:ℝ)/(rdWalkDen n)^2)*(θ n)^2/2)) atTop
        (𝓝 (-(s*T*a^2/2))):=((HC.mul (hθ.pow 2)).div_const 2).neg
    apply (Real.continuous_exp.continuousAt.tendsto.comp H).congr
    intro n
    dsimp [u]
    congr 2
    ring
  have herror:Tendsto (fun n=>2*(rdWalkCount s T n:ℝ)*|u n|^3) atTop (𝓝 0):=by
    have H: Tendsto (fun n=>2*((rdWalkCount s T n:ℝ)/(rdWalkDen n)^2)*(|θ n|^3)*(1/rdWalkDen n)) atTop (𝓝 0):=by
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
  have H3:=rd_cos_power_gaussian_error (u n) h3 (rdWalkCount s T n)
  rw [Real.dist_eq] at h1 h2 ⊢
  simp only [sub_zero] at h2
  have H4:|Real.cos (u n)^rdWalkCount s T n-Real.exp (-(s*T*a^2/2))|≤
      |Real.cos (u n)^rdWalkCount s T n-Real.exp (-((rdWalkCount s T n:ℝ)*(u n)^2/2))|+
      |Real.exp (-((rdWalkCount s T n:ℝ)*(u n)^2/2))-Real.exp (-(s*T*a^2/2))|:=abs_sub_le _ _ _
  exact H4.trans_lt (by linarith [H3,(le_abs_self _).trans_lt h2])

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_count_scaling
#print axioms RubinsteinDuke.rd_cos_scaled_power_limit
