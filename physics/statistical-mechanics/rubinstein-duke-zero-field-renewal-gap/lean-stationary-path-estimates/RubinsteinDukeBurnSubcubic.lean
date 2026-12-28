import RubinsteinDukeWorstSpan
open Filter Asymptotics
open scoped Topology
namespace RubinsteinDuke

theorem rd_occupancy_burn_in_nonnegative (n:ℕ):0≤rdOccupancyBurnIn n:=by
  unfold rdOccupancyBurnIn
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0≤(n:ℝ) by positivity]))

/-- The actual logarithmic diffusive burn-in is strictly subcubic. -/
theorem rd_occupancy_burn_in_subcubic :
    Tendsto (fun n:ℕ=>rdOccupancyBurnIn n/(rdLength n)^3) atTop (𝓝 0):=by
  have hx:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog:Tendsto (fun n:ℕ=>Real.log ((n:ℝ)+2)/((n:ℝ)+2)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have hbound:Tendsto (fun n:ℕ=>16*(Real.log ((n:ℝ)+2)/((n:ℝ)+2))) atTop (𝓝 0):=by
    simpa using hlog.const_mul 16
  apply squeeze_zero' _ _ hbound
  · exact Eventually.of_forall (fun n=>div_nonneg (rd_occupancy_burn_in_nonnegative n) (pow_nonneg (rd_length_pos n).le _))
  · refine Eventually.of_forall (fun n=>?_ )
    let X:ℝ:=(n:ℝ)+2
    let L:ℝ:=rdLength n
    have hX:0<X:=by dsimp [X];positivity
    have hL:0<L:=rd_length_pos n
    have hX1:1≤X:=by dsimp [X];linarith [show 0≤(n:ℝ) by positivity]
    have hXL:X≤2*L:=by dsimp [X,L,rdLength];linarith [show 0≤(n:ℝ) by positivity]
    have HC:X^3≤(2*L)^3:=pow_le_pow_left₀ hX.le hXL 3
    have hlog0:0≤Real.log X:=Real.log_nonneg hX1
    change 2*X^2*Real.log X/L^3≤16*(Real.log X/X)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos hL _) hX).mpr
    have h:=mul_le_mul_of_nonneg_right HC hlog0
    nlinarith

theorem rd_occupancy_burn_in_tv_tends_zero :
    Tendsto (fun n:ℕ=>2/((n:ℝ)+2)) atTop (𝓝 0):=by
  have h:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi:=tendsto_inv_atTop_zero.comp h
  simpa [div_eq_mul_inv] using hi.const_mul (2:ℝ)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_occupancy_burn_in_subcubic
#print axioms RubinsteinDuke.rd_occupancy_burn_in_tv_tends_zero
