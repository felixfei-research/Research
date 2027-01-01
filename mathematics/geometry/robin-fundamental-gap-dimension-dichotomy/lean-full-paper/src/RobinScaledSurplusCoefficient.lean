import RobinLocalizedFrequencyLimit
import RobinCoreModeEndpointDecay
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1100000
def rationalSurplus (ρ d:ℝ):=d^2/(Real.sqrt (1+(ρ*d)^2)+1)
theorem rational_surplus_eq {ρ d:ℝ} (hρ:ρ≠0) :
    (Real.sqrt (1+(ρ*d)^2)-1)/ρ^2=rationalSurplus ρ d := by
  have hS:=Real.sq_sqrt (show 0≤1+(ρ*d)^2 by positivity)
  have hR:0<Real.sqrt (1+(ρ*d)^2)+1:=by positivity
  unfold rationalSurplus
  field_simp [hρ,hR.ne']
  rw [show (ρ*d)^2=ρ^2*d^2 by ring] at hS
  nlinarith only [hS]
theorem rational_surplus_bound (ρ d:ℝ):0≤rationalSurplus ρ d ∧ rationalSurplus ρ d≤d^2/2 := by
  have hS:1≤Real.sqrt (1+(ρ*d)^2):=by exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (ρ*d)])
  unfold rationalSurplus
  exact ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)⟩
theorem rational_surplus_limit {ρ d:ℕ→ℝ} {a:ℝ}
    (hρ:Tendsto ρ atTop (𝓝 0)) (hd:Tendsto d atTop (𝓝 a)) :
    Tendsto (fun n=>rationalSurplus (ρ n) (d n)) atTop (𝓝 (a^2/2)) := by
  have h1:=((hρ.mul hd).pow 2).const_add 1
  have h2:= (Real.continuous_sqrt.continuousAt.tendsto.comp h1).add_const 1
  have H: Tendsto (fun n=>(d n)^2/(Real.sqrt (1+(ρ n*d n)^2)+1)) atTop (𝓝 (a^2/(Real.sqrt (1+(0*a)^2)+1))):=
    (hd.pow 2).div h2 (by norm_num)
  norm_num [rationalSurplus] at H ⊢
  exact H
theorem moving_mode_endpoint_linear_bound {p H:ℝ} (hp:0<p) (hH:1/2≤H) :
    0≤p*cos (evenRoot (p*H/2)) ∧ p*cos (evenRoot (p*H/2))≤4*(1+π/2) := by
  let η:=p*H/2
  have hη:0<η:=by dsimp [η];positivity
  have h:=even_root_boundary_decay hη
  have hP:p≤4*(1+η):=by dsimp [η];nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hH)]
  exact ⟨mul_nonneg hp.le h.1,(mul_le_mul_of_nonneg_right hP h.1).trans (by nlinarith [h.2])⟩
#print axioms rational_surplus_eq
#print axioms rational_surplus_bound
#print axioms rational_surplus_limit
#print axioms moving_mode_endpoint_linear_bound
end RobinFull
