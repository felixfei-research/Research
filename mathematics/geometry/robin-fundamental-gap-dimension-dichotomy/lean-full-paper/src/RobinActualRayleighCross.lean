import RobinActualTopRayleigh
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
theorem scalar_quadratic_cross_zero {a b : ℝ} (ha : 0≤a)
    (h : ∀ t : ℝ,0≤a*t^2+2*b*t) : b=0 := by
  have H:=h (-b/(a+1))
  have Hpos : 0<(a+1)^2 := by positivity
  have H' := mul_nonneg H Hpos.le
  have he : (a*(-b/(a+1))^2+2*b*(-b/(a+1)))*(a+1)^2=-(a+2)*b^2 := by
    field_simp
    <;> ring
  rw [he] at H'
  by_contra hne
  have hp : 0<(a+2)*b^2 := mul_pos (by linarith) (sq_pos_of_ne_zero hne)
  linarith

theorem robin_rayleigh_cross (K : CenteredRegion dim) {β μ : ℝ}
    (hMax : ∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2)
    (x : RobinEnergySpace K β) (hx : robinTopRayleigh K β μ x)
    (y : RobinEnergySpace K β) :
    ⟪robinEnergyMass K β x,robinEnergyMass K β y⟫_ℝ=μ*⟪x.val,y.val⟫_ℝ := by
  let J := robinEnergyMass K β
  let a := μ*‖y‖^2-‖J y‖^2
  let b := μ*⟪x.val,y.val⟫_ℝ-⟪J x,J y⟫_ℝ
  have ha : 0≤a := sub_nonneg.mpr (hMax y)
  have hX : ‖J x‖^2=μ*‖x‖^2 := hx
  have h (t : ℝ) : 0≤a*t^2+2*b*t := by
    have H := hMax (x+t•y)
    change ‖J (x+t•y)‖^2≤μ*‖x.val+t•y.val‖^2 at H
    rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,
      norm_smul,norm_smul] at H
    simp only [Real.norm_eq_abs,mul_pow,sq_abs] at H
    change ‖J x‖^2=μ*‖x.val‖^2 at hX
    rw [hX] at H
    dsimp [a,b]
    change 0≤(μ*‖y.val‖^2-‖J y‖^2)*t^2+2*(μ*⟪x.val,y.val⟫_ℝ-⟪J x,J y⟫_ℝ)*t
    nlinarith
  exact (sub_eq_zero.mp (scalar_quadratic_cross_zero ha h)).symm

#print axioms scalar_quadratic_cross_zero
#print axioms robin_rayleigh_cross
end RobinFull
