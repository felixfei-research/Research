import BGKDensity

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory
open scoped SchwartzMap

theorem schwartz_fourth_weight (g : 𝓢(ℝ,ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, ‖g x‖ ≤ C/(1+x^2)^2 := by
  let C := SchwartzMap.seminorm ℝ 0 0 g + 2*SchwartzMap.seminorm ℝ 2 0 g +
    SchwartzMap.seminorm ℝ 4 0 g
  refine ⟨C,by dsimp [C]; positivity,fun x => ?_⟩
  have H0 := SchwartzMap.norm_le_seminorm ℝ g x
  have H2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 x
  have H4 := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 4 x
  simp only [Real.norm_eq_abs, sq_abs, show |x|^4=x^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at H2 H4
  simp only [Real.norm_eq_abs] at H0 ⊢
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+x^2)^2)).mpr
  dsimp [C]
  nlinarith

theorem actual_finite_velocity_energy (g : 𝓢(ℝ,ℝ)) (y : ℝ) :
    Integrable (fun v => (1+v^2)*signedBranch g y v) := by
  obtain ⟨C,hC,H⟩ := schwartz_fourth_weight g
  let A := (1+2*|y|)^2*C
  have HA : 0≤A := by dsimp [A]; positivity
  have hi : Integrable (fun v : ℝ => A/(1+v^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
  apply hi.mono' (((by fun_prop : Measurable (fun v : ℝ => 1+v^2)).mul
    (signed_measurable g y)).aestronglyMeasurable)
  refine .of_forall fun v => ?_
  let s : ℝ := if v<0 then -1 else 1
  let w := s*Real.sqrt (2*(v^2/2-y))
  have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
  have B : 1+v^2 ≤ (1+2*|y|)*(1+w^2) :=
    energy_weight_transfer (abs_nonneg y) (v:=v) le_rfl hs
  have B2 : (1+v^2)^2 ≤ (1+2*|y|)^2*(1+w^2)^2 := by
    rw [←mul_pow]
    gcongr
  have HC : ‖g w‖ ≤ A/(1+v^2)^2 := (H w).trans (by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left B2 hC])
  change ‖(1+v^2)*g w‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ)≤1+v^2)]
  calc
    _ ≤ (1+v^2)*(A/(1+v^2)^2) := mul_le_mul_of_nonneg_left HC (by positivity)
    _ = A/(1+v^2) := by field_simp
end BGKEnergyOrbit
