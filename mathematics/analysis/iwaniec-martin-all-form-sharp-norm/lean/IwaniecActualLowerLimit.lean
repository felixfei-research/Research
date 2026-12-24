import IwaniecActualLowerEnergy

/-! The sharp lower quotient of the actual planar cutoff fields
converges to p−1. The collar constants disappear after logarithmic
normalization; the denominator is eventually positive. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualLowerEpsilon (t : ℝ) : ℝ := Real.exp (-t)/2

theorem actual_lower_epsilon_log (t : ℝ) (ht : 0≤t) :
    0<actualLowerEpsilon t ∧ 2*actualLowerEpsilon t≤1 ∧
      Real.log (1/(2*actualLowerEpsilon t))=t := by
  have h1 : 0<Real.exp (-t) := Real.exp_pos _
  have h2 : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold actualLowerEpsilon
  refine ⟨by positivity,by linarith,?_⟩
  rw [show 2*(Real.exp (-t)/2)=Real.exp (-t) by ring,one_div,←Real.exp_neg,neg_neg,Real.log_exp]

theorem actual_lower_normalized_energy_limits (p : ℝ) (hp : 2<p) :
    Tendsto (fun t : ℝ=>actualLowerEnergyPlus (actualLowerEpsilon t) p/t) atTop
      (𝓝 (2*Real.pi*(1-actualLowerAlpha p)^p)) ∧
    Tendsto (fun t : ℝ=>actualLowerEnergyMinus (actualLowerEpsilon t) p/t) atTop
      (𝓝 (2*Real.pi*(1+actualLowerAlpha p)^p)) := by
  have helper (E : ℝ→ℝ) (c d : ℝ)
      (hE : ∀ t≥1,E t=2*Real.pi*(c*t+d)) :
      Tendsto (fun t : ℝ=>E t/t) atTop (𝓝 (2*Real.pi*c)) := by
    have h0 : Tendsto (fun t : ℝ=>d*t⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ=>t⁻¹) atTop (𝓝 0))
    have hh : Tendsto (fun t : ℝ=>2*Real.pi*(c+d*t⁻¹)) atTop (𝓝 (2*Real.pi*c)) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add h0)
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [hE t ht]
    field_simp [show t≠0 by linarith]
  constructor
  · apply helper _ _ (actualLowerCollarPlus p)
    intro t ht
    obtain ⟨hε,hε2,hL⟩ := actual_lower_epsilon_log t (by linarith)
    rw [(actual_lower_total_planar_energies _ p hε hε2 hp).1,hL]
  · apply helper _ _ (actualLowerCollarMinus p)
    intro t ht
    obtain ⟨hε,hε2,hL⟩ := actual_lower_epsilon_log t (by linarith)
    rw [(actual_lower_total_planar_energies _ p hε hε2 hp).2,hL]

theorem actual_lower_planar_ratio_limit (p : ℝ) (hp : 2<p) :
    (∀ᶠ t : ℝ in atTop,0<actualLowerEnergyPlus (actualLowerEpsilon t) p) ∧
    Tendsto (fun t : ℝ=>(actualLowerEnergyMinus (actualLowerEpsilon t) p/
        actualLowerEnergyPlus (actualLowerEpsilon t) p)^(1/p)) atTop (𝓝 (p-1)) := by
  let α := actualLowerAlpha p
  have ⟨hα0,hα1⟩ := actual_lower_alpha_bounds p hp
  have hc : 0<(1-α)^p := Real.rpow_pos_of_pos (by linarith only [hα1]) _
  have hc' : 0<2*Real.pi*(1-α)^p := by positivity
  obtain ⟨hPlus,hMinus⟩ := actual_lower_normalized_energy_limits p hp
  have hpos := hPlus.eventually (lt_mem_nhds hc')
  have hposE : ∀ᶠ t : ℝ in atTop,0<actualLowerEnergyPlus (actualLowerEpsilon t) p := by
    filter_upwards [hpos,eventually_ge_atTop (1:ℝ)] with t ht ht1
    have hh : 0<actualLowerEnergyPlus (actualLowerEpsilon t) p/t := ht
    exact (div_pos_iff.mp hh).resolve_right (fun h=>by linarith [h.2]) |>.1
  refine ⟨hposE,?_⟩
  have hQuot := hMinus.div hPlus hc'.ne'
  have he : (2*Real.pi*(1+α)^p)/(2*Real.pi*(1-α)^p)=((1+α)/(1-α))^p := by
    rw [Real.div_rpow (by linarith only [hα0] : 0≤1+α) (by linarith only [hα1] : 0≤1-α)]
    field_simp [Real.pi_ne_zero,hc.ne']
  have hLimQ : Tendsto (fun t : ℝ=>actualLowerEnergyMinus (actualLowerEpsilon t) p/
        actualLowerEnergyPlus (actualLowerEpsilon t) p) atTop
      (𝓝 (((1+α)/(1-α))^p)) := by
    have hQuot' : Tendsto (fun t : ℝ=>(actualLowerEnergyMinus (actualLowerEpsilon t) p/t)/
      (actualLowerEnergyPlus (actualLowerEpsilon t) p/t)) atTop (𝓝 (((1+α)/(1-α))^p)) := by
      exact he ▸ hQuot
    apply hQuot'.congr'
    filter_upwards [hposE,eventually_ge_atTop (1:ℝ)] with t ht ht1
    field_simp [ht.ne',show t≠0 by linarith]
  have hBase : 0≤(1+α)/(1-α) := div_nonneg (by linarith only [hα0]) (by linarith only [hα1])
  have hPow := (Real.continuous_rpow_const (show 0≤1/p by positivity)).tendsto
    (((1+α)/(1-α))^p)
  have hRoot := hPow.comp hLimQ
  have hRootVal : ((((1+α)/(1-α))^p)^(1/p))=p-1 := by
    rw [←Real.rpow_mul hBase,show p*(1/p)=1 by field_simp [show p≠0 by linarith],Real.rpow_one]
    unfold α actualLowerAlpha
    field_simp [show p≠0 by linarith]
    <;> ring
  rw [hRootVal] at hRoot
  exact hRoot

#print axioms IwaniecMartin.actual_lower_epsilon_log
#print axioms IwaniecMartin.actual_lower_normalized_energy_limits
#print axioms IwaniecMartin.actual_lower_planar_ratio_limit
end IwaniecMartin
