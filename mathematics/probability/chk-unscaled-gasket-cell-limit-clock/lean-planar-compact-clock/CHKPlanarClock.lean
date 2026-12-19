import CHKPlanarAsymptotic
import CHKOriginalData
open Set Filter Topology
open scoped ENNReal
namespace CHKClock

theorem log_scaled_nat_ratio {r : ℝ} (hr : 0<r) :
    Tendsto (fun l : ℕ => Real.log (r*l)/Real.log l) atTop (𝓝 1) := by
  have Hlog : Tendsto (fun l : ℕ => Real.log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 := tendsto_inv_atTop_zero.comp Hlog
  have hh := (h0.const_mul (Real.log r)).const_add (1:ℝ)
  have hh' : Tendsto (fun l : ℕ => 1+Real.log r*(Real.log l)⁻¹) atTop (𝓝 1) := by
    simpa using hh
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with l hl
  have hl1 : (1:ℝ)<l := by exact_mod_cast (show 1<l by omega)
  have hl0 : 0<(l:ℝ) := zero_lt_one.trans hl1
  have hlog : Real.log l ≠ 0 := (Real.log_pos hl1).ne'
  rw [Real.log_mul hr.ne' hl0.ne']
  field_simp
  ring

/-- The actual planar compact-cell clock of the stated normalization, from
the exact wedge capacity and the finite network trace calculation. -/
theorem compact_cell_clock_planar {r K : ℝ} (hr : 0<r) (hrSmall : r<1/8) (hK : 0≤K)
    (ρ e : ℕ→ℝ) (hρ : ∀ᶠ l in atTop,0<ρ l)
    (he : Tendsto e atTop (𝓝 0))
    (I : ∀ l≥1, PhysicalCellInput 2 l (r*l) (ρ l) (e l))
    (hTrial : ∀ᶠ R : ℝ in atTop, P1TrialGeometricBounds R K)
    (hRay : ∀ᶠ R : ℝ in atTop, ∀ u, grounded R u → coneEnergy u≠⊤ → PolarRayRules u 2 (R+1)) :
    Tendsto (fun l : ℕ => ρ l / Real.log l) atTop (𝓝 (3*Real.sqrt 3/Real.pi)) ∧
    Tendsto (fun l : ℕ => actualClock 2 ρ l * Real.log l) atTop
      (𝓝 (Real.pi/(3*Real.sqrt 3))) := by
  let q (l : ℕ) := if hl : 1≤l then
    let u : CellVertex 2 l→ℝ := (I l hl).u ∘ Subtype.val
    greenEnergy (physicalWeight 2 l (ρ l)) u u
    else 0
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)), Real.sqrt_nonneg (2:ℝ)]
  have hcoef : 0<1-Real.sqrt 2*r := by have h := mul_lt_mul_of_pos_right hs hr; linarith
  obtain ⟨N,hN⟩ := exists_nat_ge (1/(1-Real.sqrt 2*r))
  have hBoth : ∀ᶠ l in atTop,0≤q l ∧
      |2*(2:ℝ)/((2:ℝ)+1)-q l*(1-1/((2:ℝ)+1))|≤e l*q l ∧
      coneCapacity 2 (r*l)=ENNReal.ofReal (q l/(2*ρ l/((2:ℝ)+1))) := by
    filter_upwards [hρ,eventually_ge_atTop (1:ℕ),eventually_ge_atTop N] with l hl h1 hNL
    have hLL : (1:ℝ)/(1-Real.sqrt 2*r)≤l := hN.trans (by exact_mod_cast hNL)
    have hB := (div_le_iff₀ hcoef).mp hLL
    have hS : Real.sqrt 2*(r*l)+1≤(l:ℝ) := by linarith only [hB]
    have hR : r*l≤(l:ℝ) := by
      have hm := mul_nonneg (show 0≤1-r by linarith) (show (0:ℝ)≤(l:ℝ) by positivity)
      nlinarith only [hm]
    simpa [q,dif_pos h1] using physical_element (I l h1) (by positivity) hR hl hS
  have hq : Tendsto q atTop (𝓝 2) :=
    all_port_limit (by norm_num : 1≤(2:ℕ)) he (hBoth.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hR : Tendsto (fun l : ℕ => r*(l:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_natCast_atTop_atTop
  let A := Real.pi/Real.sqrt 3
  have hA : 0<A := div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have hC : Tendsto (fun l : ℕ => (coneCapacity 2 (r*l)).toReal*Real.log (r*l)) atTop (𝓝 A) :=
    (actual_planar_capacity_asymptotic hK hTrial hRay).comp hR
  have hQ := ((hq.const_mul ((3:ℝ)/2)).mul (log_scaled_nat_ratio hr)).div hC hA.ne'
  have hQ' : Tendsto (fun l : ℕ =>
    ((3:ℝ)/2 * q l * (Real.log (r*l)/Real.log l)) /
        ((coneCapacity 2 (r*l)).toReal*Real.log (r*l))) atTop
        (𝓝 (3*Real.sqrt 3/Real.pi)) := by
    convert hQ using 1
    unfold A
    field_simp
  have hRho : Tendsto (fun l : ℕ => ρ l / Real.log l) atTop
      (𝓝 (3*Real.sqrt 3/Real.pi)) := by
    apply hQ'.congr'
    have hposQ := hq.eventually_const_lt (show (0:ℝ)<2 by norm_num)
    filter_upwards [hBoth,hposQ,hρ,hR.eventually (eventually_gt_atTop (1:ℝ)),
      eventually_ge_atTop (2:ℕ)] with l hB hQp hρp hRl hL
    have hlog : Real.log (r*l) ≠ 0 := (Real.log_pos hRl).ne'
    have hl1 : (1:ℝ)<l := by exact_mod_cast (show 1<l by omega)
    have hlogl : Real.log l ≠ 0 := (Real.log_pos hl1).ne'
    rw [hB.2.2,ENNReal.toReal_ofReal (by positivity)]
    norm_num [show (2:ℝ)+1=3 by norm_num]
    field_simp
  refine ⟨hRho,?_⟩
  have hK2 := (gasket_choose_limit (by norm_num : 1≤(2:ℕ))).const_mul (2:ℝ)
  have hK2' : Tendsto (fun l : ℕ => 2*(((2+l-1).choose 2:ℝ)/(l:ℝ)^2)) atTop (𝓝 1) := by
    simpa using hK2
  have hLimit : 0 < 3*Real.sqrt 3/Real.pi := by positivity
  have hh := (hRho.mul hK2').inv₀ (show (3*Real.sqrt 3/Real.pi)*1≠0 by simp [hLimit.ne'])
  simp only [mul_one,inv_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),hρ] with l hl hp
  have hN : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have hlogl : Real.log l ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<l by omega))).ne'
  have hchoose : (0:ℝ)<((2+l-1).choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2≤2+l-1 by omega)
  change (ρ l/Real.log l*(2*(((2+l-1).choose 2:ℝ)/(l:ℝ)^2)))⁻¹ = actualClock 2 ρ l*Real.log l
  unfold actualClock
  field_simp
end CHKClock
