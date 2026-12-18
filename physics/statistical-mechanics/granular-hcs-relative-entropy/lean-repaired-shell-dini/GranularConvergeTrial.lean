import GranularRepair

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

theorem weight2_le_third (v : Vel) : weight2 v≤2*weight3 v := by
  unfold weight2 weight3
  by_cases h : ‖v‖≤1
  · have h' := pow_le_one₀ (norm_nonneg v) h (n:=2)
    nlinarith only [h',show 0≤‖v‖^3 by positivity]
  · have h' := pow_le_pow_right₀ (le_of_not_ge h) (show 2≤3 by decide)
    nlinarith only [h',show 0≤‖v‖^3 by positivity]

theorem ThirdMomentProfile.second {f : Vel→ℝ} (hf : ThirdMomentProfile f) :
    secondMomentIntegrable volume f := by
  refine (hf.third.const_mul (2:ℝ)).mono' (by have := hf.meas; unfold weight2; fun_prop)
    (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold weight2; positivity)]
  have h := mul_le_mul_of_nonneg_left (weight2_le_third x) (abs_nonneg (f x))
  change _ ≤ 2*(|f x| *weight3 x)
  linarith only [h]

theorem weighted_add_bound {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    weightedNorm volume (f+g)≤weightedNorm volume f+weightedNorm volume g := by
  unfold weightedNorm
  rw [← integral_add hf.second hg.second]
  apply integral_mono (hf.add hg).second (hf.second.add hg.second)
  intro v
  change |f v+g v| *weight2 v≤|f v| *weight2 v+|g v| *weight2 v
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by unfold weight2; positivity)

theorem weighted_smul (f : Vel→ℝ) (a : ℝ) :
    weightedNorm volume (a•f)=|a| * weightedNorm volume f := by
  unfold weightedNorm
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc,integral_const_mul]

theorem weighted_dilate (η : Vel→ℝ) (hη : ThirdMomentProfile η)
    (hN : ∀ v,0≤η v) (R : ℝ) (hR : 0<R) :
    weightedNorm volume (dilate R η)=moment 0 η + R^2*moment 2 η := by
  unfold weightedNorm
  have hN' (v) : 0≤dilate R η v := by unfold dilate; have := hN (R⁻¹ • v); positivity
  simp_rw [abs_of_nonneg (hN' _)]
  unfold weight2
  simp_rw [mul_add,mul_one]
  rw [integral_add (density_integrable (hη.dilate R hR)) (moment_integrable (hη.dilate R hR) (by decide))]
  change (∫ v, dilate R η v)+moment 2 (dilate R η)=_
  rw [← moment_zero]
  change moment 0 (dilate R η)+moment 2 (dilate R η)=_
  rw [moment_dilate hR,moment_dilate hR,pow_zero,one_mul]

theorem repaired_trial_L2 (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    {f ρ₀ ρ₁ η : Vel→ℝ} (hf : ThirdMomentProfile f) (h₀ : ThirdMomentProfile ρ₀)
    (h₁ : ThirdMomentProfile ρ₁) (hη : ThirdMomentProfile η) (hN : ∀ v,0≤η v)
    (M : ℝ) :
    Tendsto (fun j => weightedNorm volume (repairedTrial f ρ₀ ρ₁ η (R j) M-f)) atTop (𝓝 0) := by
  let l₀ (j) := γ₀ ρ₀ ρ₁ η (R j) M
  let l₁ (j) := γ₁ ρ₀ ρ₁ η (R j) M
  let S j := dilate (R j) η
  let p j := M/(R j)^3
  have hR0 (j) : 0<R j := zero_lt_one.trans_le (hR j)
  obtain ⟨hγ₀,hγ₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η M R hR0 hRt
  have hbound j : weightedNorm volume (repairedTrial f ρ₀ ρ₁ η (R j) M-f)≤
      |l₀ j| *weightedNorm volume ρ₀+|l₁ j| *weightedNorm volume ρ₁+
        |M| * (moment 0 η*((R j)⁻¹)^3+moment 2 η*(R j)⁻¹) := by
    have he : repairedTrial f ρ₀ ρ₁ η (R j) M - f = l₀ j • ρ₀ + l₁ j • ρ₁ + p j • S j := by
      unfold repairedTrial trial core l₀ l₁ p S
      ext v
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (weighted_add_bound ((h₀.smul _).add (h₁.smul _)) ((hη.dilate _ (hR0 j)).smul _)).trans ?_
    refine (add_le_add_right (weighted_add_bound (h₀.smul _) (h₁.smul _)) _).trans_eq ?_
    rw [weighted_smul,weighted_smul,weighted_smul,weighted_dilate η hη hN (R j) (hR0 j)]
    dsimp [p]
    rw [abs_div,abs_of_pos (pow_pos (hR0 j) _)]
    field_simp [(hR0 j).ne']
    <;> ring
  apply squeeze_zero (fun _ => weighted_norm_nonneg _ _) hbound
  have hi := tendsto_inv_atTop_zero.comp hRt
  have hT := ((hi.pow 3).const_mul (moment 0 η)).add (hi.const_mul (moment 2 η))
  simpa [l₀,l₁,Function.comp_def] using
    (((hγ₀.abs.mul_const (weightedNorm volume ρ₀)).add
      (hγ₁.abs.mul_const (weightedNorm volume ρ₁))).add (hT.const_mul |M|))

theorem repaired_trial_pointwise (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    (f ρ₀ ρ₁ η : Vel→ℝ) (hS : ∀ v, ‖v‖<1 → η v=0) (M : ℝ) (v : Vel) :
    Tendsto (fun j => repairedTrial f ρ₀ ρ₁ η (R j) M v) atTop (𝓝 (f v)) := by
  have hR0 (j) : 0<R j := zero_lt_one.trans_le (hR j)
  obtain ⟨h₀,h₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η M R hR0 hRt
  have hh := (((tendsto_const_nhds : Tendsto (fun _ : ℕ => f v) atTop (𝓝 (f v))).add (h₀.mul_const (ρ₀ v))).add (h₁.mul_const (ρ₁ v)))
  apply (show Tendsto (fun j => f v+γ₀ ρ₀ ρ₁ η (R j) M*ρ₀ v+γ₁ ρ₀ ρ₁ η (R j) M*ρ₁ v)
    atTop (𝓝 (f v)) by simpa using hh).congr'
  filter_upwards [hRt.eventually_gt_atTop ‖v‖] with j hj
  have he : ‖(R j)⁻¹ • v‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hR0 j))]
    exact (inv_mul_lt_iff₀ (hR0 j)).mpr (by simpa using hj)
  simp [repairedTrial,trial,core,dilate, hS _ he]

end GranularLocal
