import GranularObstruction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def thirdWeightedDistance (f : Vel → ℝ) : ℝ :=
  ∫ v, |f v| *weight3 v

theorem thirdWeightedDistance_nonneg (f : Vel → ℝ) : 0 ≤ thirdWeightedDistance f :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (by unfold weight3; positivity)

theorem thirdWeightedDistance_add {f g : Vel → ℝ}
    (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    thirdWeightedDistance (f+g) ≤ thirdWeightedDistance f + thirdWeightedDistance g := by
  unfold thirdWeightedDistance
  rw [← integral_add hf.third hg.third]
  apply integral_mono (hf.add hg).third (hf.third.add hg.third)
  intro v
  change |f v+g v| *weight3 v ≤ |f v| *weight3 v+|g v| *weight3 v
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by unfold weight3; positivity)

theorem thirdWeightedDistance_smul (f : Vel → ℝ) (a : ℝ) :
    thirdWeightedDistance (a•f) = |a| *thirdWeightedDistance f := by
  unfold thirdWeightedDistance
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc,integral_const_mul]

theorem thirdWeightedDistance_dilate (η : Vel → ℝ) (hη : ThirdMomentProfile η)
    (hN : ∀ v,0≤η v) (R : ℝ) (hR : 0<R) :
    thirdWeightedDistance (dilate R η)=moment 0 η+R^3*moment 3 η := by
  unfold thirdWeightedDistance
  have hN' (v) : 0≤dilate R η v := by unfold dilate; have := hN (R⁻¹ • v); positivity
  simp_rw [abs_of_nonneg (hN' _)]
  unfold weight3
  simp_rw [mul_add,mul_one]
  rw [integral_add (density_integrable (hη.dilate R hR)) (moment_integrable (hη.dilate R hR) (by decide))]
  change (∫ v, dilate R η v)+moment 3 (dilate R η)=_
  rw [← moment_zero, moment_dilate hR,moment_dilate hR,pow_zero,one_mul]

theorem repaired_trial_third_bound (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    {g χ ρ₀ ρ₁ η : Vel→ℝ} (hg : ThirdMomentProfile g) (hχ : ThirdMomentProfile χ)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hN : ∀ v,0≤η v)
    {ε M : ℝ} (hε : 0≤ε) (hM : 0≤M) :
    ∀ b > ε*(thirdWeightedDistance χ+M*moment 3 η), ∀ᶠ j in atTop,
      thirdWeightedDistance (repairedTrial (g+ε•χ) ρ₀ ρ₁ η (R j) (M*ε)-g) < b := by
  let l₀ j := γ₀ ρ₀ ρ₁ η (R j) (M*ε)
  let l₁ j := γ₁ ρ₀ ρ₁ η (R j) (M*ε)
  let p j := (M*ε)/(R j)^3
  let F j := repairedTrial (g+ε•χ) ρ₀ ρ₁ η (R j) (M*ε)
  have hR0 j : 0<R j := zero_lt_one.trans_le (hR j)
  have hbound j : thirdWeightedDistance (F j-g) ≤
      ε*thirdWeightedDistance χ + |l₀ j| *thirdWeightedDistance ρ₀ +
        |l₁ j| *thirdWeightedDistance ρ₁ + p j*moment 0 η + M*ε*moment 3 η := by
    have he : F j-g = ε•χ + l₀ j•ρ₀+l₁ j•ρ₁+p j•dilate (R j) η := by
      ext v
      dsimp [F,l₀,l₁,p,repairedTrial,trial,core]
      ring
    rw [he]
    have hd := thirdWeightedDistance_add (((hχ.smul ε).add (h₀.smul (l₀ j))).add (h₁.smul (l₁ j)))
      ((hη.dilate _ (hR0 j)).smul (p j))
    have hpair := thirdWeightedDistance_add (hχ.smul ε) (h₀.smul (l₀ j))
    have htr := thirdWeightedDistance_add ((hχ.smul ε).add (h₀.smul (l₀ j))) (h₁.smul (l₁ j))
    have hpN : 0≤p j := div_nonneg (mul_nonneg hM hε) (pow_nonneg (hR0 j).le _)
    rw [thirdWeightedDistance_smul,abs_of_nonneg hpN,
      thirdWeightedDistance_dilate η hη hN (R j) (hR0 j)] at hd
    rw [thirdWeightedDistance_smul,thirdWeightedDistance_smul,abs_of_nonneg hε] at hpair
    rw [thirdWeightedDistance_smul] at htr
    have hpC : p j*(R j)^3 = M*ε := by dsimp [p]; field_simp [(hR0 j).ne']
    rw [mul_add,← mul_assoc (p j),hpC] at hd
    linarith only [hd,hpair,htr]
  obtain ⟨hγ₀,hγ₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η (M*ε) R hR0 hRt
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := (hRt.inv_tendsto_atTop.pow 3).const_mul (M*ε)
    simpa [p,div_eq_mul_inv,inv_pow] using h
  have ht : Tendsto (fun j => ε*thirdWeightedDistance χ+|l₀ j| *thirdWeightedDistance ρ₀+
      |l₁ j| *thirdWeightedDistance ρ₁+p j*moment 0 η+M*ε*moment 3 η)
      atTop (𝓝 (ε*(thirdWeightedDistance χ+M*moment 3 η))) := by
    have hseed : Tendsto (fun _ : ℕ => ε*thirdWeightedDistance χ) atTop
        (𝓝 (ε*thirdWeightedDistance χ)) := tendsto_const_nhds
    have h := ((((hseed.add (hγ₀.abs.mul_const (thirdWeightedDistance ρ₀))).add
      (hγ₁.abs.mul_const (thirdWeightedDistance ρ₁))).add (hp.mul_const (moment 0 η))).add_const
      (M*ε*moment 3 η))
    have he : ε*thirdWeightedDistance χ+M*ε*moment 3 η =
        ε*(thirdWeightedDistance χ+M*moment 3 η) := by ring
    simpa [l₀,l₁,he] using h
  intro b hb
  exact (ht.eventually_lt_const hb).mono fun j hj => (hbound j).trans_lt hj
end GranularLocal
