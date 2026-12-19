import GranularConvergeTrial
import GranularLocalEntropy

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def fastN (j : ℕ) : ℝ := (j:ℝ)+1
noncomputable def fastR (j : ℕ) : ℝ := (fastN j)^2
noncomputable def fastMass (j : ℕ) : ℝ := ((fastN j)^5)⁻¹
noncomputable def fastTrial (f ρ₀ ρ₁ η : Vel → ℝ) (j : ℕ) :=
  repairedTrial f ρ₀ ρ₁ η (fastR j) (fastN j)

lemma one_le_fastN (j : ℕ) : 1≤fastN j := by unfold fastN; linarith [Nat.cast_nonneg (α:=ℝ) j]
lemma fastN_pos (j : ℕ) : 0<fastN j := zero_lt_one.trans_le (one_le_fastN j)
lemma one_le_fastR (j : ℕ) : 1≤fastR j := one_le_pow₀ (one_le_fastN j)
lemma fastR_pos (j : ℕ) : 0<fastR j := zero_lt_one.trans_le (one_le_fastR j)
lemma fastMass_pos (j : ℕ) : 0<fastMass j := inv_pos.mpr (pow_pos (fastN_pos j) _)
lemma fastMass_le_one (j : ℕ) : fastMass j≤1 :=
  (inv_le_one₀ (pow_pos (fastN_pos j) _)).mpr (one_le_pow₀ (one_le_fastN j))

lemma fastMass_rpow (j : ℕ) : fastMass j=(fastR j)^(-(5:ℝ)/2) := by
  unfold fastMass fastR
  rw [← Real.rpow_natCast (fastN j) 2,← Real.rpow_mul (fastN_pos j).le]
  rw [show ((2:ℕ):ℝ)*(-(5:ℝ)/2)= -(5:ℝ) by norm_num, Real.rpow_neg (fastN_pos j).le]
  simp

lemma fastMass_exact (j : ℕ) : fastN j/(fastR j)^3=fastMass j := by
  unfold fastR fastMass
  field_simp [(fastN_pos j).ne']

lemma fastMass_energy (j : ℕ) : fastMass j*(fastR j)^2=(fastN j)⁻¹ := by
  unfold fastR fastMass
  field_simp [(fastN_pos j).ne']

lemma fastMass_cubic (j : ℕ) : fastMass j*(fastR j)^3=fastN j := by
  rw [←fastMass_exact,div_mul_cancel₀ _ (pow_ne_zero _ (fastR_pos j).ne')]

lemma fastN_tendsto : Tendsto fastN atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) x] with j h
  unfold fastN
  linarith

lemma fastR_tendsto : Tendsto fastR atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [(tendsto_atTop.1 fastN_tendsto) a] with j hj
  exact hj.trans (by unfold fastR; nlinarith [one_le_fastN j])

lemma fastMass_tendsto : Tendsto fastMass atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp fastN_tendsto).pow 5
  simpa only [Function.comp_def,inv_pow,zero_pow (by decide : 5≠0)] using h

lemma fast_coefficients_vanish (ρ₀ ρ₁ η : Vel→ℝ) :
    Tendsto (fun j=>γ₀ ρ₀ ρ₁ η (fastR j) (fastN j)) atTop (𝓝 0) ∧
    Tendsto (fun j=>γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp fastN_tendsto
  have he j : γ₁ ρ₀ ρ₁ η (fastR j) (fastN j) =
      (-(fastN j)⁻¹*moment 2 η+fastMass j*moment 2 ρ₀)/(moment 2 ρ₁-moment 2 ρ₀) := by
    unfold γ₁ compensationOne
    rw [fastMass_exact]
    have hh := fastMass_energy j
    ring_nf at hh ⊢
    rw [←hh]
    ring
  have hg : Tendsto (fun j=>γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def,neg_zero,zero_mul,add_zero,zero_div]
      using (((hi.neg.mul_const (moment 2 η)).add (fastMass_tendsto.mul_const (moment 2 ρ₀))).div_const
        (moment 2 ρ₁-moment 2 ρ₀))
  refine ⟨?_,hg⟩
  have he' j : γ₀ ρ₀ ρ₁ η (fastR j) (fastN j) =
      -fastMass j-γ₁ ρ₀ ρ₁ η (fastR j) (fastN j) := by unfold γ₀ compensationZero γ₁; rw [fastMass_exact]
  simp_rw [he']
  simpa using fastMass_tendsto.neg.sub hg

lemma fast_trial_decompose (f ρ₀ ρ₁ η : Vel→ℝ) (j : ℕ) :
    fastTrial f ρ₀ ρ₁ η j = f +
      γ₀ ρ₀ ρ₁ η (fastR j) (fastN j) • ρ₀ +
      γ₁ ρ₀ ρ₁ η (fastR j) (fastN j) • ρ₁ +
      fastMass j • dilate (fastR j) η := by
  unfold fastTrial repairedTrial trial core
  rw [fastMass_exact]

end GranularLocal
