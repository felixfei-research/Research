import RobinCapsuleGeometry
import RobinCapsuleCap
import Mathlib.Analysis.InnerProductSpace.Basic

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

noncomputable section
namespace RobinCapsule

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Test against the mean-zero part of the normalized transverse ground
mode. This is a weak-form coercive calculation, not an assumed perturbation
expansion. The trace estimate is on the unit cross-section. -/
theorem transverse_mean_zero_gradient_bound
    (ε β ξ P T g m : ℝ)
    (hε : 0<ε) (hβ : 0≤β) (hP : 0≤P) (hT : 0≤T) (hg : 0≤g) (hm : 0≤m)
    (hξ : 0≤ξ) (hshift : ξ*P^2 ≤ 1/2)
    (hMass : m≤P*g) (q q₀ : B) (htrace : ‖q‖≤T*g)
    (tested : g^2+ε*β*‖q‖^2-ξ*m^2 = -(ε*β)*⟪q₀,q⟫_ℝ) :
    g≤2*ε*β*‖q₀‖*T := by
  have h1 := pow_le_pow_left₀ hm hMass 2
  have h2 := mul_le_mul_of_nonneg_left h1 hξ
  have h3 := mul_le_mul_of_nonneg_right hshift (sq_nonneg g)
  have h4 : g^2/2 ≤ g^2+ε*β*‖q‖^2-ξ*m^2 := by
    nlinarith [show 0≤ε*β*‖q‖^2 by positivity]
  have h5 : -⟪q₀,q⟫_ℝ ≤ ‖q₀‖ * ‖q‖ := by
    simpa only [inner_neg_right, norm_neg] using real_inner_le_norm q₀ (-q)
  have h6 : -(ε*β)*⟪q₀,q⟫_ℝ ≤ ε*β*‖q₀‖*T*g := by
    have hb := mul_le_mul_of_nonneg_left h5 (show 0≤ε*β by positivity)
    have hc := mul_le_mul_of_nonneg_left htrace (show 0≤ε*β*‖q₀‖ by positivity)
    linarith [show ε*β*(‖q₀‖ * ‖q‖)=ε*β*‖q₀‖*‖q‖ by ring,
      show ε*β*‖q₀‖*(T*g)=ε*β*‖q₀‖*T*g by ring]
  by_cases hz : g=0
  · rw [hz]
    positivity
  · have hp : 0<g := lt_of_le_of_ne hg (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    linarith [h4.trans (tested ▸ h6)]

theorem transverse_test_constant_rate_error (ε β ξ V S T g : ℝ)
    (hε : 0<ε) (hβ : 0≤β) (hV : 0<V) (hT : 0≤T) (hg : 0≤g)
    (q q₀ : B) (htrace : ‖q‖≤T*g)
    (testedConstant : ξ*V=ε*β*(S+⟪q₀,q⟫_ℝ)) :
    |ξ/ε - β*S/V| ≤ β*‖q₀‖*T*g/V := by
  have he : ξ/ε - β*S/V = β*⟪q₀,q⟫_ℝ / V := by
    apply (mul_right_inj' (show ε*V ≠ 0 from mul_ne_zero hε.ne' hV.ne')).mp
    calc
      _ = ξ*V-ε*β*S := by field_simp [hε.ne',hV.ne']
      _ = ε*β*⟪q₀,q⟫_ℝ := by linarith [testedConstant]
      _ = _ := by field_simp [hV.ne']
  rw [he,abs_div,abs_of_pos hV,abs_mul,abs_of_nonneg hβ]
  apply div_le_div_of_nonneg_right _ hV.le
  have hn : |⟪q₀,q⟫_ℝ| ≤ ‖q₀‖*‖q‖ := by
    exact abs_real_inner_le_norm q₀ q
  calc
    _ ≤ β*(‖q₀‖*‖q‖) := mul_le_mul_of_nonneg_left hn hβ
    _ ≤ β*(‖q₀‖*(T*g)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htrace (norm_nonneg _)) hβ
    _ = _ := by ring

theorem transverse_cap_coefficient_limit {d : ℕ} (β : ℝ) (κ : ℕ→ℝ)
    (hκ : Tendsto κ atTop (𝓝 ((d+1 : ℕ)*β))) :
    Tendsto (fun n => β*((d+2 : ℕ)*capBulk d)-κ n*capBulk d)
      atTop (𝓝 (β*capBulk d)) := by
  have hh := (tendsto_const_nhds (x := β*((d+2 : ℕ)*capBulk d))).sub
    (hκ.mul_const (capBulk d))
  convert hh using 1
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

#print axioms transverse_mean_zero_gradient_bound
#print axioms transverse_test_constant_rate_error

/-- The unit-ball weak equation tested against the mean-zero part and the
constant, with the independent trace and Poincaré bounds explicit. -/
theorem transverse_scaled_first_mode_limit (d : ℕ) (β P T : ℝ)
    (hβ : 0≤β) (hP : 0≤P) (hT : 0≤T) (q₀ : B)
    (ε ξ g m : ℕ→ℝ) (q : ℕ→B)
    (hεt : Tendsto ε atTop (𝓝 0)) (hε : ∀ n, 0<ε n)
    (hξ : ∀ n, 0≤ξ n ∧ ξ n ≤ ε n*((d+1 : ℕ)*β))
    (hg : ∀ n, 0≤g n) (hm : ∀ n, 0≤m n ∧ m n≤P*g n)
    (htrace : ∀ n, ‖q n‖≤T*g n)
    (meanZeroTest : ∀ n, g n^2+ε n*β*‖q n‖^2-ξ n*m n^2 = -(ε n*β)*⟪q₀,q n⟫_ℝ)
    (constantTest : ∀ n, ξ n*omegaCross d = ε n*β*(((d+1 : ℕ)*omegaCross d)+⟪q₀,q n⟫_ℝ)) :
    Tendsto (fun n => ξ n/ε n) atTop (𝓝 ((d+1 : ℕ)*β)) ∧
    ∀ᶠ n in atTop, g n≤2*ε n*β*‖q₀‖*T := by
  have hω := (cap_bulk_pos d).trans (cap_bulk_lt_cross_volume d)
  have hξt : Tendsto ξ atTop (𝓝 0) := by
    have h := hεt.mul_const ((d+1 : ℕ)*β)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (hξ n).1) (fun n => (hξ n).2)
  have ht := hξt.mul_const (P^2)
  rw [zero_mul] at ht
  have hevent : ∀ᶠ n in atTop, g n≤2*ε n*β*‖q₀‖*T := by
    filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
    exact transverse_mean_zero_gradient_bound (ε n) β (ξ n) P T (g n) (m n)
      (hε n) hβ hP hT (hg n) (hm n).1 (hξ n).1 hn.le (hm n).2 (q n) q₀
      (htrace n) (meanZeroTest n)
  have hgt : Tendsto g atTop (𝓝 0) := by
    have hb : Tendsto (fun n => 2*ε n*β*‖q₀‖*T) atTop (𝓝 0) := by
      simpa using ((((hεt.const_mul 2).mul_const β).mul_const ‖q₀‖).mul_const T)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall hg) hevent
  refine ⟨?_,hevent⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hC : Tendsto (fun n => β*‖q₀‖*T*g n/omegaCross d) atTop (𝓝 0) := by
    simpa using ((hgt.const_mul (β*‖q₀‖*T)).div_const (omegaCross d))
  apply squeeze_zero_norm (fun n => ?_) hC
  simp only [Real.norm_eq_abs,abs_abs]
  have he := transverse_test_constant_rate_error (ε n) β (ξ n) (omegaCross d)
    ((d+1 : ℕ)*omegaCross d) T (g n) (hε n) hβ hω hT (hg n) (q n) q₀ (htrace n)
    (constantTest n)
  rw [show β*((d+1 : ℕ)*omegaCross d)/omegaCross d=(d+1 : ℕ)*β by field_simp] at he
  exact he

#print axioms transverse_scaled_first_mode_limit
end RobinCapsule
