import WassersteinQuarticEnvelope
import WassersteinQuarticLiminf

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace HermiteGap

theorem gaussian_weight_eighth :
    Integrable (fun x => jetWeight x ^ (8:ℕ)) (gaussianReal 0 1) := by
  have h (x : ℝ) : jetWeight x ^ (8:ℕ) =
      ∑ j ∈ Finset.range 9, ((Nat.choose 8 j : ℕ) : ℝ) * x ^ (2*j) := by
    rw [show jetWeight x = x^2+1 by unfold jetWeight; ring,add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow,mul_one, ← pow_mul,mul_comm]
  simp_rw [h]
  exact integrable_finset_sum _ (fun j _ => (integrable_std_power (2*j)).const_mul _)

theorem true_cut_velocity_cont (R : ℕ) : Continuous (trueCutVelocity R) := by
  have H := quartic_profile_three R
  have hA := jetPhys_continuous _ _ H.2.2.1.continuous H.2.1.1.continuous H.2.2.2 H.2.1.2
  have hB := jetPhys_continuous _ _ H.2.1.1.continuous H.1.1.continuous H.2.1.2 H.1.2
  have p : Continuous polynomialVelocity := by unfold polynomialVelocity hermiteDisplacement E2mk; fun_prop
  have mk (U V : Plane → ℝ) (hU : Continuous U) (hV : Continuous V) :
      Continuous (fun z => E2mk (U z) (V z)) := by unfold E2mk; fun_prop
  exact p.add ((continuous_const (y := quarticBeta)).smul ((mk _ _ hA.1 hA.2).add (mk _ _ hB.1 hB.2)))

def cutEnergy (R : ℕ) (z : Plane) := ‖trueCutVelocity R z‖ ^ (4:ℕ)

theorem cut_energy_integrable_limit :
    (∀ R, Integrable (cutEnergy R) gaussian2) ∧
    Tendsto (fun R => ∫ z, cutEnergy R z ∂gaussian2) atTop
      (𝓝 (hermiteA^4*(8330117/65536))) := by
  obtain ⟨K,K0,hK⟩ := chart_uniform_edit_norm
  let B (z : Plane) := K^4*(jetWeight z.1 ^ 8 * jetWeight z.2 ^ 8)
  have hB : Integrable B gaussian2 :=
    (gaussian_weight_eighth.mul_prod gaussian_weight_eighth).const_mul _
  have hM (R : ℕ) : AEStronglyMeasurable (cutEnergy R) gaussian2 :=
    (((true_cut_velocity_cont R).norm).pow 4).aestronglyMeasurable
  have hDom (R : ℕ) (z : Plane) : ‖cutEnergy R z‖ ≤ B z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold cutEnergy; positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hK R z) 4).trans_eq (by dsimp [B]; ring)
  refine ⟨fun R => hB.mono' (hM R) (.of_forall (hDom R)),?_⟩
  have hPoint (z : Plane) : ∀ᶠ R in atTop, cutEnergy R z = hermiteA^4 * quarticEditCost z := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max |z.1| |z.2|)
    filter_upwards [eventually_ge_atTop n] with R hR
    have hRt : (n:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
    have A : |z.1| < R+1 := by linarith [le_max_left |z.1| |z.2|]
    have B' : |z.2| < R+1 := by linarith [le_max_right |z.1| |z.2|]
    unfold cutEnergy
    change ‖polynomialVelocity z + quarticBeta • quarticCutJet R z‖ ^ (4:ℕ) = _
    rw [exact_quartic_jet_on_cut_interior R z A B']
    have e : polynomialVelocity z + quarticBeta • quarticFullJet z =
        E2mk (hermiteA * quarticEditX z.1 z.2) (hermiteA * quarticEditY z.1 z.2) := by
      apply WithLp.ofLp_injective
      change (hermiteDisplacement _+_,hermiteDisplacement _+_) = (_, _)
      congr 1 <;>
        simp [hermiteDisplacement, quarticBeta, quarticEditX, quarticEditY, quarticFullJet, hermiteScalar, E2mk] <;> ring
    rw [e,E2_norm,show (4:ℕ)=2*2 by decide,pow_mul, Real.sq_sqrt (by positivity)]
    unfold quarticEditCost
    ring
  have hLim : ∀ᵐ z ∂gaussian2, Tendsto (fun R => cutEnergy R z) atTop (𝓝 (hermiteA^4 * quarticEditCost z)) :=
    .of_forall fun z => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (hPoint z))
  have h := tendsto_integral_filter_of_dominated_convergence B (.of_forall hM)
      (.of_forall fun R => .of_forall (hDom R)) hB hLim
  rwa [integral_const_mul, actual_quartic_edit_cost] at h

theorem cut_energy_lp (R : ℕ) :
    eLpNorm (trueCutVelocity R) 4 gaussian2 ^ (4:ℕ) =
      ENNReal.ofReal (∫ z, cutEnergy R z ∂gaussian2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [ofReal_integral_eq_lintegral_ofReal (cut_energy_integrable_limit.1 R)
    (.of_forall fun _ => by unfold cutEnergy; positivity)]
  apply lintegral_congr
  intro x
  rw [cutEnergy, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem actual_quantitative_limsup
    (hHigher : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) 5 (gaussianReal 0 1) ≤ M) :
    Filter.limsup (fun n => (scaledActualWp 4 n / ENNReal.ofReal hermiteA) ^ (4:ℕ)) atTop
      ≤ ENNReal.ofReal (8330117/65536) := by
  let a := ENNReal.ofReal hermiteA
  let b := ENNReal.ofReal (8330117/65536)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by unfold hermiteA; positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha4 : a^4 ≠ 0 := pow_ne_zero _ ha0
  have ha4t : a^4 ≠ ⊤ := ENNReal.pow_ne_top hat
  have hE : Tendsto (fun R => eLpNorm (trueCutVelocity R) 4 gaussian2 ^ (4:ℕ))
      atTop (𝓝 (a^4*b)) := by
    simp_rw [cut_energy_lp]
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp cut_energy_integrable_limit.2
    rwa [Function.comp_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hermiteA_nn] at H
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have Hc : a^4*b < a^4*c := ENNReal.mul_lt_mul_left' ha4 ha4t hc
  obtain ⟨R,hR⟩ := (hE.eventually (Iio_mem_nhds Hc)).exists
  let T := (a^4*c) ^ (1/4:ℝ)
  have T4 : T^(4:ℕ) = a^4*c := by
    dsimp [T]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have rpow4 (x y : ℝ≥0∞) : x^(4:ℕ) < y^(4:ℕ) ↔ x<y := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_rpow_iff (by norm_num)
  have hR' : eLpNorm (trueCutVelocity R) 4 gaussian2 < T := (rpow4 _ _).mp (T4 ▸ hR)
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun _ => zero_le _)) ?_
  filter_upwards [true_cut_transport R hHigher T hR'] with n hn
  have H := (rpow4 _ _).mpr hn
  rw [T4] at H
  have hL : (scaledActualWp 4 n/a)^4 < c := by
    apply (ENNReal.mul_lt_mul_left ha4 ha4t).mp
    rw [div_eq_mul_inv,mul_pow, ← mul_assoc, mul_comm (a^4) _]
    rw [show (scaledActualWp 4 n)^4 * a^4 * a⁻¹^4 = (scaledActualWp 4 n)^4 by
      rw [mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel ha0 hat,one_pow,mul_one]]
    exact H
  exact hL.le

#print axioms actual_quantitative_limsup
end HermiteGap
