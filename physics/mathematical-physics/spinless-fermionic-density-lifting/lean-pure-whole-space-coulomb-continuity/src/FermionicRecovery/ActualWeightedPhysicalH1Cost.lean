import FermionicCompactness.PureComplexEnergyClosure
import FermionicCompactness.StrongPowerAndAEClosure
import FermionicRecovery.ActualKeptLostStrongScales

/-!
# Physical norm-and-kinetic cost of the fixed-scale loss references
The reservoir penalty is a weighted L² mass plus genuine Cartesian
kinetic energy. Strong H¹ therefore controls it continuously for each
fixed radius. For the lost fibers one may enlarge the first-particle
derivative sub-sum to all axes; no locality constant is lost in mass.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators InnerProductSpace
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1100000

variable {d n : ℕ}

noncomputable def actualComplexLocalizationH1
    (δ : ℝ) (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) : ℝ :=
  actualComplexKinetic q+(δ^2)⁻¹*(∫ X, Complex.normSq (u X))

theorem actualComplexLocalizationH1_nonneg
    (δ : ℝ) (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    0 ≤ actualComplexLocalizationH1 δ u q :=
  add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Complex.normSq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ => Complex.normSq_nonneg _))

private theorem physical_normSq_as_Lp_mass
    (u : PhysicalConfig d n → ℂ) (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖^2 = ∫ X, Complex.normSq (u X) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with X hX
  simpa only [hX,real_inner_self_eq_norm_sq,Complex.normSq_eq_norm_sq]

private theorem literal_physical_cutoff_kinetic_cost_conv
    (u : ℕ → PhysicalConfig d n → ℂ) (v : PhysicalConfig d n → ℂ)
    (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (r : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hq : ∀ k p, MemLp (q k p) 2 volume) (hr : ∀ p, MemLp (r p) 2 volume)
    (hH : Tendsto (fun k => actualPureH1DiffSq (u k) v (q k) r) atTop (𝓝 0)) :
    Tendsto (fun k => actualComplexKinetic (q k)) atTop (𝓝 (actualComplexKinetic r)) := by
  have hOne (p : PhysicalAxis d n) :
      Tendsto (fun k => ∫ X, Complex.normSq (q k p X-r p X)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => Complex.normSq_nonneg _) _ hH
    intro k
    apply le_trans (Finset.single_le_sum (fun i _ => integral_nonneg
      (fun X => Complex.normSq_nonneg (q k i X-r i X))) (Finset.mem_univ p))
    exact le_add_of_nonneg_left (integral_nonneg fun X => Complex.normSq_nonneg (u k X-v X))
  have hOne' (p : PhysicalAxis d n) :
      Tendsto (fun k => ∫ X, Complex.normSq (q k p X)) atTop (𝓝 (∫ X, Complex.normSq (r p X))) := by
    have hL := actual_square_norm_conv_to_strongLp (fun k => q k p) (r p) (fun k => hq k p) (hr p)
      (by simpa only [Complex.normSq_eq_norm_sq] using hOne p)
    simpa only [physical_normSq_as_Lp_mass] using (hL.norm.pow 2)
  simpa only [actualComplexKinetic] using tendsto_finset_sum Finset.univ (fun p _ => hOne' p)

theorem literal_actual_localization_H1_cost_converges
    (δ : ℝ) (u : ℕ → PhysicalConfig d n → ℂ) (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (v : PhysicalConfig d n → ℂ) (r : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu : ∀ k, MemLp (u k) 2 volume) (hv : MemLp v 2 volume)
    (hq : ∀ k p, MemLp (q k p) 2 volume) (hr : ∀ p, MemLp (r p) 2 volume)
    (h : Tendsto (fun k => actualPureH1DiffSq (u k) v (q k) r) atTop (𝓝 0)) :
    Tendsto (fun k => actualComplexLocalizationH1 δ (u k) (q k)) atTop
      (𝓝 (actualComplexLocalizationH1 δ v r)) := by
  have hK := literal_physical_cutoff_kinetic_cost_conv u v q r hq hr h
  have hL : Tendsto (fun k => ∫ X, Complex.normSq (u k X-v X)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => Complex.normSq_nonneg _) _ h
    intro k
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Complex.normSq_nonneg _)
  have hLP := actual_square_norm_conv_to_strongLp u v hu hv
    (by simpa only [Complex.normSq_eq_norm_sq] using hL)
  have hM : Tendsto (fun k => ∫ X, Complex.normSq (u k X)) atTop (𝓝 (∫ X, Complex.normSq (v X))) := by
    simpa only [physical_normSq_as_Lp_mass] using (hLP.norm.pow 2)
  exact hK.add (hM.const_mul _)

theorem actualComplexLocalizationH1_real_scale
    (δ C : ℝ) (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    actualComplexLocalizationH1 δ (fun X => (C:ℂ)*u X) (fun p X => (C:ℂ)*q p X) =
      C^2*actualComplexLocalizationH1 δ u q := by
  unfold actualComplexLocalizationH1 actualComplexKinetic
  simp_rw [Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,integral_const_mul]
  rw [← Finset.mul_sum]
  ring

theorem same_reference_actual_H1_cost_eq_diffsq_zero
    (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    (actualPureH1DiffSq u (fun _ => 0) q (fun _ _ => 0)) =
      (∫ X, Complex.normSq (u X))+actualComplexKinetic q := by
  simp only [actualPureH1DiffSq,actualComplexKinetic,sub_zero]

theorem literal_lost_localization_cost_tendsto_zero
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (u : ℕ → PhysicalConfig d n → ℂ) (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hH : Tendsto (fun k => actualPureH1DiffSq (u k) (fun _ => 0) (q k) (fun _ _ => 0)) atTop (𝓝 0))
    (hM : Tendsto (fun k => (∫ X, Complex.normSq (u k X))/(δ k)^2) atTop (𝓝 0)) :
    Tendsto (fun k => actualComplexLocalizationH1 (δ k) (u k) (q k)) atTop (𝓝 0) := by
  have hK : Tendsto (fun k => actualComplexKinetic (q k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Complex.normSq_nonneg _) _ hH
    intro k
    rw [same_reference_actual_H1_cost_eq_diffsq_zero]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => Complex.normSq_nonneg _)
  have hL := hK.add hM
  simpa only [actualComplexLocalizationH1,div_eq_mul_inv,mul_comm _ _,zero_add] using hL

end FermionicRecovery
