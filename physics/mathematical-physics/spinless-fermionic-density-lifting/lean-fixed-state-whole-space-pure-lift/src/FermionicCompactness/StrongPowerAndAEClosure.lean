import FermionicCompactness.WeakEnergyClosedUnderActualL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Squared moduli converge in L¹ and the actual amplitudes have an a.e. subsequence

The comparison is valid for the original real or complex representatives;
no relative phase choice is made. The strong limit gives both mass
conservation and the a.e. convergence used by Fatou's lemma.
-/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace FermionicCompactness
set_option maxHeartbeats 850000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem real_hilbertLp_mass
    (f : X → E) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simpa only [hx, real_inner_self_eq_norm_sq]

private theorem real_hilbertLp_diffMass
    (f g : X → E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (dist (hf.toLp f) (hg.toLp g))^2 = ∫ x, ‖f x-g x‖^2 ∂μ := by
  rw [dist_eq_norm, ← hf.toLp_sub hg]
  exact real_hilbertLp_mass (f-g) (hf.sub hg)

theorem actual_square_norm_conv_to_strongLp {ι : Type*} {F : Filter ι}
    (u : ι → X → E) (v : X → E) (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, ‖u k x-v x‖^2 ∂μ) F (𝓝 0)) :
    Tendsto (fun k => (hu k).toLp (u k)) F (𝓝 (hv.toLp v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hDiff
  have hDist (k : ι) : Real.sqrt (∫ x, ‖u k x-v x‖^2 ∂μ) =
      dist ((hu k).toLp (u k)) (hv.toLp v) := by
    rw [← real_hilbertLp_diffMass (u k) v (hu k) hv, Real.sqrt_sq dist_nonneg]
  refine (by simpa only [Function.comp_apply, Real.sqrt_zero] using h :
    Tendsto (fun k => Real.sqrt (∫ x, ‖u k x-v x‖^2 ∂μ)) F (𝓝 0)).congr hDist

theorem actual_L2_limit_preserves_mass {ι : Type*} {F : Filter ι} [F.NeBot]
    (u : ι → X → E) (v : X → E) (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, ‖u k x-v x‖^2 ∂μ) F (𝓝 0))
    (M : ℝ) (hMass : ∀ k, (∫ x, ‖u k x‖^2 ∂μ) = M) :
    (∫ x, ‖v x‖^2 ∂μ) = M := by
  have h := ((actual_square_norm_conv_to_strongLp u v hu hv hDiff).norm.pow 2)
  simp only [real_hilbertLp_mass, hMass] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

theorem actual_L2_limit_has_ae_subsequence
    (u : ℕ → X → E) (v : X → E) (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, ‖u k x-v x‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) := by
  have hS := actual_square_norm_conv_to_strongLp u v hu hv hDiff
  have hI : TendstoInMeasure μ u atTop v :=
    TendstoInMeasure.congr (fun k => (hu k).coeFn_toLp) hv.coeFn_toLp
      (tendstoInMeasure_of_tendsto_Lp hS)
  exact hI.exists_seq_tendsto_ae

theorem actual_power_L1_bound (f g : X → E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |‖f x‖^2-‖g x‖^2| ∂μ) ≤
      Real.sqrt (∫ x, ‖f x-g x‖^2 ∂μ) * Real.sqrt (2*((∫ x, ‖f x‖^2 ∂μ)+(∫ x, ‖g x‖^2 ∂μ))) := by
  let U (x : X) := ‖f x-g x‖
  let V (x : X) := ‖f x‖+‖g x‖
  have hU : MemLp U 2 μ := (hf.sub hg).norm
  have hV : MemLp V 2 μ := hf.norm.add hg.norm
  have hf₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hMul : Integrable (fun x => V x*U x) μ := by
    refine ((hV.integrable_sq.add hU.integrable_sq).div_const 2).mono' (hV.1.mul hU.1) ?_
    exact Eventually.of_forall (fun x => by
      have hU₀ : 0 ≤ U x := norm_nonneg _
      have hV₀ : 0 ≤ V x := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hV₀ hU₀)]
      change V x * U x ≤ (V x^2+U x^2) / 2
      nlinarith only [sq_nonneg (V x-U x)])
  have hPt (x : X) : |‖f x‖^2-‖g x‖^2| ≤ V x*U x := by
    rw [show ‖f x‖^2-‖g x‖^2 = (‖f x‖+‖g x‖)*(‖f x‖-‖g x‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hLeft := (hf₂.sub hg₂).abs
  have hVB : (∫ x, V x^2 ∂μ) ≤ 2*((∫ x, ‖f x‖^2 ∂μ)+(∫ x, ‖g x‖^2 ∂μ)) := by
    rw [← integral_add hf₂ hg₂, ← integral_const_mul]
    apply integral_mono hV.integrable_sq ((hf₂.add hg₂).const_mul 2)
    intro x
    change (‖f x‖+‖g x‖)^2 ≤ 2 * (‖f x‖^2+‖g x‖^2)
    nlinarith only [sq_nonneg (‖f x‖-‖g x‖)]
  calc
    _ ≤ ∫ x, V x*U x ∂μ := integral_mono hLeft hMul hPt
    _ ≤ Real.sqrt (∫ x, U x^2 ∂μ)*Real.sqrt (∫ x, V x^2 ∂μ) := by
      rw [← abs_of_nonneg (integral_nonneg fun x => mul_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
      exact actual_realLp_pairing_abs_le U V hU hV
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVB) (Real.sqrt_nonneg _)

theorem actual_L2_limit_power_L1
    (u : ℕ → X → E) (v : X → E) (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, ‖u k x-v x‖^2 ∂μ) atTop (𝓝 0))
    (M : ℝ) (hM : ∀ k, (∫ x, ‖u k x‖^2 ∂μ) ≤ M) :
    Tendsto (fun k => ∫ x, |‖u k x‖^2-‖v x‖^2| ∂μ) atTop (𝓝 0) := by
  let C := Real.sqrt (2*(M+(∫ x, ‖v x‖^2 ∂μ)))
  have hRight : Tendsto (fun k => Real.sqrt (∫ x, ‖u k x-v x‖^2 ∂μ)*C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hDiff).mul_const C
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hRight
  refine (actual_power_L1_bound (u k) v (hu k) hv).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_right (hM k) _) (by norm_num)))
    (Real.sqrt_nonneg _)

end FermionicCompactness
