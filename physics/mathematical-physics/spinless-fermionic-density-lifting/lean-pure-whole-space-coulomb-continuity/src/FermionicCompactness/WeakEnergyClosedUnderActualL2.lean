import FermionicReservoir.WeakKineticFromPairing
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.OrderClosed

/-!
# Coefficient-one closure of the kinetic energy under a true L² limit

We take limits of the actual weak test identities with a fixed compact
smooth test. Riesz recovers one genuine weak derivative with norm squared
at most the limit of the corresponding coordinate energy. Finite product
compactness lets all coordinate energies converge along the very same
subsequence, without a weak-compactness axiom or loss in the kinetic constant.
-/
open MeasureTheory Filter Set
open scoped Topology ContDiff BigOperators InnerProductSpace
namespace FermionicCompactness
set_option maxHeartbeats 850000

section RealL2Pairings
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem actual_realLp_inner_integral (f g : X → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, g x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [RCLike.inner_apply, hfx, hgx, mul_comm]

private theorem actual_realLp_sq_norm (f : X → ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, actual_realLp_inner_integral]
  simp_rw [pow_two]

private theorem actual_realLp_sq_dist (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (dist (hf.toLp f) (hg.toLp g))^2 = ∫ x, (f x-g x)^2 ∂μ := by
  rw [dist_eq_norm, ← hf.toLp_sub hg]
  exact actual_realLp_sq_norm (f-g) (hf.sub hg)

theorem actual_realLp_pairing_abs_le (f g : X → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, g x*f x ∂μ| ≤ Real.sqrt (∫ x, f x^2 ∂μ)*Real.sqrt (∫ x, g x^2 ∂μ) := by
  rw [← actual_realLp_inner_integral f g hf hg,
    ← actual_realLp_sq_norm f hf, ← actual_realLp_sq_norm g hg,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

end RealL2Pairings

section PhysicalTests
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem smooth_compact_memLp (f : X → ℝ) (hc : Continuous f) (hK : HasCompactSupport f) :
    MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  exact (hc.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right)

theorem strong_real_L2_from_actual_square_difference {ι : Type*} {F : Filter ι}
    (u : ι → X → ℝ) (u₀ : X → ℝ) (hu : ∀ k, MemLp (u k) 2 μ) (hu₀ : MemLp u₀ 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, (u k x-u₀ x)^2 ∂μ) F (𝓝 0)) :
    Tendsto (fun k => (hu k).toLp (u k)) F (𝓝 (hu₀.toLp u₀)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hDiff)
  have hDist (k : ι) : Real.sqrt (∫ x, (u k x-u₀ x)^2 ∂μ) =
      dist ((hu k).toLp (u k)) (hu₀.toLp u₀) := by
    rw [← actual_realLp_sq_dist (u k) u₀ (hu k) hu₀, Real.sqrt_sq dist_nonneg]
  refine (by simpa only [Function.comp_apply, Real.sqrt_zero] using h :
    Tendsto (fun k => Real.sqrt (∫ x, (u k x-u₀ x)^2 ∂μ)) F (𝓝 0)).congr hDist

theorem weak_derivative_of_L2_limit_and_coordinate_energy_limit
    (v : X) (u : ℕ → X → ℝ) (u₀ : X → ℝ)
    (hu : ∀ k, MemLp (u k) 2 μ) (hu₀ : MemLp u₀ 2 μ)
    (hDiff : Tendsto (fun k => ∫ x, (u k x-u₀ x)^2 ∂μ) atTop (𝓝 0))
    (a : ℕ → X → ℝ) (ha : ∀ k, MemLp (a k) 2 μ)
    (hW : ∀ k, FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) v (u k) (a k))
    {E : ℝ} (hE : Tendsto (fun k => ∫ x, a k x^2 ∂μ) atTop (𝓝 E)) :
    ∃ a₀ : X → ℝ, Measurable a₀ ∧ Integrable (fun x => a₀ x^2) μ ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) v u₀ a₀ ∧
      (∫ x, a₀ x^2 ∂μ) ≤ E := by
  have hE0 : 0 ≤ E := ge_of_tendsto' hE fun _ => integral_nonneg fun _ => sq_nonneg _
  have hL := strong_real_L2_from_actual_square_difference u u₀ hu hu₀ hDiff
  have hTest (φ : X → ℝ) (hC : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
      |∫ x, fderiv ℝ φ x v*u₀ x ∂μ| ≤ Real.sqrt E * Real.sqrt (∫ x, φ x^2 ∂μ) := by
    let d (x : X) := fderiv ℝ φ x v
    have hd : MemLp d 2 μ := smooth_compact_memLp d
      ((hC.continuous_fderiv (by simp)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)
    have hφ : MemLp φ 2 μ := smooth_compact_memLp φ hC.continuous hK
    have hc : Tendsto (fun k => ∫ x, d x*u k x ∂μ) atTop (𝓝 (∫ x, d x*u₀ x ∂μ)) := by
      have hInner : Tendsto (fun k => ⟪(hu k).toLp (u k), hd.toLp d⟫_ℝ) atTop
          (𝓝 ⟪hu₀.toLp u₀, hd.toLp d⟫_ℝ) :=
        hL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hd.toLp d))
      simpa only [actual_realLp_inner_integral] using hInner
    have hB (k : ℕ) :
        |∫ x, d x*u k x ∂μ| ≤ Real.sqrt (∫ x, a k x^2 ∂μ)*Real.sqrt (∫ x, φ x^2 ∂μ) := by
      rw [show (∫ x, d x*u k x ∂μ) = -(∫ x, φ x*a k x ∂μ) from hW k φ hC hK, abs_neg]
      exact actual_realLp_pairing_abs_le (a k) φ (ha k) hφ
    have hRight := (Real.continuous_sqrt.continuousAt.tendsto.comp hE).mul_const
      (Real.sqrt (∫ x, φ x^2 ∂μ))
    exact le_of_tendsto_of_tendsto' hc.abs hRight hB
  obtain ⟨r,hrM,hrI,hrW,hrE⟩ :=
    FermionicReservoir.weakDirectionalDerivative_of_bounded_test_pairing v u₀ hu₀
       (Real.sqrt E) (Real.sqrt_nonneg E) hTest
  exact ⟨r,hrM,hrI,hrW,by simpa only [Real.sq_sqrt hE0] using hrE⟩

end PhysicalTests

/-- We keep a sharpened kinetic bound by taking a joint subsequence of the
nonnegative coordinate energies, not by independently maximizing norms. -/
theorem finite_coordinate_energies_converge_on_a_subsequence {K : Type*} [Fintype K]
    (E : ℕ → K → ℝ) (B : ℝ) (h0 : ∀ k p, 0 ≤ E k p) (hB : ∀ k, (∑ p, E k p) ≤ B) :
    ∃ E₀ : K → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ p, Tendsto (fun k => E (φ k) p) atTop (𝓝 (E₀ p))) ∧
      Tendsto (fun k => ∑ p, E (φ k) p) atTop (𝓝 (∑ p, E₀ p)) := by
  classical
  let C : Set (K → ℝ) := univ.pi (fun _ => Icc 0 B)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hE (k : ℕ) : E k ∈ C := by
    apply mem_univ_pi.mpr
    intro p
    exact ⟨h0 k p, (Finset.single_le_sum (fun j _ => h0 k j) (Finset.mem_univ p)).trans (hB k)⟩
  obtain ⟨E₀,_,φ,hφ,hLim⟩ := hc.tendsto_subseq hE
  have hCoords (p : K) : Tendsto (fun k => E (φ k) p) atTop (𝓝 (E₀ p)) :=
    (continuous_apply p).continuousAt.tendsto.comp hLim
  refine ⟨E₀,φ,hφ,hCoords,?_⟩
  exact tendsto_finset_sum _ (fun p _ => hCoords p)

end FermionicCompactness
