import FermionicRecovery.ActualStrongDifferenceQuotients

/-!
# Actual weak derivatives vanish on zero sets of nonnegative roots

At an actual zero both one-sided outward quotients are nonnegative.
They converge strongly to opposite directional derivatives, so the
derivative square restricted to the zero set is bounded by two errors
that vanish. This gives the exact a.e. statement needed in the
ratio-weighted recovery, without a pointwise differentiability theorem.
-/
open MeasureTheory Filter Set Function
open scoped Topology ContDiff
namespace FermionicRecovery
open FermionicReservoir
set_option maxHeartbeats 900000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem literal_weak_neg_axis {v : X} {u a : X → ℝ}
    (hW : IsWeakDirectionalDerivative (μ := μ) v u a) :
    IsWeakDirectionalDerivative (μ := μ) (-v) u (fun x => -a x) := by
  intro φ hφ hφK
  simp only [ContinuousLinearMap.map_neg,neg_mul,mul_neg,integral_neg,neg_neg]
  exact neg_eq_iff_eq_neg.mpr (hW φ hφ hφK)

theorem actual_nonnegative_root_weak_derivative_zero_on_root_zero
    (v : X) (u a : X → ℝ) (hu : Measurable u) (ha : Measurable a)
    (hu₂ : Integrable (fun x => u x^2) μ) (ha₂ : Integrable (fun x => a x^2) μ)
    (hU : ∀ x, 0 ≤ u x)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hJ : DenseRange (actualSmoothTestEmbed (E := X) (μ := μ)))
    (hW : IsWeakDirectionalDerivative (μ := μ) v u a)
    (hShift : ∀ h : ℝ, (∫ x, (u (x+h • v)-u x)^2 ∂μ) ≤ h^2*∫ x, a x^2 ∂μ) :
    ∀ᵐ x ∂μ, u x=0 → a x=0 := by
  let S := u ⁻¹' ({0} : Set ℝ)
  let f := S.indicator (fun x => (a x)^2)
  let P := literalForwardQuotient v u
  let M := literalForwardQuotient (-v) u
  have hS : MeasurableSet S := (measurableSet_singleton 0).preimage hu
  have hf : Integrable f μ := ha₂.indicator hS
  have hP := literal_strong_real_directional_quotient v u a hu ha hu₂ ha₂ hTr hJ hW
    (fun h _ => hShift h)
  have hM' : Tendsto (fun k => ∫ x, (M k x + a x)^2 ∂μ) atTop (𝓝 0) := by
    have hShift' (h : ℝ) :
        (∫ x, (u (x+h • (-v))-u x)^2 ∂μ) ≤ h^2*∫ x, (-a x)^2 ∂μ := by
      simpa only [smul_neg,neg_smul,neg_sq] using hShift (-h)
    have h := literal_strong_real_directional_quotient (-v) u (fun x => -a x) hu ha.neg hu₂
      (by simpa only [neg_sq] using ha₂) hTr hJ (literal_weak_neg_axis hW) (fun h _ => hShift' h)
    simpa only [M,sub_neg_eq_add] using h
  have hSide (k : ℕ) : (∫ x, f x ∂μ) ≤
      (∫ x, (P k x-a x)^2 ∂μ)+(∫ x, (M k x+a x)^2 ∂μ) := by
    let hA := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
    have hPL : MemLp (P k) 2 μ := literalForwardQuotient_memLp v u hu hu₂ hTr k
    have hML : MemLp (M k) 2 μ := literalForwardQuotient_memLp (-v) u hu hu₂ hTr k
    have hP₂ : Integrable (fun x => (P k x-a x)^2) μ := (hPL.sub hA).integrable_sq
    have hM₂ : Integrable (fun x => (M k x+a x)^2) μ := (hML.add hA).integrable_sq
    rw [← integral_add hP₂ hM₂]
    apply integral_mono hf (hP₂.add hM₂)
    intro x
    change S.indicator (fun x => a x^2) x ≤ (P k x-a x)^2+(M k x+a x)^2
    by_cases hx : x∈S
    · have hx₀ : u x=0 := hx
      have hP₀ : 0 ≤ P k x := by
        dsimp [P,literalForwardQuotient]
        rw [hx₀,sub_zero]
        exact div_nonneg (hU _) (positiveShiftStep_pos k).le
      have hM₀ : 0 ≤ M k x := by
        dsimp [M,literalForwardQuotient]
        rw [hx₀,sub_zero]
        exact div_nonneg (hU _) (positiveShiftStep_pos k).le
      rw [indicator_of_mem hx]
      rcases le_total (a x) 0 with h | h
      · nlinarith only [hP₀,h,sq_nonneg (P k x),sq_nonneg (M k x+a x),
          mul_nonpos_of_nonneg_of_nonpos hP₀ h]
      · nlinarith only [hM₀,h,sq_nonneg (M k x),sq_nonneg (P k x-a x),
          mul_nonneg hM₀ h]
    · rw [indicator_of_notMem hx]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hNT : Tendsto (fun k =>
      (∫ x, (P k x-a x)^2 ∂μ)+(∫ x, (M k x+a x)^2 ∂μ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_add] using hP.add hM'
  have hI : (∫ x, f x ∂μ) ≤ 0 := ge_of_tendsto' hNT hSide
  have hZ : 0 ≤ f := fun x => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hE : (∫ x, f x ∂μ) = 0 := le_antisymm hI (integral_nonneg hZ)
  have hF := (integral_eq_zero_iff_of_nonneg hZ hf).mp hE
  filter_upwards [hF] with x hx hu₀
  have h : x ∈ S := hu₀
  change S.indicator (fun x => a x^2) x = 0 at hx
  rw [indicator_of_mem h] at hx
  exact pow_eq_zero hx

end FermionicRecovery
