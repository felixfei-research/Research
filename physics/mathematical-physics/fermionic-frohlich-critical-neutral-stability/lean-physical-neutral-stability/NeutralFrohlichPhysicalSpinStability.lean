import NeutralFrohlichActualRadiusAbsorption
import NeutralFrohlichConditionalSpinLiebThirringReduction

/-!
The original finite-label neutral-stability mechanism in §5.1, joined
to its actual radius penalty in (4.4). This file does not construct the
Fröhlich Hamiltonian, the density marginals, or the Fock expansion.
The scalar conditional cutoff, spin Lieb–Thirring, and Voronoi cap
estimates and the actual marginal identities enter separately. The
partition inequality, its uniform mask average, the nearest-distance
Hardy inequality, and the stability bound are conclusions.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

namespace NeutralFrohlichLT

/-- The three analytical inputs on a normalized scalar spinor fibre.
For the physical application, the density is the spin-summed conditional
density; only the cutoff inequality and the kinetic Lieb–Thirring input
refer to the conditional form. The cap estimate is geometric. -/
structure NormalizedProbeCut {X : Type*} [MeasurableSpace X]
    (νx : Measure X) (ρ W : X → ℝ) (K q C Ccap b T near anchor : ℝ) : Prop where
  density_nonneg : ∀ x, 0 ≤ ρ x
  cap_nonneg : ∀ x, 0 ≤ W x
  density_integrable : Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) νx
  cap_integrable : Integrable (fun x => W x ^ (5 / 2 : ℝ)) νx
  mixed_integrable : Integrable (fun x => W x * ρ x) νx
  cutoff : (1 / 2 : ℝ) * T - C * b * (∫ x, W x * ρ x ∂νx) ≤ T - b * near
  spin_LT : (K / q ^ (2 / 3 : ℝ)) * (∫ x, ρ x ^ (5 / 3 : ℝ) ∂νx) ≤ T
  cap_moment : (∫ x, W x ^ (5 / 2 : ℝ) ∂νx) ≤ Ccap * anchor

/-- Restore the squared norm of each conditional state and sum/integrate
over the frozen anchor data and any coefficient index. Zero-mass fibres
do not need a normalized conditional estimate. -/
theorem integrate_partition_cost_from_normalized_spin_fibres
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) (νx : Measure X)
    (mass T near anchor : A → ℝ) (ρ W : A → X → ℝ) (K q C Ccap b : ℝ)
    (hK : 0 < K) (hq : 0 < q) (hC : 0 ≤ C) (hCcap : 0 ≤ Ccap) (hb : 0 ≤ b)
    (hIT : Integrable (fun a => mass a * T a) ν)
    (hIN : Integrable (fun a => mass a * near a) ν)
    (hIA : Integrable (fun a => mass a * anchor a) ν)
    (hFibres : ∀ᵐ a ∂ν, 0 ≤ mass a ∧
      (0 < mass a → NormalizedProbeCut νx (ρ a) (W a) K q C Ccap b (T a) (near a) (anchor a))) :
    b * (∫ a, mass a * near a ∂ν) -
      (conditionalCapConstant K C * Ccap) * q * b ^ (5 / 2 : ℝ) *
        (∫ a, mass a * anchor a ∂ν) ≤ ∫ a, mass a * T a ∂ν := by
  let E : ℝ := (conditionalCapConstant K C * Ccap) * q * b ^ (5 / 2 : ℝ)
  have hPt : ∀ᵐ a ∂ν,
      b * (mass a * near a) - E * (mass a * anchor a) ≤ mass a * T a := by
    filter_upwards [hFibres] with a ha
    by_cases hzero : mass a = 0
    · simp [hzero]
    · have hf := ha.2 (lt_of_le_of_ne ha.1 (Ne.symm hzero))
      have hbase : b * near a - E * anchor a ≤ T a :=
        conditional_probe_bound_from_spin_lt_and_voronoi_cap νx (ρ a) (W a)
          K q C Ccap b (T a) (near a) (anchor a) hK hq hC hCcap hb
          hf.density_nonneg hf.cap_nonneg hf.density_integrable hf.cap_integrable
          hf.mixed_integrable hf.cutoff hf.spin_LT hf.cap_moment
      calc
        _ = mass a * (b * near a - E * anchor a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase ha.1
  change b * (∫ a, mass a * near a ∂ν) - E * (∫ a, mass a * anchor a ∂ν) ≤
    ∫ a, mass a * T a ∂ν
  calc
    _ = ∫ a, b * (mass a * near a) - E * (mass a * anchor a) ∂ν := by
      rw [integral_sub (hIN.const_mul b) (hIA.const_mul E), integral_const_mul, integral_const_mul]
    _ ≤ _ := integral_mono_ae ((hIN.const_mul b).sub (hIA.const_mul E)) hIT hPt

end NeutralFrohlichLT

namespace NeutralFrohlichSplit

open NeutralFrohlichLT

/-- In the physical application all universal form constants, including
the small cutoff scale bStar, are fixed; only the spin count q varies. -/
def neutralSpinStabilityConstant (K C Ccap bStar Cfield c0 : ℝ) (q : ℕ) : ℝ :=
  uniformStabilityConstant Cfield c0
    (hardyConstant (conditionalCapConstant K C * Ccap) (q : ℝ) bStar)

/-- Actual §5.1 neutral-coupling lower bound for at least two labels on
the form core. The straight Euclidean realization takes X = ℝ³ and
νx to be volume. The configuration measure μ is normalized. The three
marginal identities express integrating frozen anchors/spins and
summing a fixed coefficient expansion, not the partition inequality.
The physical construction of these identities and the shifted
Fock-form estimate (4.4) remain separate inputs. -/
theorem neutral_form_main_lower_bound_from_fibre_estimates
    {Ω A X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] [MetricSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : Ω → ι → X) (T : ι → ℝ)
    (ν : Mask ι → Measure A) (νx : Measure X)
    (mass Tf near anchor : Mask ι → A → ℝ) (ρ W : Mask ι → A → X → ℝ)
    (K C Ccap bStar Cfield c0 α H G : ℝ) (q : ℕ)
    (hμ : μ.real univ = 1) (hK : 0 < K) (hq : 0 < q)
    (hC : 0 ≤ C) (hCcap : 0 ≤ Ccap) (hbStar : 0 < bStar)
    (hCfield : 0 ≤ Cfield) (hc0 : 0 < c0) (hα : 0 < α) (hG : 0 ≤ G)
    (hCollisionFree : ∀ᵐ Y ∂μ, Function.Injective (x Y))
    (hP : ∀ σ : Mask ι, Integrable (fun Y => probePenalty (reciprocalSquareWeights (x Y)) σ) μ)
    (hA : ∀ σ : Mask ι, Integrable (fun Y => anchorPenalty (reciprocalSquareWeights (x Y)) σ) μ)
    (hFull : Integrable (fun Y => totalPenalty (reciprocalSquareWeights (x Y))) μ)
    (hIR : Integrable (fun Y => ∑ i, (localRadius c0 α (nearestSeparation (x Y) i))⁻¹) μ)
    (hITf : ∀ σ, Integrable (fun a => mass σ a * Tf σ a) (ν σ))
    (hINf : ∀ σ, Integrable (fun a => mass σ a * near σ a) (ν σ))
    (hIAf : ∀ σ, Integrable (fun a => mass σ a * anchor σ a) (ν σ))
    (hProbes : ∀ σ, (∫ a, mass σ a * near σ a ∂(ν σ)) =
      ∫ Y, probePenalty (reciprocalSquareWeights (x Y)) σ ∂μ)
    (hAnchors : ∀ σ, (∫ a, mass σ a * anchor σ a ∂(ν σ)) =
      ∫ Y, anchorPenalty (reciprocalSquareWeights (x Y)) σ ∂μ)
    (hKinetic : ∀ σ, (∫ a, mass σ a * Tf σ a ∂(ν σ)) = probeKinetic T σ)
    (hFibre : ∀ b : ℝ, 0 < b → b ≤ bStar → ∀ σ : Mask ι,
      ∀ᵐ a ∂(ν σ), 0 ≤ mass σ a ∧ (0 < mass σ a →
        NormalizedProbeCut νx (ρ σ a) (W σ a) K (q : ℝ) C Ccap b
          (Tf σ a) (near σ a) (anchor σ a)))
    (hShifted : (3 / 4 : ℝ) * (∑ i, T i) + (1 / 2 : ℝ) * G -
      Cfield * α * (∫ Y, ∑ i, (localRadius c0 α (nearestSeparation (x Y) i))⁻¹ ∂μ) -
      Cfield * α * globalRadius c0 α * (Fintype.card ι : ℝ) ≤ H) :
    (1 / 2 : ℝ) * (∑ i, T i) -
      neutralSpinStabilityConstant K C Ccap bStar Cfield c0 q *
        (α + α ^ 2) * (Fintype.card ι : ℝ) ≤ H := by
  let Cspin := conditionalCapConstant K C * Ccap
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hCspin : 0 ≤ Cspin := by
    change 0 ≤ (C ^ (5 / 2 : ℝ) / (K / 2) ^ (3 / 2 : ℝ)) * Ccap
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hC _)
      (Real.rpow_nonneg (div_nonneg hK.le zero_le_two) _)) hCcap
  have hPartition : ∀ b : ℝ, 0 < b → b ≤ bStar → ∀ σ : Mask ι,
      b * (∫ Y, probePenalty (reciprocalSquareWeights (x Y)) σ ∂μ) -
        Cspin * (q : ℝ) * b ^ (5 / 2 : ℝ) *
          (∫ Y, anchorPenalty (reciprocalSquareWeights (x Y)) σ ∂μ) ≤ probeKinetic T σ := by
    intro b hb hbLe σ
    have h :=
      integrate_partition_cost_from_normalized_spin_fibres (ν σ) νx
        (mass σ) (Tf σ) (near σ) (anchor σ) (ρ σ) (W σ) K (q : ℝ) C Ccap b
        hK hqR hC hCcap hb.le (hITf σ) (hINf σ) (hIAf σ) (hFibre b hb hbLe σ)
    rw [hProbes σ, hAnchors σ, hKinetic σ] at h
    exact h
  let k := hardyConstant Cspin (q : ℝ) bStar
  have hk : 0 < k := hardyConstant_pos hCspin hqR.le hbStar
  have hTrueHardy :=
    integrated_all_spin_nearest_neighbor_hardy μ (fun Y => reciprocalSquareWeights (x Y))
      T Cspin (q : ℝ) bStar hCspin hqR.le hbStar hP hA hFull hPartition
  change k * (∫ Y, totalPenalty (reciprocalSquareWeights (x Y)) ∂μ) ≤ ∑ i, T i at hTrueHardy
  rw [integrated_totalPenalty_eq_reciprocal_nearest μ x hCollisionFree] at hTrueHardy
  have hEq : (fun Y => totalPenalty (reciprocalSquareWeights (x Y))) =ᵐ[μ]
      (fun Y => ∑ i, (nearestSeparation (x Y) i)⁻¹ ^ (2 : ℕ)) := by
    filter_upwards [hCollisionFree] with Y hY
    change totalPenalty (reciprocalSquareWeights (x Y)) =
      ∑ i, (nearestSeparation (x Y) i)⁻¹ ^ (2 : ℕ)
    unfold totalPenalty
    exact Finset.sum_congr rfl (fun i _ => real_fullPenalty_eq_actual_nearest (x Y) hY i)
  have hd : ∀ᵐ Y ∂μ, ∀ i, 0 < nearestSeparation (x Y) i := by
    filter_upwards [hCollisionFree] with Y hY
    exact nearestSeparation_pos (x Y) hY
  exact neutral_shifted_form_stability_of_nearest_hardy μ
    (fun Y i => nearestSeparation (x Y) i) α Cfield c0 k H (∑ i, T i) G
    hμ hα hCfield hc0 hk hG hd hIR (hFull.congr hEq) hTrueHardy hShifted

end NeutralFrohlichSplit

#print axioms NeutralFrohlichLT.integrate_partition_cost_from_normalized_spin_fibres
#print axioms NeutralFrohlichSplit.neutral_form_main_lower_bound_from_fibre_estimates
