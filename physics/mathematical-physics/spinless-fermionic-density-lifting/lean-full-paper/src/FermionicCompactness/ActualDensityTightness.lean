import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Genuine one-body marginal tightness controls physical configuration tails

This is the first part of the pure lower semicontinuity route. It works at the
actual product measure and actual first-coordinate contraction of a
permutation-invariant configuration intensity. It proves, rather than assumes,
that the probability any particle is outside a one-body region is bounded
by the true total one-body density mass there. It also establishes the L¹
contraction of the literal marginal. Neither full Rellich compactness nor
weak H¹ compactness is an input here.
-/

open Set Filter MeasureTheory
open scoped BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 650000

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
variable {n : ℕ}
abbrev Configuration (X : Type*) (n : ℕ) := Fin (n+1) → X
noncomputable abbrev configurationMeasure (n : ℕ) : Measure (Configuration X n) :=
  Measure.pi (fun _ : Fin (n+1) => μ)
noncomputable abbrev remainingMeasure (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ : Fin n => μ)

def coordinateEvent (j : Fin (n+1)) (A : Set X) : Set (Configuration X n) :=
  (fun Y : Configuration X n => Y j) ⁻¹' A

def anyParticleEvent (n : ℕ) (A : Set X) : Set (Configuration X n) :=
  ⋃ j : Fin (n+1), coordinateEvent j A

noncomputable def firstMarginalIntensity (U : Configuration X n → ℝ) (x : X) : ℝ :=
  ∫ y : Fin n → X, U (Fin.cons x y) ∂(remainingMeasure μ n)

noncomputable def physicalOneBodyIntensity (U : Configuration X n → ℝ) (x : X) : ℝ :=
  (((n+1 : ℕ) : ℝ)) * firstMarginalIntensity μ U x

private noncomputable def firstParticleChart (X : Type*) [MeasurableSpace X] (n : ℕ) :
    Configuration X n ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (0 : Fin (n+1))

private theorem firstParticleChart_preserving :
    MeasurePreserving (firstParticleChart X n) (configurationMeasure μ n)
      (μ.prod (remainingMeasure μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))

private theorem firstParticleChart_inv_cons (p : X × (Fin n → X)) :
    (firstParticleChart X n).symm p = Fin.cons p.1 p.2 := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [firstParticleChart, MeasurableEquiv.piFinSuccAbove]

private theorem firstParticle_restriction_eq_marginal
    (U : Configuration X n → ℝ) (hI : Integrable U (configurationMeasure μ n))
    (A : Set X) (hA : MeasurableSet A) :
    (∫ Y in coordinateEvent (0 : Fin (n+1)) A, U Y ∂(configurationMeasure μ n)) =
    ∫ x in A, firstMarginalIntensity μ U x ∂μ := by
  let E := (firstParticleChart X n).symm
  have hE : MeasurePreserving E (μ.prod (remainingMeasure μ n)) (configurationMeasure μ n) :=
    MeasurePreserving.symm (firstParticleChart X n) (firstParticleChart_preserving μ)
  let B := coordinateEvent (0 : Fin (n+1)) A
  have hB : MeasurableSet B := (measurable_pi_apply (0 : Fin (n+1))) hA
  let H := B.indicator U
  have hH : Integrable H (configurationMeasure μ n) := hI.indicator hB
  have hHC : Integrable (H ∘ E) (μ.prod (remainingMeasure μ n)) :=
    hE.integrable_comp_of_integrable hH
  have hHF (p : X × (Fin n → X)) :
      (H ∘ E) p = (A.indicator (fun x => U (Fin.cons x p.2))) p.1 := by
    have hE' : E p = Fin.cons p.1 p.2 := firstParticleChart_inv_cons p
    change B.indicator U (E p) = _
    rw [hE']
    by_cases hx : p.1 ∈ A
    · have hb : (Fin.cons p.1 p.2 : Configuration X n) ∈ B := by
        change (Fin.cons p.1 p.2 : Configuration X n) 0 ∈ A
        simpa only [Fin.cons_zero] using hx
      simp only [indicator_of_mem hb, indicator_of_mem hx]
    · have hb : (Fin.cons p.1 p.2 : Configuration X n) ∉ B := by
        change ¬ (Fin.cons p.1 p.2 : Configuration X n) 0 ∈ A
        simpa only [Fin.cons_zero] using hx
      simp only [indicator_of_notMem hb, indicator_of_notMem hx]
  have hEqI (x : X) :
      (∫ y, (H ∘ E) (x, y) ∂(remainingMeasure μ n)) =
      A.indicator (firstMarginalIntensity μ U) x := by
    simp_rw [hHF]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, firstMarginalIntensity]
    · simp only [indicator_of_notMem hx, integral_zero]
  rw [← integral_indicator hB, ← integral_indicator hA]
  change (∫ Y, H Y ∂(configurationMeasure μ n)) = _
  calc
    _ = ∫ p, (H ∘ E) p ∂(μ.prod (remainingMeasure μ n)) := (hE.integral_comp' H).symm
    _ = ∫ x, ∫ y, (H ∘ E) (x, y) ∂(remainingMeasure μ n) ∂μ :=
      integral_prod _ hHC
    _ = _ := integral_congr_ae (Eventually.of_forall hEqI)

private theorem coordinate_indicators_relabel_first
    (U : Configuration X n → ℝ)
    (hSymm : ∀ (σ : Equiv.Perm (Fin (n+1))),
      (fun Y : Configuration X n => U (Y ∘ σ)) =ᵐ[configurationMeasure μ n] U)
    (A : Set X) (hA : MeasurableSet A) (j : Fin (n+1)) :
    (∫ Y in coordinateEvent j A, U Y ∂(configurationMeasure μ n)) =
    ∫ Y in coordinateEvent (0 : Fin (n+1)) A, U Y ∂(configurationMeasure μ n) := by
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
  let E : Configuration X n ≃ᵐ Configuration X n :=
    MeasurableEquiv.piCongrLeft (fun _ => X) σ.symm
  have hE : MeasurePreserving E (configurationMeasure μ n) (configurationMeasure μ n) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n+1) => μ) σ.symm
  have hEY (Y : Configuration X n) : E Y = Y ∘ σ := by
    funext k
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm
      (β := fun _ : Fin (n+1) => X) Y (σ k)
    simpa only [E, Equiv.symm_apply_apply, Function.comp_apply] using h
  let B₀ := coordinateEvent (0 : Fin (n+1)) A
  let Bⱼ := coordinateEvent j A
  let H₀ := B₀.indicator U
  let Hⱼ := Bⱼ.indicator U
  have hSymmEval : (U ∘ E) =ᵐ[configurationMeasure μ n] U := by
    filter_upwards [hSymm σ] with Y hY
    simpa only [Function.comp_apply, hEY] using hY
  have hCoord (Y : Configuration X n) : E Y 0 = Y j := by
    rw [hEY]
    simp only [Function.comp_apply, σ, Equiv.swap_apply_left]
  have hH : (H₀ ∘ E) =ᵐ[configurationMeasure μ n] Hⱼ := by
    filter_upwards [hSymmEval] with Y hU
    change U (E Y) = U Y at hU
    change H₀ (E Y) = Hⱼ Y
    by_cases hx : Y j ∈ A
    · have hj : Y ∈ Bⱼ := hx
      have h0 : E Y ∈ B₀ := by change E Y 0 ∈ A; rw [hCoord]; exact hx
      unfold H₀ Hⱼ
      rw [indicator_of_mem h0, indicator_of_mem hj, hU]
    · have hj : Y ∉ Bⱼ := hx
      have h0 : E Y ∉ B₀ := by change ¬ E Y 0 ∈ A; rw [hCoord]; exact hx
      simp only [H₀, Hⱼ, indicator_of_notMem h0, indicator_of_notMem hj]
  have hB₀ : MeasurableSet B₀ := (measurable_pi_apply (0 : Fin (n+1))) hA
  have hBⱼ : MeasurableSet Bⱼ := (measurable_pi_apply j) hA
  rw [← integral_indicator hBⱼ, ← integral_indicator hB₀]
  change (∫ Y, Hⱼ Y ∂(configurationMeasure μ n)) = ∫ Y, H₀ Y ∂(configurationMeasure μ n)
  exact (integral_congr_ae hH.symm).trans
    (hE.integral_comp' H₀)

/-- The literal first marginal controls the actual event that any labeled
particle lies in A. Disjointness of the coordinate events is not assumed. -/
theorem configuration_union_tail_le_signed_state_marginal
    (U : Configuration X n → ℝ) (hI : Integrable U (configurationMeasure μ n))
    (hU : ∀ Y, 0 ≤ U Y)
    (hSymm : ∀ (σ : Equiv.Perm (Fin (n+1))),
      (fun Y : Configuration X n => U (Y ∘ σ)) =ᵐ[configurationMeasure μ n] U)
    (A : Set X) (hA : MeasurableSet A) :
    (∫ Y in anyParticleEvent n A, U Y ∂(configurationMeasure μ n)) ≤
      ∫ x in A, physicalOneBodyIntensity μ U x ∂μ := by
  classical
  let B := anyParticleEvent n A
  let C (j : Fin (n+1)) := coordinateEvent j A
  have hC (j : Fin (n+1)) : MeasurableSet (C j) := (measurable_pi_apply j) hA
  have hB : MeasurableSet B := MeasurableSet.iUnion hC
  have hNonneg (j : Fin (n+1)) (Y : Configuration X n) :
      0 ≤ (C j).indicator U Y := (indicator_nonneg (fun Z _ => hU Z)) Y
  have hPoint (Y : Configuration X n) : B.indicator U Y ≤ ∑ j, (C j).indicator U Y := by
    by_cases hY : Y ∈ B
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hY
      rw [indicator_of_mem hY]
      calc
        _ = (C j).indicator U Y := (indicator_of_mem hj U).symm
        _ ≤ _ := Finset.single_le_sum (fun k _ => hNonneg k Y) (Finset.mem_univ j)
    · rw [indicator_of_notMem hY]
      exact Finset.sum_nonneg (fun j _ => hNonneg j Y)
  have hIS : Integrable (fun Y => ∑ j, (C j).indicator U Y) (configurationMeasure μ n) :=
    integrable_finset_sum _ (fun j _ => hI.indicator (hC j))
  calc
    _ = ∫ Y, B.indicator U Y ∂(configurationMeasure μ n) := (integral_indicator hB).symm
    _ ≤ ∫ Y, ∑ j, (C j).indicator U Y ∂(configurationMeasure μ n) :=
      integral_mono (hI.indicator hB) hIS hPoint
    _ = ∑ j, ∫ Y in C j, U Y ∂(configurationMeasure μ n) := by
      rw [integral_finset_sum _ (fun j _ => hI.indicator (hC j))]
      simp only [integral_indicator, hC]
    _ = (((n+1 : ℕ) : ℝ)) * ∫ Y in C 0, U Y ∂(configurationMeasure μ n) := by
      simp only [C, coordinate_indicators_relabel_first μ U hSymm A hA,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      rw [firstParticle_restriction_eq_marginal μ U hI A hA]
      unfold physicalOneBodyIntensity
      rw [integral_const_mul]

theorem firstMarginalIntensity_L1_contracts
    (U : Configuration X n → ℝ) (hI : Integrable U (configurationMeasure μ n)) :
    (∫ x, |firstMarginalIntensity μ U x| ∂μ) ≤ ∫ Y, |U Y| ∂(configurationMeasure μ n) := by
  let E := (firstParticleChart X n).symm
  have hE : MeasurePreserving E (μ.prod (remainingMeasure μ n)) (configurationMeasure μ n) :=
    MeasurePreserving.symm (firstParticleChart X n) (firstParticleChart_preserving μ)
  let G (p : X × (Fin n → X)) := U (Fin.cons p.1 p.2)
  have hGE : U ∘ E = G := by
    funext p
    exact congrArg U (firstParticleChart_inv_cons p)
  have hGI : Integrable G (μ.prod (remainingMeasure μ n)) :=
    hGE ▸ hE.integrable_comp_of_integrable hI
  have hA : Integrable (fun p => |G p|) (μ.prod (remainingMeasure μ n)) := by
    simpa only [Real.norm_eq_abs] using hGI.norm
  have hM : Integrable (fun x => firstMarginalIntensity μ U x) μ := hGI.integral_prod_left
  have hN : Integrable (fun x => |firstMarginalIntensity μ U x|) μ := by
    simpa only [Real.norm_eq_abs] using hM.norm
  calc
    _ ≤ ∫ x, ∫ y, |G (x, y)| ∂(remainingMeasure μ n) ∂μ := by
      apply integral_mono hN hA.integral_prod_left
      intro x
      simpa only [firstMarginalIntensity, G, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := remainingMeasure μ n) (fun y => G (x, y)))
    _ = ∫ p, |G p| ∂(μ.prod (remainingMeasure μ n)) := (integral_prod _ hA).symm
    _ = _ := by
      have hComp := hE.integral_comp' (fun Y => |U Y|)
      have hj : ((fun Y => |U Y|) ∘ E) = fun p => |G p| :=
        funext fun p => congrArg abs (congrFun hGE p)
      change (∫ p, ((fun Y => |U Y|) ∘ E) p ∂(μ.prod (remainingMeasure μ n))) = _ at hComp
      rw [hj] at hComp
      exact hComp

end FermionicCompactness

namespace FermionicCompactness

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
variable {n : ℕ}

private theorem first_marginal_fiber_integrable
    (U : Configuration X n → ℝ) (hI : Integrable U (configurationMeasure μ n)) :
    ∀ᵐ x ∂μ, Integrable (fun y : Fin n → X => U (Fin.cons x y)) (remainingMeasure μ n) := by
  let E := (firstParticleChart X n).symm
  have hE : MeasurePreserving E (μ.prod (remainingMeasure μ n)) (configurationMeasure μ n) :=
    MeasurePreserving.symm (firstParticleChart X n) (firstParticleChart_preserving μ)
  have hAlias (p : X × (Fin n → X)) : E p = Fin.cons p.1 p.2 := firstParticleChart_inv_cons p
  have hI' := (hE.integrable_comp_of_integrable hI).prod_right_ae
  simpa only [Function.comp_apply, hAlias] using hI'

theorem actual_first_marginal_integrable
    (U : Configuration X n → ℝ) (hI : Integrable U (configurationMeasure μ n)) :
    Integrable (firstMarginalIntensity μ U) μ := by
  let E := (firstParticleChart X n).symm
  have hE : MeasurePreserving E (μ.prod (remainingMeasure μ n)) (configurationMeasure μ n) :=
    MeasurePreserving.symm (firstParticleChart X n) (firstParticleChart_preserving μ)
  have hAlias (p : X × (Fin n → X)) : E p = Fin.cons p.1 p.2 := firstParticleChart_inv_cons p
  simpa only [firstMarginalIntensity, Function.comp_apply, hAlias] using
    (hE.integrable_comp_of_integrable hI).integral_prod_left

theorem actual_one_body_marginal_L1_difference_bound
    (U V : Configuration X n → ℝ) (hU : Integrable U (configurationMeasure μ n))
    (hV : Integrable V (configurationMeasure μ n)) :
    (∫ x, |physicalOneBodyIntensity μ U x-physicalOneBodyIntensity μ V x| ∂μ) ≤
      ((n+1 : ℕ) : ℝ) * ∫ X, |U X-V X| ∂(configurationMeasure μ n) := by
  have hF : ∀ᵐ x ∂μ, firstMarginalIntensity μ (U-V) x =
      firstMarginalIntensity μ U x-firstMarginalIntensity μ V x := by
    filter_upwards [first_marginal_fiber_integrable μ U hU, first_marginal_fiber_integrable μ V hV]
      with x hx hy
    exact integral_sub hx hy
  calc
    _ = ((n+1 : ℕ) : ℝ)* ∫ x, |firstMarginalIntensity μ (U-V) x| ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      unfold physicalOneBodyIntensity
      rw [hx, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((n+1 : ℕ) : ℝ)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstMarginalIntensity_L1_contracts μ (U-V) (hU.sub hV)) (by positivity)

end FermionicCompactness
