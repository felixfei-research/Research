import FermionicCompactness.GenuineFiniteRankBound
import FermionicCompactness.PureL2FiniteRankClosure
import FermionicCompactness.PhysicalCubeTranslationEnergy
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Strong L² compactness from actual physical kinetic energy and tightness

For real pure amplitudes this proves the subsequence, not a compactness
hypothesis. All approximation cells have the displayed mesh and every
translation estimate comes from actual weak derivatives. Spatial tightness
is still an input here; the actual marginal module supplies it from the
one-body density of the same states.
-/
open MeasureTheory Filter Set Function
open scoped BigOperators ENNReal Topology
namespace FermionicCompactness
set_option maxHeartbeats 900000

variable {d n : ℕ}
private noncomputable abbrev μ (d n : ℕ) := (volume : Measure (PhysicalConfig d n))

theorem concreteGrid_error_of_actualWeak
    {s : ℝ} (hs : 0 < s) (o : ℝ) (m : ℕ)
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) (μ d n))
    (g : PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (hg : ∀ p, Measurable (g p) ∧ Integrable (fun x => g p x^2) (μ d n) ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := μ d n)
        (FermionicReservoir.latticeCoordinateDirection p.1 p.2) u (g p)) :
    let e := Fintype.equivFin (BoxIndex d n m)
    let Q (j : Fin (Fintype.card (BoxIndex d n m))) := configurationBox o s (e.symm j)
    let D := Fintype.card (PhysicalAxis d n)
    (∫ x, (u x-finiteCellApproximation (μ := μ d n) Q u x)^2 ∂(μ d n)) ≤
      (∫ x in (⋃ j, Q j)ᶜ, u x^2 ∂(μ d n)) +
        (2:ℝ)^D * D * s^2 * ∑ p, ∫ x, g p x^2 ∂(μ d n) := by
  classical
  let e := Fintype.equivFin (BoxIndex d n m)
  let Q (j : Fin (Fintype.card (BoxIndex d n m))) := configurationBox o s (e.symm j)
  let D := Fintype.card (PhysicalAxis d n)
  let v := s^D
  let B := configurationCube d n (-s) s
  let A : ℝ := (D:ℝ)*s^2*(∑ p, ∫ x, g p x^2 ∂(μ d n))
  have hv : 0 < v := pow_pos hs _
  have hQ (j : Fin (Fintype.card (BoxIndex d n m))) : MeasurableSet (Q j) :=
    configurationBox_measurableSet o s (e.symm j)
  have hV (j : Fin (Fintype.card (BoxIndex d n m))) : ((μ d n) (Q j)).toReal = v := by
    rw [configurationBox_volume o hs (e.symm j), ENNReal.toReal_ofReal hv.le]
  have hDisj : Pairwise (Disjoint on Q) := fun j k hjk =>
    configurationBox_disjoint d n m o hs (fun h => hjk (e.symm.injective h))
  have hVolB : (μ d n) B = ENNReal.ofReal ((2*s)^D) := by
    rw [configurationCube_volume (by linarith : -s ≤ s)]
    congr 2 <;> ring
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (Finset.sum_nonneg fun p _ => integral_nonneg fun _ => sq_nonneg _)
  have hTr (w : PhysicalConfig d n) (hw : w ∈ B) :
      (∫⁻ x, ENNReal.ofReal ((u (x+w)-u x)^2) ∂(μ d n)) ≤ ENNReal.ofReal A := by
    calc
      _ = ENNReal.ofReal (∫ x, (configurationIncrement u w x)^2 ∂(μ d n)) :=
        (ofReal_integral_eq_lintegral_ofReal (configurationIncrement_sq_integrable u hu hI w)
          (Eventually.of_forall fun x => sq_nonneg (configurationIncrement u w x))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (configuration_cube_increment_from_actual_weak u hu hI g hg hs hw)
  have h0 :=
    finiteCellApproximation_genuine_translation_bound (μ d n) Q hQ hDisj v hv hV B
      (configurationCube_measurableSet d n (-s) s)
      (fun j _ _ hx hy => configurationBox_pair_displacement o (e.symm j) hx hy)
      u hu hI (ENNReal.ofReal A) hTr
  have hC : v⁻¹*((2*s)^D*A) = (2:ℝ)^D * D * s^2 * ∑ p, ∫ x, g p x^2 ∂(μ d n) := by
    rw [mul_pow]
    have hAlgebra : v⁻¹*(((2:ℝ)^D*v)*A) = (2:ℝ)^D*A := by
      calc
        _ = (v⁻¹*v)*((2:ℝ)^D*A) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hv.ne', one_mul]
    rw [hAlgebra]
    simp only [A]
    ring
  have hn : 0 ≤ ∫ x in (⋃ j, Q j)ᶜ, u x^2 ∂(μ d n) := integral_nonneg (fun _ => sq_nonneg _)
  have hI0 : 0 ≤ ∫ x, (u x-finiteCellApproximation (μ := μ d n) Q u x)^2 ∂(μ d n) :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hLoss : 0 ≤ v⁻¹*((2*s)^D*A) := by positivity
  rw [hVolB, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*s)^D), ← ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),
    ← ENNReal.ofReal_add hn hLoss] at h0
  have hReal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hLoss)).mp h0
  rwa [hC] at hReal

theorem strongL2_subsequence_of_physical_weak_kinetic_and_cube_tightness
    (u : ℕ → PhysicalConfig d n → ℝ) (hu : ∀ k, Measurable (u k))
    (hI : ∀ k, Integrable (fun x => (u k x)^2) (μ d n))
    (g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℝ)
    (hg : ∀ k p, Measurable (g k p) ∧ Integrable (fun x => g k p x^2) (μ d n) ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := μ d n)
        (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (u k) (g k p))
    (A K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ k, (∫ x, (u k x)^2 ∂(μ d n)) ≤ A)
    (hEnergy : ∀ k, (∑ p, ∫ x, (g k p x)^2 ∂(μ d n)) ≤ K)
    (hTight : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧
      ∀ k, (∫ x in (configurationCube d n (-R) R)ᶜ, u k x^2 ∂(μ d n)) ≤ η) :
    let U (k : ℕ) : Lp ℝ 2 (μ d n) :=
      ((memLp_two_iff_integrable_sq (hu k).aestronglyMeasurable).mpr (hI k)).toLp (u k)
    ∃ ψ : Lp ℝ 2 (μ d n), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 ψ) := by
  apply strongL2_subsequence_of_cell_approximation u hu hI A hA
  intro ε hε
  obtain ⟨R,hR,hTail⟩ := hTight (ε^2/2) (by positivity)
  let D := Fintype.card (PhysicalAxis d n)
  let C : ℝ := (2:ℝ)^D * D * K
  have hC : 0 ≤ C := by positivity
  let s : ℝ := min 1 (ε^2/(2*(C+1)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hS : s*(2*(C+1)) ≤ ε^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs₂ : s^2 ≤ s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hLoss : C*s^2 ≤ ε^2/2 := by
    calc
      _ ≤ C*s := mul_le_mul_of_nonneg_left hs₂ hC
      _ ≤ (C+1)*s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      _ ≤ ε^2/2 := by nlinarith only [hS]
  obtain ⟨m,hm⟩ := exists_nat_ge (2*R/s)
  have hm' : R ≤ -R + (m:ℝ)*s := by
    linarith [(div_le_iff₀ hs).mp hm]
  let e := Fintype.equivFin (BoxIndex d n m)
  let Q (j : Fin (Fintype.card (BoxIndex d n m))) := configurationBox (-R) s (e.symm j)
  refine ⟨_,Q,(fun j => configurationBox_measurableSet (-R) s (e.symm j)), ?_, ?_⟩
  · intro j
    rw [configurationBox_volume (-R) hs (e.symm j), ENNReal.toReal_ofReal (by positivity)]
    exact ⟨by positivity, ENNReal.ofReal_ne_top⟩
  · intro k
    have hcover : configurationCube d n (-R) R ⊆ ⋃ j, Q j := by
      rw [show (⋃ j, Q j) = ⋃ b : BoxIndex d n m, configurationBox (-R) s b from
        e.symm.surjective.iUnion_comp _]
      exact (configurationCube_subset le_rfl hm').trans (configurationCube_covered d n m (-R) hs)
    have hSmallTail : (∫ x in (⋃ j, Q j)ᶜ, u k x^2 ∂(μ d n)) ≤ ε^2/2 := by
      refine (setIntegral_mono_set (hI k).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (compl_subset_compl.mpr hcover))).trans (hTail k)
    have hGrid := concreteGrid_error_of_actualWeak hs (-R) m (u k) (hu k) (hI k) (g k) (hg k)
    have hGridLoss : (2:ℝ)^D * D * s^2 * (∑ p, ∫ x, g k p x^2 ∂(μ d n)) ≤ ε^2/2 := by
      calc
        _ ≤ (2:ℝ)^D * D * s^2*K := mul_le_mul_of_nonneg_left (hEnergy k) (by positivity)
        _ = C*s^2 := by unfold C; ring
        _ ≤ _ := hLoss
    exact hGrid.trans ((add_le_add hSmallTail hGridLoss).trans_eq (by ring))

end FermionicCompactness
