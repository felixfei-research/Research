import FermionicReservoir.LatticeNormalizedKinetics
import FermionicReservoir.GridLocalizedDerivativeEnergy

/-!
# Actual total localized derivative energy, before normalizing masses

The full countable sum is taken in ENNReal, with Lebesgue Tonelli. The
underlying integrands are measurable, genuinely localized derivatives,
and only the exact finite set at each point contributes. The resulting
finite real bound requires no previously assumed summability.
-/

open Filter Set MeasureTheory
open scoped BigOperators ENNReal
namespace FermionicReservoir

variable {d : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

noncomputable def localizedRootEnergyBound (s : ℝ) (a : AxisCell d → ℝ)
    (q : Euc d → ℝ) : ℝ :=
  2*(∫ x, q x^2) + 2*((Real.pi/2)^2/s^2)*(∫ x, (a (axisSplit d x))^2)

theorem localizedRootEnergyBound_nonneg (s : ℝ) (a : AxisCell d → ℝ) (q : Euc d → ℝ) :
    0 ≤ localizedRootEnergyBound s a q := by
  unfold localizedRootEnergyBound
  positivity

theorem localizedRootEnergy_ennreal_tsum_le {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q) :
    (∑' k : ReservoirIndex d, ENNReal.ofReal (localizedRootEnergy s a i q k)) ≤
      ENNReal.ofReal (localizedRootEnergyBound s a q) := by
  let f (k : ReservoirIndex d) (x : Euc d) : ℝ :=
    (localizedRootDerivative s a i q k x)^2
  let Λ : ℝ := (Real.pi/2)^2/s^2
  let M (x : Euc d) : ℝ := 2*(q x)^2+2*Λ*(a (axisSplit d x))^2
  have hfM (k : ReservoirIndex d) : Measurable (f k) :=
    (localizedRootDerivative_measurable s a ha i q hq k).pow_const 2
  have hfI (k : ReservoirIndex d) : Integrable (f k) volume :=
    localizedRootDerivative_sq_integrable hs a ha haI i q hq hqI hW k
  have hUP : Integrable (fun x : Euc d => (a (axisSplit d x))^2) volume :=
    (axisSplit_measurePreserving d).integrable_comp_of_integrable haI
  have hMI : Integrable M volume := (hqI.const_mul 2).add (hUP.const_mul (2*Λ))
  have hM (x : Euc d) : 0 ≤ M x := by unfold M Λ; positivity
  have hPt (x : Euc d) : (∑' k, ENNReal.ofReal (f k x)) ≤ ENNReal.ofReal (M x) := by
    let S := gridCorners s x
    have hfZ (k : ReservoirIndex d) (hk : k ∉ S) : f k x = 0 := by
      simp [f, localizedRootDerivative, gridWeight_eq_zero hk, gridPartial_eq_zero hk i]
    have heR : (∑' k : ReservoirIndex d, f k x) = ∑ k ∈ S, f k x :=
      tsum_eq_sum (s := S) hfZ
    have heE : (∑' k : ReservoirIndex d, ENNReal.ofReal (f k x)) =
        ∑ k ∈ S, ENNReal.ofReal (f k x) := by
      apply tsum_eq_sum (s := S)
      intro k hk
      rw [hfZ k hk, ENNReal.ofReal_zero]
    have hOf : ENNReal.ofReal (∑ k ∈ S, f k x) = ∑ k ∈ S, ENNReal.ofReal (f k x) :=
      ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg (localizedRootDerivative s a i q k x))
    rw [heE, ← hOf, ← heR]
    apply ENNReal.ofReal_le_ofReal
    simpa only [f, localizedRootDerivative, M, Λ, mul_assoc, mul_comm, mul_left_comm] using
      gridLocalizedDerivative_square_tsum_le s x i (a (axisSplit d x)) (q x)
  change (∑' k, ENNReal.ofReal (∫ x, f k x)) ≤ _
  simp_rw [ofReal_integral_eq_lintegral_ofReal (hfI _) (Eventually.of_forall (fun _ => sq_nonneg _))]
  rw [← lintegral_tsum (fun k => (hfM k).ennreal_ofReal.aemeasurable)]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (M x) := lintegral_mono hPt
    _ = ENNReal.ofReal (∫ x, M x) :=
      (ofReal_integral_eq_lintegral_ofReal hMI (Eventually.of_forall hM)).symm
    _ = _ := by
      congr 1
      unfold M localizedRootEnergyBound
      rw [integral_add (hqI.const_mul 2) (hUP.const_mul (2*Λ)), integral_const_mul, integral_const_mul]

theorem active_localizedRootEnergy_ennreal_tsum_le {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q) :
    (∑' k : ActiveReservoirIndex s a, ENNReal.ofReal (localizedRootEnergy s a i q k.val)) ≤
      ENNReal.ofReal (localizedRootEnergyBound s a q) :=
  (ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun k : ActiveReservoirIndex s a => k.val) from Subtype.val_injective)
    (fun k => ENNReal.ofReal (localizedRootEnergy s a i q k))).trans
      (localizedRootEnergy_ennreal_tsum_le hs a ha haI i q hq hqI hW)

end FermionicReservoir
