import FermionicRecovery.PhysicalDeficitFisher
import FermionicRecovery.StrongRecoveryFromActualDeficit

/-!
# Actual physical deficit mass and quantitative reservoir cost
The exact square root of the physical scalar slack plus real lost fibers
has total mass exactly equal to their total L² mass. Its true per-axis
weak root derivative is charged to those same sources, so the total
localized reservoir cost receives coefficient one for the actual
physical Fisher contribution.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1100000

variable {d n m : ℕ}

theorem actual_physical_deficit_mass_exact
    (s : PhysicalPoint d → ℝ) (f : Fin m → PhysicalConfig d n → ℝ)
    (hs₂ : Integrable (fun x => s x^2) volume)
    (hf₂ : ∀ j, Integrable (fun X => (f j X)^2) volume) :
    (∫ x, (actualPhysicalDeficitRoot s f x)^2) =
      (∫ x, s x^2)+∑ j, ∫ X, (f j X)^2 := by
  let ν : Measure (Fin n → PhysicalPoint d) := volume
  let T : (PhysicalPoint d × (Fin n → PhysicalPoint d)) ≃ᵐ PhysicalConfig d n :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm
  have hT : MeasurePreserving T (volume.prod ν) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm _
  have hTX (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) : T z = Fin.cons z.1 z.2 := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [T,MeasurableEquiv.piFinSuccAbove]
  let F (j : Fin m) (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) := (f j (T z))^2
  have hF (j : Fin m) : Integrable (F j) (volume.prod ν) := hT.integrable_comp_of_integrable (hf₂ j)
  have hR : (fun x => (actualPhysicalDeficitRoot s f x)^2) =
      (fun x => s x^2+∑ j, ∫ y, F j (x,y) ∂ν) := by
    funext x
    simp only [actualPhysicalDeficitRoot_sq,F,hTX,ν]
  have hI (j : Fin m) : Integrable (fun x => ∫ y, F j (x,y) ∂ν) volume := (hF j).integral_prod_left
  rw [hR,integral_add hs₂ (integrable_finset_sum _ (fun j _ => hI j)),integral_finset_sum _ (fun j _ => hI j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (integral_prod _ (hF j)).symm.trans (hT.integral_comp' (fun X => (f j X)^2))

theorem literal_physical_deficit_cost_from_true_components
    (δ : ℝ) (s : PhysicalPoint d → ℝ) (f : Fin m → PhysicalConfig d n → ℝ)
    (hs : Measurable s) (hs₂ : Integrable (fun x => s x^2) volume)
    (hf : ∀ j, Measurable (f j)) (hf₂ : ∀ j, Integrable (fun X => f j X^2) volume)
    (p : Fin (d+1) → PhysicalPoint d → ℝ)
    (q : Fin m → Fin (d+1) → PhysicalConfig d n → ℝ)
    (hpM : ∀ i, Measurable (p i)) (hp₂ : ∀ i, Integrable (fun x => (p i x)^2) volume)
    (hqM : ∀ j i, Measurable (q j i)) (hq₂ : ∀ j i, Integrable (fun X => (q j i X)^2) volume)
    (hp : ∀ i, IsWeakEuclidCoordDerivative i s (p i))
    (hq : ∀ j i, IsWeakDirectionalDerivative (μ := volume)
      (latticeCoordinateDirection (0 : Fin (n+1)) i) (f j) (q j i)) :
    let R := actualPhysicalDeficitRoot s f
    let B : AxisCell d → ℝ := R ∘ (axisSplit d).symm
    Measurable B ∧ (∀ x, 0 ≤ B x) ∧ Integrable (fun x => B x^2) (AxisCellVolume d) ∧
    ∃ g : Fin (d+1) → PhysicalPoint d → ℝ,
      (∀ i, Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (B ∘ axisSplit d) (g i)) ∧
      actualRootKineticPlusLocalization δ B g ≤
        ((∑ i, ∫ x, (p i x)^2)+∑ j, ∑ i, ∫ X, (q j i X)^2)+
        (δ^2)⁻¹*((∫ x, s x^2)+∑ j, ∫ X, (f j X)^2) := by
  let R := actualPhysicalDeficitRoot s f
  let B := R ∘ (axisSplit d).symm
  obtain ⟨hRM,hR₀,hR₂,g,hg,hK⟩ :=
    literal_physical_deficit_root_weak_Fisher s f hs hs₂ hf hf₂ p q hpM hp₂ hqM hq₂ hp hq
  have hBack : B ∘ axisSplit d = R := by funext x; simp only [B,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  have hInv := (axisSplit_measurePreserving d).symm (axisSplit d)
  refine ⟨hRM.comp (axisSplit d).symm.measurable,fun x => hR₀ _,hInv.integrable_comp_of_integrable hR₂,
    g,fun i => ?_,?_⟩
  · change Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (B ∘ axisSplit d) (g i)
    rw [hBack]
    exact hg i
  · unfold actualRootKineticPlusLocalization
    change (∑ i, ∫ x, (g i x)^2)+(δ^2)⁻¹*(∫ x, (B (axisSplit d x))^2) ≤ _
    simp only [B,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
    rw [actual_physical_deficit_mass_exact s f hs₂ hf₂]
    exact add_le_add_right hK _

end FermionicRecovery
