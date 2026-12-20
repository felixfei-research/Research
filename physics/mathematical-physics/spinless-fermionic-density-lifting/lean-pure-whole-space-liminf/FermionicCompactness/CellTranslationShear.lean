import Mathlib.MeasureTheory.Group.Prod

/-!
# From literal within-cell variances to global translation energy

Lebesgue shear (x,h) ↦ (x,x+h) simultaneously moves all disjoint product
cells to their genuine displacement geometry. All increments are
nonnegative; a restriction to the displacement box and Tonelli therefore
controls the actual sum of local variances. This is the measure-theoretic
mechanism for the finite-rank compactness bound, not a supplied local
Poincaré inequality.
-/
open Set Filter MeasureTheory
open scoped ENNReal BigOperators Function
namespace FermionicCompactness

set_option maxHeartbeats 600000

variable {X K : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [Fintype K]
variable (μ : Measure X) [SigmaFinite μ] [Measure.IsAddLeftInvariant μ]

noncomputable def globalSquaredIncrement (u : X → ℝ) (p : X × X) : ℝ≥0∞ :=
  ENNReal.ofReal ((u p.2-u p.1)^2)

/-- The actual disjoint pair-cell contributions are bounded by the actual
global positive integral over all displacements between points of a cell. -/
theorem sum_cell_increments_le_translation_region
    (Q : K → Set X) (hQ : ∀ k, MeasurableSet (Q k)) (hD : Pairwise (Disjoint on Q))
    (B : Set X) (hB : MeasurableSet B)
    (hDisp : ∀ k x y, x ∈ Q k → y ∈ Q k → y-x ∈ B)
    (u : X → ℝ) (hu : Measurable u) :
    (∑ k, ∫⁻ x in Q k, ∫⁻ y in Q k, ENNReal.ofReal ((u y-u x)^2) ∂μ ∂μ) ≤
    ∫⁻ h in B, ∫⁻ x, ENNReal.ofReal ((u (x+h)-u x)^2) ∂μ ∂μ := by
  classical
  let L := globalSquaredIncrement u
  have hL : Measurable L :=
    (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).pow_const 2).ennreal_ofReal
  let Q₂ (k : K) := Q k ×ˢ Q k
  let C := ⋃ k, Q₂ k
  let R := (univ : Set X) ×ˢ B
  let T (p : X × X) := (p.1, p.1+p.2)
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add μ μ
  have hQ₂ (k : K) : MeasurableSet (Q₂ k) := (hQ k).prod (hQ k)
  have hC : MeasurableSet C := MeasurableSet.iUnion hQ₂
  have hR : MeasurableSet R := MeasurableSet.univ.prod hB
  have hD₂ : Pairwise (Disjoint on Q₂) := by
    intro j k hjk
    exact (hD hjk).set_prod_left _ _
  have hQInt (k : K) :
      (∫⁻ p in Q₂ k, L p ∂(μ.prod μ)) =
      ∫⁻ x in Q k, ∫⁻ y in Q k, ENNReal.ofReal ((u y-u x)^2) ∂μ ∂μ :=
    setLIntegral_prod L hL.aemeasurable
  have hShear (p : X × X) : T p ∈ C → p ∈ R := by
    intro hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    have hx : p.1 ∈ Q k := hk.1
    have hy : p.1+p.2 ∈ Q k := hk.2
    have hb := hDisp k p.1 (p.1+p.2) hx hy
    have hId : (p.1+p.2)-p.1 = p.2 := by abel
    rw [hId] at hb
    exact ⟨mem_univ _,hb⟩
  have hPoint (p : X × X) : C.indicator L (T p) ≤ R.indicator (L ∘ T) p := by
    by_cases hc : T p ∈ C
    · have hr := hShear p hc
      simp only [indicator_of_mem hc, indicator_of_mem hr, Function.comp_apply, le_refl]
    · rw [indicator_of_notMem hc]
      exact zero_le _
  have hRev : (∫⁻ p in R, (L ∘ T) p ∂(μ.prod μ)) =
      ∫⁻ h in B, ∫⁻ x, ENNReal.ofReal ((u (x+h)-u x)^2) ∂μ ∂μ := by
    unfold R
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact lintegral_prod_symm (L ∘ T) (hL.comp hT.measurable).aemeasurable
  calc
    _ = ∑ k, ∫⁻ p in Q₂ k, L p ∂(μ.prod μ) := Finset.sum_congr rfl fun k _ => (hQInt k).symm
    _ = ∫⁻ p in C, L p ∂(μ.prod μ) := by
      rw [lintegral_iUnion hQ₂ hD₂ L, tsum_fintype]
    _ = ∫⁻ p, C.indicator L p ∂(μ.prod μ) := (lintegral_indicator hC L).symm
    _ = ∫⁻ p, C.indicator L (T p) ∂(μ.prod μ) := (hT.lintegral_comp (hL.indicator hC)).symm
    _ ≤ ∫⁻ p, R.indicator (L ∘ T) p ∂(μ.prod μ) := lintegral_mono hPoint
    _ = ∫⁻ p in R, (L ∘ T) p ∂(μ.prod μ) := lintegral_indicator hR _
    _ = _ := hRev

end FermionicCompactness
