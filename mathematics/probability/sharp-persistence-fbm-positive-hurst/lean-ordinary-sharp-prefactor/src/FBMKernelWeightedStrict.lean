import FBMKernelWeightedNorm
import Mathlib.Algebra.Order.Group.PosPart

/-!
Strict weak-norm decrease on the actual left-mean-zero hyperplane.
The genuine row positivity forces both signed parts to become
strictly positive on D. This rules out all real nondecaying
complementary modes through compactness, with no complexification.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
local notation "E" => (Lp ℝ 2 m)
local notation "End" => (E →L[ℝ] E)

theorem wallMaskL2_apply_twice {D : Set X} (hD : MeasurableSet D) (f : E) :
    wallMaskL2 m hD (wallMaskL2 m hD f) = wallMaskL2 m hD f := by
  apply Lp.ext
  filter_upwards [wallMaskL2Fun_ae m hD (wallMaskL2 m hD f),wallMaskL2Fun_ae m hD f]
    with x hx hy
  change (wallMaskL2Fun m hD (wallMaskL2 m hD f)) x = (wallMaskL2Fun m hD f) x
  rw [hx]
  by_cases h : x ∈ D
  · rw [Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem h,hy,Set.indicator_of_notMem h]

private theorem realL2_posPart_supported {D : Set X} {f : E}
    (hf : ∀ᵐ x ∂m, x ∉ D → f x = 0) :
    ∀ᵐ x ∂m, x ∉ D → (f⁺ : E) x = 0 := by
  filter_upwards [hf,Lp.coeFn_sup f (0 : E),Lp.coeFn_zero ℝ 2 m] with x hx hSup hZero hD
  change (f ⊔ 0 : E) x = 0
  rw [hSup]
  change f x ⊔ (0 : E) x = 0
  rw [hZero,hx hD]
  change max (0 : ℝ) 0 = 0
  exact max_self _

private theorem realL2_neg_supported {D : Set X} {f : E}
    (hf : ∀ᵐ x ∂m, x ∉ D → f x = 0) :
    ∀ᵐ x ∂m, x ∉ D → (-f : E) x = 0 := by
  filter_upwards [hf,Lp.coeFn_neg f] with x hx hNeg hD
  rw [hNeg,Pi.neg_apply,hx hD,neg_zero]

private theorem realL2_mean_zero_parts_nonzero {D : Set X} (hD : MeasurableSet D)
    {f v : E} (hf : f ≠ 0) (hv : 0 ≤ v) (hvD : ∀ᵐ x ∂m.restrict D, 0 < v x)
    (hfD : ∀ᵐ x ∂m, x ∉ D → f x = 0) (hMean : ⟪v,f⟫_ℝ = 0) :
    (f⁺ : E) ≠ 0 ∧ (f⁻ : E) ≠ 0 := by
  constructor
  · intro hZero
    have hF₀ : f ≤ 0 := (le_posPart f).trans_eq hZero
    have hMass := realL2_support_mass_on_domain m hD (-f) (neg_ne_zero.mpr hf)
      (realL2_neg_supported m hfD)
    have hp := realL2_positive_inner_on_domain m hD hv (neg_nonneg.mpr hF₀) hvD hMass
    rw [inner_neg_right,hMean,neg_zero] at hp
    exact lt_irrefl _ hp
  · intro hZero
    have hF₀ : -f ≤ 0 := (show -f ≤ (f⁻ : E) from le_sup_left).trans_eq hZero
    have hp := realL2_positive_inner_on_domain m hD hv (neg_nonpos.mp hF₀) hvD
      (realL2_support_mass_on_domain m hD f hf hfD)
    rw [hMean] at hp
    exact lt_irrefl _ hp

theorem killedWeightedNorm_strict_mean_zero {D : Set X} (hD : MeasurableSet D)
    (hMass : 0 < m D) {S : End} (hS : ConePreserving (realL2PositiveCone m) S)
    {v : E} (hv : 0 ≤ v) (hvD : ∀ᵐ x ∂m.restrict D, 0 < v x) (hLeft : S.adjoint v = v)
    (hCut : ∀ x, wallMaskL2 m hD (S x) = S x)
    (hStrict : ∀ x : E, 0 ≤ x → x ≠ 0 → (∀ᵐ y ∂m, y ∉ D → x y = 0) →
      ∀ᵐ y ∂m.restrict D, 0 < S x y)
    {x : E} (hx : x ≠ 0) (hMean : ⟪v,x⟫_ℝ = 0) :
    killedWeightedNorm m hD v (S x) < killedWeightedNorm m hD v x := by
  have hA₀ : 0 ≤ S |x| - |S x| := sub_nonneg.mpr (realL2_positiveOperator_abs_le m hS x)
  have hEq : ⟪v,S |x|⟫_ℝ = ⟪v,|x|⟫_ℝ := by rw [← ContinuousLinearMap.adjoint_inner_left,hLeft]
  by_cases hxM : x = wallMaskL2 m hD x
  · let f : E := x⁺
    let g : E := x⁻
    have hXD := realL2_indicator_supported m hD hxM
    obtain ⟨hf,hg⟩ := realL2_mean_zero_parts_nonzero m hD hx hv hvD hXD hMean
    have hfD := realL2_posPart_supported m hXD
    have hgD : ∀ᵐ y ∂m, y ∉ D → g y = 0 :=
      realL2_posPart_supported m (realL2_neg_supported m hXD)
    have hfP : ∀ᵐ y ∂m.restrict D, 0 < S f y := hStrict f (posPart_nonneg _) hf hfD
    have hgP : ∀ᵐ y ∂m.restrict D, 0 < S g y := hStrict g (negPart_nonneg _) hg hgD
    have hSum : S |x| = S f + S g := by
      rw [← posPart_add_negPart x,map_add]
    have hDiff : S x = S f - S g := by
      nth_rw 1 [← posPart_sub_negPart x]
      rw [map_sub]
    let A : E := S |x| - |S x|
    have hAP : ∀ᵐ y ∂m.restrict D, 0 < A y := by
      filter_upwards [hfP,hgP,ae_restrict_of_ae (s := D) (Lp.coeFn_sub (S |x|) (|S x| : E)),
        ae_restrict_of_ae (s := D) (Lp.coeFn_abs (S x)),
        ae_restrict_of_ae (s := D) (Lp.coeFn_add (S f) (S g)),
        ae_restrict_of_ae (s := D) (Lp.coeFn_sub (S f) (S g))] with y hpy hqy hA hB hC hD'
      change 0 < (S |x|-|S x| : E) y
      rw [hA,Pi.sub_apply,hB,hSum,hDiff,hC,hD',Pi.add_apply,Pi.sub_apply]
      apply sub_pos.mpr
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have hAM : 0 < m.restrict D (Function.support (A : X → ℝ)) := by
      have e : Function.support (A : X → ℝ) =ᵐ[m.restrict D] (univ : Set X) :=
        eventuallyEq_univ.mpr (hAP.mono fun _ hy ↦ hy.ne')
      rw [measure_congr e,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      exact hMass
    have hInner := realL2_positive_inner_on_domain m hD hv hA₀ hvD hAM
    change 0 < ⟪v,S |x| - |S x|⟫_ℝ at hInner
    rw [inner_sub_right,hEq] at hInner
    unfold killedWeightedNorm
    rw [hCut,_root_.sub_self,norm_zero,add_zero]
    exact (sub_pos.mp hInner).trans_le (le_add_of_nonneg_right (norm_nonneg _))
  · have hInner := realL2_abs_nonneg_pairing m hv hA₀
    rw [inner_sub_right,hEq] at hInner
    unfold killedWeightedNorm
    rw [hCut,_root_.sub_self,norm_zero,add_zero]
    exact (sub_nonneg.mp hInner).trans_lt
      (lt_add_of_pos_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxM)))

#print axioms wallMaskL2_apply_twice
#print axioms killedWeightedNorm_strict_mean_zero

end PositiveHurstFBM
