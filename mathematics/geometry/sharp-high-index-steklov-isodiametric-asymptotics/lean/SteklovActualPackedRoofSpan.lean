import SteklovActualRoofPacking
import SteklovActualClosedCollarAssembly

/-!
A true finite dimensional strictly negative space extending from all
the protected windows on one actual roof. The coefficient comes from
the sum of literal rotated lengths; the cardinal deficit is the fixed
mesh size. No negative-index estimate is assumed.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace SharpSteklov
namespace DiameterAlignedBody

theorem actual_roof_packed_negative_span (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀)) :
    let C := (t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      (3/4)*C-(goodCollarCellCount:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ u∈W,∀ z∈K.carrier,z∉K.actualUpperCollarSupport H₀ → u z=0) := by
  classical
  let C := (t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀))/Real.pi
  let Wn := goodCollarWindows K.roof
  let S (i : Wn) := K.actualRoofWindowBuffer H₀ i.val
  let L (i : ℕ) := goodCollarRotatedLength K.roof i
  have hCN : 0≤C := div_nonneg hT Real.pi_pos.le
  have hLocal (i : Wn) :
      ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
        L i*C-1≤(Module.finrank ℝ W:ℝ) ∧
        (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ M,LipschitzWith M u) ∧
        (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
        (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
        (∀ u∈W,∀ z∈K.carrier,z∉S i → u z=0) := by
    obtain ⟨c,had,hLip,hFit,hTop,hRoof,hBuffer⟩ :=
      K.actual_uniform_fitted_roof_window hH hWide i.property
    obtain ⟨V,hFin,hDim,hAdm,hNe,hQ,hSup⟩ :=
      K.actual_fitted_one_sided_D_collar_count (η := 2*goodCollarSlopeWidth)
        had (actualCommonCollarHalfDepth_positive hH) (by norm_num [goodCollarSlopeWidth])
        (by norm_num [goodCollarSlopeWidth]) ht hLip hFit hTop hRoof
    refine ⟨V,hFin,?_,hAdm,hNe,hQ,?_⟩
    · have hA : (1:ℝ)+4*(2*goodCollarSlopeWidth)=27/25 := by norm_num [goodCollarSlopeWidth]
      rw [hA] at hDim
      simpa only [C,L,goodCollarRotatedLength,mul_div_assoc] using hDim
    · intro u hu z hz hNS
      by_contra hVal
      obtain ⟨hX,hY⟩ := hSup u hu z hz hVal
      exact hNS (hBuffer z hX hY)
  choose V hFin hDim hAd hNeg hQ hSup using hLocal
  have hD : Pairwise fun i j : Wn => Disjoint (S i) (S j) := by
    intro i j hij
    exact K.actualRoofWindowBuffer_pairwise H₀ (fun h => hij (Subtype.ext h))
  obtain ⟨W,hWS,hWD,hWA,hWN,hWQ,hWB⟩ :=
    K.actual_closed_disjoint_collar_spaces_assemble t S V
      (fun i => K.actualRoofWindowBuffer_closed H₀ i.val) hD hFin
      (fun i u hu => ⟨(hAd i u hu).1,(hAd i u hu).2,hSup i u hu⟩) hNeg hQ
  have hL : (3/4:ℝ)≤∑ i : Wn,L i.val := by
    rw [Finset.sum_coe_sort]
    simpa only [actualCollarSideGraph,Bool.false_eq_true,if_false] using
      K.actual_good_collars_projected_length false
  have hCard : (Fintype.card Wn:ℝ)≤(goodCollarCellCount:ℝ) := by
    rw [Fintype.card_coe]
    have e : Wn.card≤goodCollarCellCount := (Finset.card_le_card (Finset.filter_subset
      (fun i => ¬ goodCollarSlopeWidth < collarGridSpread K.roof goodCollarTrim goodCollarCellCount i)
      (Finset.range goodCollarCellCount))).trans_eq (Finset.card_range goodCollarCellCount)
    exact_mod_cast e
  refine ⟨W,hWS,?_,hWA,hWN,hWQ,?_⟩
  · have hSum : (∑ i : Wn,(L i*C-1))≤∑ i : Wn,(Module.finrank ℝ (V i):ℝ) :=
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hDim i
    rw [hWD,Nat.cast_sum]
    refine le_trans ?_ hSum
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hL hCN) hCard
  · intro u hu z hz hZ
    exact hWB u hu z hz (fun i h => hZ h.2)

#print axioms actual_roof_packed_negative_span
end DiameterAlignedBody
end SharpSteklov
