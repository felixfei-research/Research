import CriticalRange.LiteralCriticalAffineBoxMassLaw
import CriticalRange.LiteralCriticalRangeUpperJoin
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # True affine tilings: expectation equality before image nonoverlap

For a fixed compact parameter set with actual affine subcells whose
critical volume multipliers sum to one, the actual mass scaling law
gives equality of expectations. Pathwise subadditivity and the
deterministic HLY cover budget then force saturation almost surely.
Only after that do we derive pairwise null image intersections.
This is not an injective sample-path claim, mixing, or the full
occupation identity. Source-only. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

/-- No cancellation at infinity is allowed. Saturation of measure
subadditivity under a finite measurable cover of finite total mass
forces the pairwise overlap to be null. -/
theorem actual_measure_inter_eq_zero_of_finite_union_saturation
    {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (U : I → Set X) (hm : ∀ i, MeasurableSet (U i))
    (hfin : μ (⋃ i, U i) ≠ ∞)
    (hsat : μ (⋃ i, U i) = ∑ i, μ (U i)) :
    ∀ i j, i≠j → μ (U i ∩ U j) = 0 := by
  classical
  intro i j hij
  let T : Finset I := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset I).erase i :=
    Finset.mem_erase.2 ⟨hij.symm,Finset.mem_univ j⟩
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  have hs : (∑ k ∈ T, μ (U k))+μ (U j)+μ (U i) = ∑ k, μ (U k) := by
    dsimp only [T]
    rw [Finset.sum_erase_add _ _ hj,Finset.sum_erase_add _ _ hi]
  have hCover : (⋃ k, U k) ⊆ (U i ∪ U j) ∪ (⋃ k ∈ T, U k) := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    by_cases hki : k=i
    · exact Or.inl (Or.inl (hki ▸ hk))
    by_cases hkj : k=j
    · exact Or.inl (Or.inr (hkj ▸ hk))
    · have hT : k ∈ T :=
        Finset.mem_erase.2 ⟨hkj,Finset.mem_erase.2 ⟨hki,Finset.mem_univ k⟩⟩
      exact Or.inr (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨hT,hk⟩⟩)
  have hSub : μ (⋃ k, U k) ≤ μ (U i ∪ U j)+(∑ k ∈ T, μ (U k)) := by
    calc
      _ ≤ μ ((U i ∪ U j) ∪ (⋃ k ∈ T, U k)) := measure_mono hCover
      _ ≤ μ (U i ∪ U j)+μ (⋃ k ∈ T, U k) := measure_union_le _ _
      _ ≤ _ := add_le_add_left (measure_biUnion_finset_le (μ := μ) T U) _
  have hCancel : μ (⋃ k,U k)+μ (U i∩U j) ≤ μ (⋃ k,U k)+0 := by
    rw [add_zero]
    calc
      _ ≤ (μ (U i ∪ U j)+(∑ k ∈ T, μ (U k)))+μ (U i∩U j) := add_le_add_right hSub _
      _ = (∑ k ∈ T, μ (U k))+(μ (U i ∪ U j)+μ (U i∩U j)) :=
        (add_assoc (μ (U i ∪ U j)) (∑ k ∈ T, μ (U k)) (μ (U i∩U j))).trans
          (add_left_comm (μ (U i ∪ U j)) (∑ k ∈ T, μ (U k)) (μ (U i∩U j)))
      _ = (∑ k ∈ T, μ (U k))+(μ (U i)+μ (U j)) := by
        rw [measure_union_add_inter _ (hm j)]
      _ = (∑ k ∈ T, μ (U k))+μ (U j)+μ (U i) :=
        (congrArg (fun z : ℝ≥0∞ => (∑ k ∈ T, μ (U k))+z)
           (add_comm (μ (U i)) (μ (U j)))).trans
          (add_assoc (∑ k ∈ T, μ (U k)) (μ (U j)) (μ (U i))).symm
      _ = _ := hs.trans hsat.symm
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin hCancel)

def literalCriticalMassOnParameterSet {Ω : Type*} {d N : ℕ}
    (x : Ω × ParameterEuclidean N → CriticalSpatial d)
    (J : Set (ParameterEuclidean N)) (ω : Ω) : ℝ≥0∞ :=
  criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)

/-- The affine parameter cells are exact images of the original compact
set; this definition does not impose disjointness of their spatial images. -/
def literalAffineParameterCell {N : ℕ} (a : ℝ) (b : ParameterEuclidean N)
    (J : Set (ParameterEuclidean N)) : Set (ParameterEuclidean N) :=
  (fun t => b+a • t) '' J

/-- Actual expectation scaling (including the ENNReal integration) of
the literal diameter-gauge box mass under every positive affine scaling. -/
theorem literal_critical_affine_cell_expected_mass
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H a : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (ha : 0<a) (hcrit : H*(d:ℝ)=(N:ℝ))
    (b : ParameterEuclidean N) (J : Set (ParameterEuclidean N)) (hJ : IsCompact J) :
    (∫⁻ ω, literalCriticalMassOnParameterSet x (literalAffineParameterCell a b J) ω ∂P) =
      ENNReal.ofReal (a^N)*(∫⁻ ω, literalCriticalMassOnParameterSet x J ω ∂P) := by
  let Jc := literalAffineParameterCell a b J
  let M := literalCriticalMassOnParameterSet x J
  let Mc := literalCriticalMassOnParameterSet x Jc
  let c := ENNReal.ofReal (a^N)
  have ht : Continuous (fun t : ParameterEuclidean N => b+a • t) :=
    continuous_const.add (continuous_id.const_smul a)
  have hJc : IsCompact Jc := hJ.image ht
  have hM : AEMeasurable M P := aemeasurable_literal_compact_range_mass hd P x hx J hJ hcx
  have hMc : AEMeasurable Mc P := aemeasurable_literal_compact_range_mass hd P x hx Jc hJc hcx
  have hCM : AEMeasurable (fun ω => c*M ω) P := aemeasurable_const.mul hM
  have hLaw : P.map Mc = P.map (fun ω => c*M ω) :=
    literal_critical_affine_box_mass_law hd P x hx hcx H a law hH ha hcrit b J hJ
  change (∫⁻ ω, Mc ω ∂P) = c*(∫⁻ ω, M ω ∂P)
  calc
    _ = ∫⁻ r : ℝ≥0∞, r ∂P.map Mc :=
      (lintegral_map' measurable_id.aemeasurable hMc).symm
    _ = ∫⁻ r : ℝ≥0∞, r ∂P.map (fun ω => c*M ω) := by rw [hLaw]
    _ = ∫⁻ ω, c*M ω ∂P := lintegral_map' measurable_id.aemeasurable hCM
    _ = _ := lintegral_const_mul'' c hM

/-- Actual finite tiling equality and pairwise spatial image null
intersections. The HLY budget is explicit (and only used for
integrability). The only tiling premises are the parameter cover
and the exact sum of its affine volume multipliers. -/
theorem literal_critical_affine_tiling_eq_and_null_overlap
    {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (a : I → ℝ) (b : I → ParameterEuclidean N) (ha : ∀ i, 0<a i)
    (cover : J = ⋃ i, literalAffineParameterCell (a i) (b i) J)
    (hvol : ∑ i, (a i)^N = 1)
    (hUpper : HLYGammaZeroExternalCoverBound P x J) :
    (∫⁻ ω, ∑ i, literalCriticalMassOnParameterSet x (literalAffineParameterCell (a i) (b i) J) ω ∂P) =
      (∫⁻ ω, literalCriticalMassOnParameterSet x J ω ∂P) ∧
    ∀ᵐ ω ∂P,
      literalCriticalMassOnParameterSet x J ω =
        ∑ i, literalCriticalMassOnParameterSet x (literalAffineParameterCell (a i) (b i) J) ω ∧
      ∀ i j, i≠j →
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' literalAffineParameterCell (a i) (b i) J) ∩
          ((fun t => x (ω,t)) '' literalAffineParameterCell (a j) (b j) J)) = 0 := by
  let Jc (i : I) := literalAffineParameterCell (a i) (b i) J
  let M := literalCriticalMassOnParameterSet x J
  let Mc (i : I) := literalCriticalMassOnParameterSet x (Jc i)
  let c (i : I) := ENNReal.ofReal ((a i)^N)
  let sumM (ω : Ω) := ∑ i, Mc i ω
  have hJc (i : I) : IsCompact (Jc i) := hJ.image (continuous_const.add (continuous_id.const_smul (a i)))
  have hMc (i : I) : AEMeasurable (Mc i) P :=
    aemeasurable_literal_compact_range_mass hd P x hx (Jc i) (hJc i) hcx
  have hsumMeas : AEMeasurable sumM P := by
    have hPointwise : sumM = (∑ i, Mc i) := by
      funext ω
      simp only [sumM,Finset.sum_apply]
    rw [hPointwise]
    exact Finset.aemeasurable_sum (Finset.univ : Finset I) (fun i _ => hMc i)
  have hC : (∑ i, c i)=1 := by
    calc
      _ = ENNReal.ofReal (∑ i, (a i)^N) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => pow_nonneg (ha i).le N).symm
      _ = _ := by rw [hvol,ENNReal.ofReal_one]
  have hEach (i : I) : (∫⁻ ω, Mc i ω ∂P) = c i*(∫⁻ ω, M ω ∂P) :=
    literal_critical_affine_cell_expected_mass hd P x hx hcx H (a i) law hH (ha i) hcrit (b i) J hJ
  have hExpect : (∫⁻ ω, sumM ω ∂P) = ∫⁻ ω, M ω ∂P := by
    change (∫⁻ ω, ∑ i, Mc i ω ∂P) = _
    rw [lintegral_finset_sum' _ (fun i _ => hMc i)]
    simp only [hEach]
    rw [← Finset.sum_mul,hC,one_mul]
  have hImage (ω : Ω) :
      (fun t => x (ω,t)) '' J = ⋃ i, ((fun t => x (ω,t)) '' Jc i) :=
    (congrArg (fun s => (fun t => x (ω,t)) '' s) cover).trans image_iUnion
  have hSub (ω : Ω) : M ω ≤ sumM ω := by
    change criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) ≤
      ∑ i, criticalDiameterMeasure d ((fun t => x (ω,t)) '' Jc i)
    rw [hImage]
    exact measure_iUnion_fintype_le _ _
  obtain ⟨B,hB,hU⟩ := hUpper
  have hBound : ∀ᵐ ω ∂P, M ω ≤ B :=
    hU.mono fun _ hω => literal_diameter_measure_le_hly_closed_ball_cover_budget hd _ B hω
  have hFiniteExpected : (∫⁻ ω, M ω ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top hB
    calc
      _ ≤ ∫⁻ _ : Ω, B ∂P := lintegral_mono_ae hBound
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hEq : M =ᵐ[P] sumM :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hSub) hFiniteExpected hsumMeas hExpect.le
  refine ⟨hExpect,?_⟩
  filter_upwards [hcx,hEq,hBound] with ω hω hEqω hBoundω
  refine ⟨hEqω,?_⟩
  let U (i : I) := ((fun t => x (ω,t)) '' Jc i)
  let μ : Measure (CriticalSpatial d) := criticalDiameterMeasure d
  have hmU (i : I) : MeasurableSet (U i) := ((hJc i).image hω).isClosed.measurableSet
  have hImageω : (fun t => x (ω,t)) '' J = ⋃ i, U i := hImage ω
  have hmfin : μ (⋃ i, U i) ≠ ∞ := by
    rw [← hImageω]
    exact ne_top_of_le_ne_top hB hBoundω
  have hmEq : μ (⋃ i, U i) = ∑ i, μ (U i) := by
    rw [← hImageω]
    exact hEqω
  exact actual_measure_inter_eq_zero_of_finite_union_saturation μ U hmU hmfin hmEq

end
end CriticalRange
