import CriticalRange.ActualAffineFBMFiniteLaw
import CriticalRange.ActualPathLawOfDenseFiniteGrid
import CriticalRange.LiteralCriticalBoxMassMeasurable
import CriticalRange.LiteralCriticalDiameterAffineScaling
import Mathlib.Tactic.Abel

/-! ## Exact scaling in law of the actual literal box mass
The normalized affine fBM finite distributions, dense path-law
identification, Borel mass functional and deterministic dilation are
joined on the actual original sample space. This source-only draft is
not a proof of mixing, equality in a single realization, or occupation
proportionality. -/

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

/-- Actual compact range masses have the same law if a.s. continuous
original paths have the same finite distribution on every finite tuple
of parameter points. No path-space law or mass law is assumed. -/
theorem literal_compact_range_mass_laws_eq_of_actual_finite_evals
    {T X Ω : Type} [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    (d : ℕ) (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : X)
    (x y : Ω → T → X)
    (hx : ∀ t, AEMeasurable (fun ω => x ω t) P)
    (hy : ∀ t, AEMeasurable (fun ω => y ω t) P)
    (hcx : ∀ᵐ ω ∂P, Continuous (x ω))
    (hcy : ∀ᵐ ω ∂P, Continuous (y ω))
    (hfin : ∀ {I : Type} [Fintype I] (t : I → T),
      P.map (fun (ω : Ω) (i : I) => x ω (t i)) =
        P.map (fun (ω : Ω) (i : I) => y ω (t i))) :
    P.map (fun ω => criticalDiameterMeasure d (range (x ω))) =
      P.map (fun ω => criticalDiameterMeasure d (range (y ω))) := by
  letI : MeasurableSpace C(T,X) := borel _
  letI : BorelSpace C(T,X) := ⟨rfl⟩
  let fall : C(T,X) := ContinuousMap.const T x₀
  let F : Ω → C(T,X) := fun ω => ContinuousMap.mkD (x ω) fall
  let G : Ω → C(T,X) := fun ω => ContinuousMap.mkD (y ω) fall
  have hF : AEMeasurable F P := aemeasurable_actual_continuous_path P x fall hx hcx
  have hG : AEMeasurable G P := aemeasurable_actual_continuous_path P y fall hy hcy
  have hFx : ∀ᵐ ω ∂P, (F ω : T → X) = x ω := hcx.mono fun ω h => by
    funext t
    exact ContinuousMap.mkD_apply_of_continuous (g := fall) h
  have hGy : ∀ᵐ ω ∂P, (G ω : T → X) = y ω := hcy.mono fun ω h => by
    funext t
    exact ContinuousMap.mkD_apply_of_continuous (g := fall) h
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  have hgrid (I : Finset D) :
      P.map (fun ω => finiteDensePathEval D I (F ω)) =
        P.map (fun ω => finiteDensePathEval D I (G ω)) := by
    let t : I → T := fun i => ((i:D):T)
    calc
      _ = P.map (fun (ω : Ω) (i : I) => x ω (t i)) := by
        apply Measure.map_congr
        filter_upwards [hFx] with ω hh
        funext i
        exact congrFun hh (t i)
      _ = P.map (fun (ω : Ω) (i : I) => y ω (t i)) := hfin t
      _ = _ := by
        symm
        apply Measure.map_congr
        filter_upwards [hGy] with ω hh
        funext i
        exact congrFun hh (t i)
  have hLaws : P.map F = P.map G :=
    actual_continuous_path_law_eq_of_finite_dense_restrictions D hDc hDd P P F G hF hG hgrid
  let mass : C(T,X) → ℝ≥0∞ := fun f => criticalDiameterMeasure d (range f)
  have hMass : Measurable mass := measurable_literal_critical_range_mass_on_paths d hd
  have hXF : (P.map F).map mass = P.map (fun ω => criticalDiameterMeasure d (range (x ω))) := by
    rw [AEMeasurable.map_map_of_aemeasurable hMass.aemeasurable hF]
    apply Measure.map_congr
    filter_upwards [hFx] with ω hω
    change criticalDiameterMeasure d (range (F ω : T → X)) =
      criticalDiameterMeasure d (range (x ω))
    rw [hω]
  have hYG : (P.map G).map mass = P.map (fun ω => criticalDiameterMeasure d (range (y ω))) := by
    rw [AEMeasurable.map_map_of_aemeasurable hMass.aemeasurable hG]
    apply Measure.map_congr
    filter_upwards [hGy] with ω hω
    change criticalDiameterMeasure d (range (G ω : T → X)) =
      criticalDiameterMeasure d (range (y ω))
    rw [hω]
  rw [← hXF,← hYG,hLaws]

/-- Pathwise geometric identity between the same physical range and its
actual recentered/normalized parametrization. The critical relation
converts the degree-d spatial factor to the parameter factor a^N. -/
theorem literal_critical_affine_mass_pathwise {d N : ℕ}
    (f : ParameterEuclidean N → CriticalSpatial d)
    (H a : ℝ) (ha : 0<a) (hcrit : H*(d:ℝ)=(N:ℝ)) (b : ParameterEuclidean N)
    (J : Set (ParameterEuclidean N)) :
    criticalDiameterMeasure d (f '' ((fun t => b+a • t) '' J)) =
      ENNReal.ofReal (a^N) * criticalDiameterMeasure d
        ((fun t => ((a^H)⁻¹ : ℝ) • (f (b+a • t)-f b)) '' J) := by
  let c : ℝ := a^H
  let y : ParameterEuclidean N → CriticalSpatial d :=
    fun t => c⁻¹ • (f (b+a • t)-f b)
  have hc : 0<c := Real.rpow_pos_of_pos ha H
  have hPoint (t : ParameterEuclidean N) : f (b+a • t) = f b+c • y t := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
    abel
  have hI : f '' ((fun t => b+a • t) '' J) =
      ((fun z : CriticalSpatial d => f b+c • z) '' (y '' J)) := by
    simp only [image_image]
    exact congrArg (fun g : ParameterEuclidean N → CriticalSpatial d => g '' J) (funext hPoint)
  have hCoeff : c^d = a^N := by
    change (a^H)^d = a^N
    rw [← Real.rpow_mul_natCast ha.le,hcrit,Real.rpow_natCast]
  change _ = ENNReal.ofReal (a^N)*criticalDiameterMeasure d (y '' J)
  rw [hI,literal_critical_diameter_measure_affine d (y '' J) hc (f b),hCoeff]

/-- Exact compact parameter-box mass law under recentered affine fBM
scaling, derived from the ordinary field assumptions and criticality.
This is equality of probability laws, not equality of sample masses. -/
theorem literal_critical_affine_box_mass_law {Ω : Type} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H a : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (ha : 0<a) (hcrit : H*(d:ℝ)=(N:ℝ))
    (b : ParameterEuclidean N) (J : Set (ParameterEuclidean N)) (hJ : IsCompact J) :
    P.map (fun ω => criticalDiameterMeasure d
      ((fun t => x (ω,t)) '' ((fun t => b+a • t) '' J))) =
      P.map (fun ω => ENNReal.ofReal (a^N) * criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)) := by
  let y := literalAffineRecenteredFBM x H a b
  have hy : Measurable y := literal_affine_recentered_fbm_measurable x hx H a b
  have htime : Continuous (fun t : ParameterEuclidean N => b+a • t) :=
    continuous_const.add (continuous_id.const_smul a)
  have hcy : ∀ᵐ ω ∂P, Continuous (fun t => y (ω,t)) := hcx.mono fun ω hω => by
    change Continuous (fun t : ParameterEuclidean N =>
      ((a^H)⁻¹ : ℝ) • (x (ω,b+a • t)-x (ω,b)))
    have hShift : Continuous (fun t : ParameterEuclidean N => x (ω,b+a • t)) :=
      hω.comp htime
    have hAnchor : Continuous (fun _ : ParameterEuclidean N => x (ω,b)) :=
      continuous_const
    exact (hShift.sub hAnchor).const_smul ((a^H)⁻¹ : ℝ)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let xs : Ω → J → CriticalSpatial d := fun ω t => x (ω,(t:ParameterEuclidean N))
  let ys : Ω → J → CriticalSpatial d := fun ω t => y (ω,(t:ParameterEuclidean N))
  have hxAE (t : J) : AEMeasurable (fun ω => xs ω t) P :=
    (hx.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hyAE (t : J) : AEMeasurable (fun ω => ys ω t) P :=
    (hy.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hcxS : ∀ᵐ ω ∂P, Continuous (xs ω) :=
    hcx.mono fun ω hω => hω.comp continuous_subtype_val
  have hcyS : ∀ᵐ ω ∂P, Continuous (ys ω) :=
    hcy.mono fun ω hω => hω.comp continuous_subtype_val
  have hfin {I : Type} [Fintype I] (t : I → J) :
      P.map (fun (ω : Ω) (i : I) => xs ω (t i)) =
        P.map (fun (ω : Ω) (i : I) => ys ω (t i)) :=
    (literal_affine_fbm_finite_spatial_grid_law P x hx H a law hH ha b
      (fun i => (t i : ParameterEuclidean N))).symm
  have hMassS := literal_compact_range_mass_laws_eq_of_actual_finite_evals
    d hd P (0 : CriticalSpatial d) xs ys hxAE hyAE hcxS hcyS (fun t => hfin t)
  let Mx (ω : Ω) := criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)
  let My (ω : Ω) := criticalDiameterMeasure d ((fun t => y (ω,t)) '' J)
  have xRange (ω : Ω) : range (xs ω) = (fun t => x (ω,t)) '' J := by
    ext z
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,t.property,ht⟩
    · rintro ⟨t,ht,hz⟩
      exact ⟨⟨t,ht⟩,hz⟩
  have yRange (ω : Ω) : range (ys ω) = (fun t => y (ω,t)) '' J := by
    ext z
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,t.property,ht⟩
    · rintro ⟨t,ht,hz⟩
      exact ⟨⟨t,ht⟩,hz⟩
  have hlaw : P.map Mx = P.map My := by simpa only [xRange,yRange] using hMassS
  have hmx : AEMeasurable Mx P := aemeasurable_literal_compact_range_mass hd P x hx J hJ hcx
  have hmy : AEMeasurable My P := aemeasurable_literal_compact_range_mass hd P y hy J hJ hcy
  let mulN : ℝ≥0∞ → ℝ≥0∞ := fun u => ENNReal.ofReal (a^N)*u
  have hm : Measurable mulN := measurable_const.mul measurable_id
  calc
    _ = P.map (mulN ∘ My) := by
      apply Measure.map_congr
      exact Filter.Eventually.of_forall fun ω =>
        literal_critical_affine_mass_pathwise (fun t => x (ω,t)) H a ha hcrit b J
    _ = (P.map My).map mulN := (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hmy).symm
    _ = (P.map Mx).map mulN := congrArg (fun q : Measure ℝ≥0∞ => q.map mulN) hlaw.symm
    _ = _ := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hmx

end
end CriticalRange
