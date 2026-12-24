import CriticalRange.LiteralCriticalOccupationCollision

/-! The deterministic occupation multiplier is determined by (N,d,H):
any two represented original laws on possibly different probability spaces
give the same Hausdorff unit-cube mass law. No choice of a particular
sample version can change the constant. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace CriticalRange
noncomputable section

theorem literal_fbm_two_models_finite_spatial_law
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d N : ℕ} {I : Type} [Fintype I] (P : Measure Ω) (Q : Measure Ω')
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (y : Ω' × ParameterEuclidean N → CriticalSpatial d) (hy : Measurable y)
    (H : ℝ) (lawX : IsLiteralIsotropicFBMFiniteLaw P x H)
    (lawY : IsLiteralIsotropicFBMFiniteLaw Q y H) (t : I → ParameterEuclidean N) :
    P.map (fun (ω : Ω) (j : I) => x (ω,t j)) =
      Q.map (fun (ω : Ω') (j : I) => y (ω,t j)) := by
  have hEach (i : Fin d) :
      literalFBMScalarFiniteLaw P x t i = literalFBMScalarFiniteLaw Q y t i := by
    letI : IsGaussian (literalFBMScalarFiniteLaw P x t i) := lawX.gaussian t i
    letI : IsGaussian (literalFBMScalarFiniteLaw Q y t i) := lawY.gaussian t i
    apply finite_centered_gaussian_eq_of_coordinate_covariance
      _ _ (lawX.centered t i) (lawY.centered t i)
    intro j k
    rw [lawX.covariance t i, lawY.covariance t i]
  have heq : P.map (literalFBMFiniteEval x t) = Q.map (literalFBMFiniteEval y t) := by
    rw [lawX.coordinateProduct t, lawY.coordinateProduct t]
    exact congrArg (fun μ : Fin d → Measure (I → ℝ) => Measure.pi μ) (funext hEach)
  let pack : (Fin d → I → ℝ) → I → CriticalSpatial d :=
    fun z j => WithLp.toLp (2:ℝ≥0∞) (fun i => z i j)
  have hp : Measurable pack := by
    apply measurable_pi_lambda
    intro j
    exact (PiLp.continuous_toLp (2:ℝ≥0∞) (fun _ : Fin d => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hxEval : Measurable (literalFBMFiniteEval x t) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      (PiLp.continuous_apply (2:ℝ≥0∞) (fun _ : Fin d => ℝ) i).measurable.comp
        (hx.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => t j))))))
  have hyEval : Measurable (literalFBMFiniteEval y t) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      (PiLp.continuous_apply (2:ℝ≥0∞) (fun _ : Fin d => ℝ) i).measurable.comp
        (hy.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω' => t j))))))
  have hpx : pack ∘ literalFBMFiniteEval x t = (fun (ω : Ω) (j : I) => x (ω,t j)) := by
    funext ω j
    ext i
    rfl
  have hpy : pack ∘ literalFBMFiniteEval y t = (fun (ω : Ω') (j : I) => y (ω,t j)) := by
    funext ω j
    ext i
    rfl
  rw [← hpx,← hpy,← Measure.map_map hp hxEval,← Measure.map_map hp hyEval,heq]

theorem literal_fbm_two_models_compact_mass_law
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d N : ℕ} (hd : 0<d) (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (y : Ω' × ParameterEuclidean N → CriticalSpatial d) (hy : Measurable y)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun t => y (ω,t)))
    (H : ℝ) (lawX : IsLiteralIsotropicFBMFiniteLaw P x H)
    (lawY : IsLiteralIsotropicFBMFiniteLaw Q y H)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J) :
    P.map (fun ω => criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)) =
      Q.map (fun ω => criticalDiameterMeasure d ((fun t => y (ω,t)) '' J)) := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  letI : MeasurableSpace C(J,CriticalSpatial d) := borel _
  letI : BorelSpace C(J,CriticalSpatial d) := ⟨rfl⟩
  let t : J → ParameterEuclidean N := Subtype.val
  let F := literalFBMCompactPath x t
  let G := literalFBMCompactPath y t
  have ht : Continuous t := continuous_subtype_val
  have hF : AEMeasurable F P := literal_fbm_compact_path_aemeasurable P x hx hcx t ht
  have hG : AEMeasurable G Q := literal_fbm_compact_path_aemeasurable Q y hy hcy t ht
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense J
  have hLaws : P.map F = Q.map G := by
    apply actual_continuous_path_law_eq_of_finite_dense_restrictions D hDc hDd P Q F G hF hG
    intro I
    let r : I → ParameterEuclidean N := fun i => t ((i:D):J)
    calc
      _ = P.map (fun (ω : Ω) (i : I) => x (ω,r i)) := by
        apply Measure.map_congr
        filter_upwards [literal_fbm_compact_path_ae_eval P x hcx t ht] with ω hh
        funext i
        exact hh ((i:D):J)
      _ = Q.map (fun (ω : Ω') (i : I) => y (ω,r i)) :=
        literal_fbm_two_models_finite_spatial_law P Q x hx y hy H lawX lawY r
      _ = _ := by
        symm
        apply Measure.map_congr
        filter_upwards [literal_fbm_compact_path_ae_eval Q y hcy t ht] with ω hh
        funext i
        exact hh ((i:D):J)
  let mass : C(J,CriticalSpatial d) → ℝ≥0∞ := fun f => criticalDiameterMeasure d (range f)
  have hm : Measurable mass := measurable_literal_critical_range_mass_on_paths d hd
  have hMX : (P.map F).map mass =
      P.map (fun ω => criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF]
    apply Measure.map_congr
    filter_upwards [literal_fbm_compact_path_ae_eval P x hcx t ht] with ω hh
    change criticalDiameterMeasure d (range (F ω : J → CriticalSpatial d)) =
      criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)
    congr 1
    ext z
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u.val,u.property,(hh u).symm.trans hu⟩
    · rintro ⟨u,hu,hz⟩
      exact ⟨⟨u,hu⟩,(hh ⟨u,hu⟩).trans hz⟩
  have hMY : (Q.map G).map mass =
      Q.map (fun ω => criticalDiameterMeasure d ((fun t => y (ω,t)) '' J)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG]
    apply Measure.map_congr
    filter_upwards [literal_fbm_compact_path_ae_eval Q y hcy t ht] with ω hh
    change criticalDiameterMeasure d (range (G ω : J → CriticalSpatial d)) =
      criticalDiameterMeasure d ((fun t => y (ω,t)) '' J)
    congr 1
    ext z
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u.val,u.property,(hh u).symm.trans hu⟩
    · rintro ⟨u,hu,hz⟩
      exact ⟨⟨u,hu⟩,(hh ⟨u,hu⟩).trans hz⟩
  rw [← hMX,← hMY,hLaws]

/-- Any two a.s. deterministic unit-cube masses for the original law with
the same (N,d,H) are equal, even when the probability spaces differ. -/
theorem literal_fbm_occupation_multiplier_unique_across_models
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d N : ℕ} (hd : 0<d) (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (y : Ω' × ParameterEuclidean N → CriticalSpatial d) (hy : Measurable y)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun t => y (ω,t)))
    (H : ℝ) (lawX : IsLiteralIsotropicFBMFiniteLaw P x H)
    (lawY : IsLiteralIsotropicFBMFiniteLaw Q y H) (c c' : ℝ≥0∞)
    (hX : ∀ᵐ ω ∂P, criticalDiameterMeasure d ((fun t => x (ω,t)) '' literalCriticalUnitCube N) = c)
    (hY : ∀ᵐ ω ∂Q, criticalDiameterMeasure d ((fun t => y (ω,t)) '' literalCriticalUnitCube N) = c') :
    c = c' := by
  have hLaw := literal_fbm_two_models_compact_mass_law hd P Q x hx y hy hcx hcy H lawX lawY
    _ (isCompact_literalCriticalUnitCube N)
  have h1 : P.map (fun ω => criticalDiameterMeasure d ((fun t => x (ω,t)) '' literalCriticalUnitCube N)) =
      P.map (fun _ => c) := Measure.map_congr hX
  have h2 : Q.map (fun ω => criticalDiameterMeasure d ((fun t => y (ω,t)) '' literalCriticalUnitCube N)) =
      Q.map (fun _ => c') := Measure.map_congr hY
  rw [h1,h2] at hLaw
  have hdirac : Measure.dirac c = Measure.dirac c' := by
    simpa only [Measure.map_const, measure_univ, one_smul] using hLaw
  by_contra hne
  have hh := congrArg (fun m : Measure ℝ≥0∞ => m ({c} : Set ℝ≥0∞)) hdirac
  have hne' : c' ≠ c := fun h => hne h.symm
  simpa [Measure.dirac_apply', MeasurableSet.singleton c, Set.indicator, hne'] using hh

/-- A multiplier supplied by the all-Borel occupation identity has a unique
value independent of the represented original law. -/
theorem literal_fbm_identity_multipliers_unique_across_models
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d N : ℕ} (hd : 0<d) (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (y : Ω' × ParameterEuclidean N → CriticalSpatial d) (hy : Measurable y)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun t => y (ω,t)))
    (H : ℝ) (lawX : IsLiteralIsotropicFBMFiniteLaw P x H)
    (lawY : IsLiteralIsotropicFBMFiniteLaw Q y H) (c c' : ℝ≥0∞)
    (hX : ∀ᵐ ω ∂P, ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
      MeasurableSet A → MeasurableSet E →
      criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
        c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E))
    (hY : ∀ᵐ ω ∂Q, ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
      MeasurableSet A → MeasurableSet E →
      criticalDiameterMeasure d (((fun t => y (ω,t)) '' A) ∩ E) =
        c' * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => y (ω,t)) ⁻¹' E)) :
    c = c' := by
  have hJ := (isCompact_literalCriticalUnitCube N).isClosed.measurableSet
  apply literal_fbm_occupation_multiplier_unique_across_models hd P Q x hx y hy hcx hcy H lawX lawY c c'
  · filter_upwards [hX] with ω hh
    simpa only [inter_univ,preimage_univ,volume_literal_critical_unit_cube,mul_one] using
      hh (literalCriticalUnitCube N) univ hJ MeasurableSet.univ
  · filter_upwards [hY] with ω hh
    simpa only [inter_univ,preimage_univ,volume_literal_critical_unit_cube,mul_one] using
      hh (literalCriticalUnitCube N) univ hJ MeasurableSet.univ

/-- Once the original critical law has a representation, a single positive
finite multiplier works for every representation with the same dimensions
and Hurst parameter. The all-Borel formula and Borel collision-null witness
hold together on a probability-one event in each representation. -/
theorem literal_critical_fbm_universal_occupation_identity
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (lawX : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (y : Ω' × ParameterEuclidean N → CriticalSpatial d), Measurable y →
      (∀ᵐ ω ∂Q, Continuous (fun t => y (ω,t))) →
      IsLiteralIsotropicFBMFiniteLaw Q y H →
      ∀ᵐ ω ∂Q,
        (∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
          MeasurableSet A → MeasurableSet E →
          NullMeasurableSet (((fun t => y (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
          criticalDiameterMeasure d (((fun t => y (ω,t)) '' A) ∩ E) =
            c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => y (ω,t)) ⁻¹' E)) ∧
        ∃ D : Set (CriticalSpatial d), MeasurableSet D ∧ criticalDiameterMeasure d D = 0 ∧
          {z | ∃ u v : ParameterEuclidean N, u ≠ v ∧ y (ω,u) = z ∧ y (ω,v) = z} ⊆ D := by
  obtain ⟨c,hc,hcTop,hX⟩ :=
    literal_isotropic_critical_fbm_complete_occupation_identity hd P x hx hcx H hH0 hH1 hcrit lawX
  refine ⟨c,hc,hcTop,?_⟩
  intro Ω' _ Q _ y hy hcy lawY
  obtain ⟨c',hc',hc'Top,hY⟩ :=
    literal_isotropic_critical_fbm_complete_occupation_identity hd Q y hy hcy H hH0 hH1 hcrit lawY
  have he := literal_fbm_identity_multipliers_unique_across_models hd P Q x hx y hy hcx hcy H
    lawX lawY c c'
    (hX.mono (fun ω h A E hA hE => (h.1 A E hA hE).2))
    (hY.mono (fun ω h A E hA hE => (h.1 A E hA hE).2))
  rw [he]
  exact hY

end

#print axioms literal_fbm_two_models_finite_spatial_law
#print axioms literal_fbm_two_models_compact_mass_law
#print axioms literal_fbm_identity_multipliers_unique_across_models
#print axioms literal_critical_fbm_universal_occupation_identity

end CriticalRange
