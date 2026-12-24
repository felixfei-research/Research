import CriticalRange.ActualAffineCompactPathLaw
import CriticalRange.LiteralCriticalAffineBoxMassLaw
import Mathlib.Topology.ContinuousMap.Compact

/-! ## Joint affine law of the actual literal critical masses
A common continuous path over the finite union gives all compact
range masses simultaneously. Push forward its actual affine law;
equality of separate one-box marginals would not imply this result.
No tiling, moment, mixing, or deterministic mass premise is used. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {d N : ℕ}

/-- A vector of literal range masses for a family of compact sets. -/
def literalCriticalFamilyRangeMass
    (x : Ω × ParameterEuclidean N → CriticalSpatial d)
    (J : ι → Set (ParameterEuclidean N)) (ω : Ω) (i : ι) : ℝ≥0∞ :=
  criticalDiameterMeasure d ((fun t => x (ω,t)) '' J i)

private def criticalFamilyMassOnCompactPaths {K : Set (ParameterEuclidean N)}
    (J : ι → Set (ParameterEuclidean N)) (hJK : ∀ i, J i ⊆ K)
    (f : C(K,CriticalSpatial d)) (i : ι) : ℝ≥0∞ :=
  criticalDiameterMeasure d (range (f.comp
    (⟨Set.inclusion (hJK i),continuous_inclusion (hJK i)⟩ : C(J i,K))))

private theorem measurable_critical_range_mass_of_precomp
    {S T E : Type} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C(T,E)] [BorelSpace C(T,E)]
    [MeasurableSpace C(S,E)] [BorelSpace C(S,E)]
    (d : ℕ) (hd : 0<d) (inc : C(S,T)) :
    Measurable (fun f : C(T,E) => criticalDiameterMeasure d (range (f.comp inc))) := by
  let crop : C(C(T,E),C(S,E)) := ContinuousMap.compRightContinuousMap E inc
  let mass : C(S,E) → ℝ≥0∞ := fun g => criticalDiameterMeasure d (range g)
  have hCrop : Measurable (crop : C(T,E) → C(S,E)) := crop.continuous.measurable
  have hMass : Measurable mass :=
    measurable_literal_critical_range_mass_on_paths (T:=S) (X:=E) d hd
  change Measurable (mass ∘ (crop : C(T,E) → C(S,E)))
  exact Measurable.comp hMass hCrop

private theorem measurable_critical_family_mass_on_compact_paths
    {K : Set (ParameterEuclidean N)} [CompactSpace K]
    [MeasurableSpace C(K,CriticalSpatial d)] [BorelSpace C(K,CriticalSpatial d)]
    (hd : 0<d) (J : ι → Set (ParameterEuclidean N)) (hJ : ∀ i, IsCompact (J i))
    (hJK : ∀ i, J i ⊆ K) :
    Measurable (criticalFamilyMassOnCompactPaths (d:=d) J hJK) := by
  refine measurable_pi_lambda (criticalFamilyMassOnCompactPaths (d:=d) J hJK) ?_
  intro i
  letI : CompactSpace (J i) := isCompact_iff_compactSpace.mp (hJ i)
  letI : MeasurableSpace C(J i,CriticalSpatial d) := borel _
  letI : BorelSpace C(J i,CriticalSpatial d) := ⟨rfl⟩
  let inc : C(J i,K) := ⟨Set.inclusion (hJK i),continuous_inclusion (hJK i)⟩
  change Measurable (fun f : C(K,CriticalSpatial d) =>
    criticalDiameterMeasure d (range (f.comp inc)))
  exact measurable_critical_range_mass_of_precomp (S:=J i) (T:=K)
    (E:=CriticalSpatial d) d hd inc

private theorem critical_family_mass_on_compact_paths_ae_eq
    (P : Measure Ω) {K : Set (ParameterEuclidean N)}
    (J : ι → Set (ParameterEuclidean N)) (hJK : ∀ i, J i ⊆ K)
    (z : Ω × ParameterEuclidean N → CriticalSpatial d)
    (f : Ω → C(K,CriticalSpatial d))
    (hf : ∀ᵐ ω ∂P, ∀ u : K, f ω u = z (ω,(u:ParameterEuclidean N))) :
    (criticalFamilyMassOnCompactPaths J hJK ∘ f) =ᵐ[P] literalCriticalFamilyRangeMass z J := by
  filter_upwards [hf] with ω hω
  ext i
  change criticalDiameterMeasure d (range (fun u : J i => f ω (Set.inclusion (hJK i) u))) =
    criticalDiameterMeasure d ((fun t => z (ω,t)) '' J i)
  apply congrArg (fun U : Set (CriticalSpatial d) => criticalDiameterMeasure d U)
  ext v
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.property,(hω (Set.inclusion (hJK i) u)).symm.trans hu⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨⟨u,hu⟩,(hω (Set.inclusion (hJK i) ⟨u,hu⟩)).trans hv⟩

/-- For one common positive affine change of parameter, all compact
range masses have the exact joint degree-N scaling law. This is an
equality of laws, not a same-path equality or independence assertion. -/
theorem literal_critical_affine_family_mass_joint_law [Finite ι]
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H a : ℝ) (hH : 0<H) (ha : 0<a) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : ParameterEuclidean N) (J : ι → Set (ParameterEuclidean N)) (hJ : ∀ i, IsCompact (J i)) :
    P.map (literalCriticalFamilyRangeMass x (fun i => (fun t => b+a • t) '' J i)) =
      P.map (fun ω i => ENNReal.ofReal (a^N)*literalCriticalFamilyRangeMass x J ω i) := by
  let K : Set (ParameterEuclidean N) := ⋃ i, J i
  have hK : IsCompact K := isCompact_iUnion hJ
  have hJK (i : ι) : J i ⊆ K := subset_iUnion J i
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace C(K,CriticalSpatial d) := borel _
  letI : BorelSpace C(K,CriticalSpatial d) := ⟨rfl⟩
  let t : K → ParameterEuclidean N := Subtype.val
  have ht : Continuous t := continuous_subtype_val
  let y := literalAffineRecenteredFBM x H a b
  have hy : Measurable y := literal_affine_recentered_fbm_measurable x hx H a b
  have hcy : ∀ᵐ ω ∂P, Continuous (fun v => y (ω,v)) := by
    filter_upwards [hcx] with ω hω
    have hshift : Continuous (fun v : ParameterEuclidean N => b+a • v) :=
      continuous_const.add (continuous_id.const_smul a)
    have hdiff : Continuous (fun v : ParameterEuclidean N => x (ω,b+a • v)-x (ω,b)) :=
      (hω.comp hshift).sub continuous_const
    exact hdiff.const_smul ((a^H)⁻¹ : ℝ)
  let F := literalFBMCompactPath x t
  let G := literalFBMCompactPath y t
  have hF : AEMeasurable F P := literal_fbm_compact_path_aemeasurable P x hx hcx t ht
  have hG : AEMeasurable G P := literal_fbm_compact_path_aemeasurable P y hy hcy t ht
  have hPaths : P.map G = P.map F :=
    literal_fbm_actual_affine_compact_path_law P x hx hcx H a hH ha law b t ht
  let obs := criticalFamilyMassOnCompactPaths (d:=d) J hJK
  have hm : Measurable obs := measurable_critical_family_mass_on_compact_paths hd J hJ hJK
  have hRepX : obs ∘ F =ᵐ[P] literalCriticalFamilyRangeMass x J :=
    critical_family_mass_on_compact_paths_ae_eq P J hJK x F
      (literal_fbm_compact_path_ae_eval P x hcx t ht)
  have hRepY : obs ∘ G =ᵐ[P] literalCriticalFamilyRangeMass y J :=
    critical_family_mass_on_compact_paths_ae_eq P J hJK y G
      (literal_fbm_compact_path_ae_eval P y hcy t ht)
  have hLaws : P.map (literalCriticalFamilyRangeMass y J) =
      P.map (literalCriticalFamilyRangeMass x J) := by
    calc
      _ = P.map (obs ∘ G) := (Measure.map_congr hRepY).symm
      _ = (P.map G).map obs := (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG).symm
      _ = (P.map F).map obs := congrArg (fun μ : Measure C(K,CriticalSpatial d) => μ.map obs) hPaths
      _ = P.map (obs ∘ F) := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF
      _ = _ := Measure.map_congr hRepX
  let scale (v : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ := ENNReal.ofReal (a^N)*v i
  have hScale : Measurable scale :=
    measurable_pi_lambda scale (fun i => measurable_const.mul (measurable_pi_apply i))
  have hMassX : AEMeasurable (literalCriticalFamilyRangeMass x J) P :=
    (hm.comp_aemeasurable hF).congr hRepX
  have hMassY : AEMeasurable (literalCriticalFamilyRangeMass y J) P :=
    (hm.comp_aemeasurable hG).congr hRepY
  calc
    _ = P.map (scale ∘ literalCriticalFamilyRangeMass y J) := by
      apply Measure.map_congr
      exact Filter.Eventually.of_forall fun ω => funext fun i =>
        literal_critical_affine_mass_pathwise (fun u => x (ω,u)) H a ha hcrit b (J i)
    _ = (P.map (literalCriticalFamilyRangeMass y J)).map scale :=
      (AEMeasurable.map_map_of_aemeasurable hScale.aemeasurable hMassY).symm
    _ = (P.map (literalCriticalFamilyRangeMass x J)).map scale :=
      congrArg (fun μ : Measure (ι → ℝ≥0∞) => μ.map scale) hLaws
    _ = _ := AEMeasurable.map_map_of_aemeasurable hScale.aemeasurable hMassX

end
end CriticalRange
