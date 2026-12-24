import CriticalRange.ActualAnchoredPathL2Mixing
import CriticalRange.LiteralCriticalAffineBoxMassLaw
import CriticalRange.LiteralCriticalRangeUpperJoin

/-! Actual covariance decay of the literal Hausdorff box masses. The
observable is the original diameter-gauge mass of the physical image.
HLY (73) supplies the fixed box's L² bound only; the arbitrary-path
mixing, marginal stationarity and scaling are not assumed. -/

open Bornology Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace CriticalRange
noncomputable section

def literalCriticalTranslatedBoxMass {Ω : Type} {d N : ℕ}
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (J : Set (ParameterEuclidean N))
    (b : ParameterEuclidean N) (ω : Ω) : ℝ :=
  (criticalDiameterMeasure d ((fun t => x (ω,t)) '' ((fun t => b+t) '' J))).toReal

/-- The covariance of the actual real literal diameter mass of a
fixed compact box and its translate tends to zero at large separation.
The named HLY gamma-zero covering bound is used at the one canonical
box to establish L². No random-density or occupation identity. -/
theorem literal_critical_translated_box_mass_covariance_tendsto
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hHLY : HLYGammaZeroExternalCoverBound P x J) (b : ParameterEuclidean N) :
    Tendsto (fun k : ParameterEuclidean N => cov[literalCriticalTranslatedBoxMass x J b,
      literalCriticalTranslatedBoxMass x J (b+k);P]) (cobounded (ParameterEuclidean N)) (𝓝 0) := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let Y := C(J,CriticalSpatial d)
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let t : J → ParameterEuclidean N := Subtype.val
  have ht : Continuous t := continuous_subtype_val
  let F (c : ParameterEuclidean N) : Ω → Y := literalFBMAnchoredCompactPath x t c
  let m : Y → ℝ := fun f => (criticalDiameterMeasure d (range f)).toReal
  let M (c : ParameterEuclidean N) : Ω → ℝ := literalCriticalTranslatedBoxMass x J c
  have hm : Measurable m :=
    (measurable_literal_critical_range_mass_on_paths (T:=J) (X:=CriticalSpatial d) d hd).ennreal_toReal
  have hF (c : ParameterEuclidean N) : AEMeasurable (F c) P :=
    literal_fbm_anchored_compact_path_aemeasurable P x hx hcx t ht c
  have hLaw (c e : ParameterEuclidean N) : P.map (F c) = P.map (F e) :=
    literal_fbm_anchored_compact_path_law_stationary P x hx hcx H hH0 law t ht c e
  have hRep (c : ParameterEuclidean N) : (fun ω => m (F c ω)) =ᵐ[P] M c := by
    filter_upwards [literal_fbm_anchored_compact_path_ae_eval P x hcx t ht c] with ω hω
    let y : ParameterEuclidean N → CriticalSpatial d := fun u => x (ω,c+u)-x (ω,c)
    have hRange : range (F c ω : J → CriticalSpatial d) = y '' J := by
      ext z
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨(u:ParameterEuclidean N),u.2,(hω u).symm⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u,hu⟩,hω ⟨u,hu⟩⟩
    have hRaw : criticalDiameterMeasure d ((fun u => x (ω,u)) '' ((fun u => c+u) '' J)) =
        criticalDiameterMeasure d (y '' J) := by
      simpa only [one_smul,Real.one_rpow,inv_one,one_pow,ENNReal.ofReal_one,one_mul,y] using
        literal_critical_affine_mass_pathwise (fun u => x (ω,u)) H 1 zero_lt_one hcrit c J
    change (criticalDiameterMeasure d (range (F c ω : J → CriticalSpatial d))).toReal =
      (criticalDiameterMeasure d ((fun u => x (ω,u)) '' ((fun u => c+u) '' J))).toReal
    rw [hRange,hRaw]
  have h0 : MemLp (M 0) 2 P := by
    have hZero : (fun u : ParameterEuclidean N => (0 : ParameterEuclidean N)+u) '' J = J := by
      have he : (fun u : ParameterEuclidean N => (0 : ParameterEuclidean N)+u) = id :=
        funext (fun u => zero_add u)
      rw [he,Set.image_id]
    change MemLp (fun ω => (criticalDiameterMeasure d ((fun u => x (ω,u)) ''
      ((fun u : ParameterEuclidean N => (0 : ParameterEuclidean N)+u) '' J))).toReal) 2 P
    rw [hZero]
    exact critical_hly_cover_bound_box_mass_memLp_two hd P x hx hcx J J hJ Subset.rfl hHLY
  have hm0 : MemLp m 2 (P.map (F 0)) := by
    refine (memLp_map_measure_iff hm.aestronglyMeasurable (hF 0)).2 ?_
    exact (memLp_congr_ae (hRep 0).symm).1 h0
  have hMc (c : ParameterEuclidean N) : MemLp m 2 (P.map (F c)) := by rw [hLaw c 0]; exact hm0
  have hReal (c : ParameterEuclidean N) : MemLp (M c) 2 P :=
    (memLp_congr_ae (hRep c)).1 ((hMc c).comp_of_map (hF c))
  have hMean (c : ParameterEuclidean N) : (∫ ω, M c ω ∂P) = ∫ ω, M b ω ∂P := by
    calc
      _ = ∫ ω, m (F c ω) ∂P := integral_congr_ae (hRep c).symm
      _ = ∫ y, m y ∂(P.map (F c)) := (integral_map (hF c) hm.aestronglyMeasurable).symm
      _ = ∫ y, m y ∂(P.map (F b)) := by rw [hLaw c b]
      _ = ∫ ω, m (F b ω) ∂P := integral_map (hF b) hm.aestronglyMeasurable
      _ = _ := integral_congr_ae (hRep b)
  have hMix := literal_fbm_anchored_compact_path_l2_mixing P x hx hcx H hH0 hH1 law t ht b m m
      (hMc b) (hMc b)
  have hprod (k : ParameterEuclidean N) : (∫ ω, m (F b ω)*m (F (b+k) ω) ∂P) =
      ∫ ω, M b ω * M (b+k) ω ∂P :=
    integral_congr_ae ((hRep b).mul (hRep (b+k)))
  change Tendsto (fun k : ParameterEuclidean N => ∫ ω, m (F b ω)*m (F (b+k) ω) ∂P)
    (cobounded (ParameterEuclidean N))
    (𝓝 ((∫ ω, m (F b ω) ∂P)*(∫ ω, m (F b ω) ∂P))) at hMix
  simp_rw [hprod,integral_congr_ae (hRep b)] at hMix
  have hCov (k : ParameterEuclidean N) : cov[M b,M (b+k);P] =
      (∫ ω, M b ω*M (b+k) ω ∂P) -
        ((∫ ω, M b ω ∂P)*(∫ ω, M b ω ∂P)) := by
    rw [covariance_eq_sub (hReal b) (hReal (b+k))]
    change (∫ ω, M b ω*M (b+k) ω ∂P) -
      (∫ ω, M b ω ∂P)*(∫ ω, M (b+k) ω ∂P) = _
    rw [hMean (b+k)]
  change Tendsto (fun k : ParameterEuclidean N => cov[M b,M (b+k);P])
    (cobounded (ParameterEuclidean N)) (𝓝 0)
  simp_rw [hCov]
  have hlim := hMix.sub (tendsto_const_nhds
    (x:=((∫ ω, M b ω ∂P)*(∫ ω, M b ω ∂P))))
  simpa only [sub_self] using hlim

end
end CriticalRange
