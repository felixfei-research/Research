import FamilyBoxes

noncomputable section
namespace SylvesterFamily
open Set MeasureTheory
open scoped ENNReal

theorem push_single (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    (((ENNReal.ofReal (mass e))⁻¹ • planar.restrict (P e)).map (N e he he')) =
      planar.restrict (K e he he') := by
  have hK : IsCompact (K e he he') := (P_compact e).image (N e he he').continuous
  have X : N e he he' ⁻¹' K e he he' = P e := Set.preimage_image_eq _ (N e he he').injective
  rw [Measure.map_smul,← X,← Measure.restrict_map (N e he he').continuous.measurable hK.isClosed.measurableSet,
    map_N,Measure.restrict_smul,smul_smul]
  rw [ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (mass_pos e he he'))) ENNReal.ofReal_ne_top,one_smul]

theorem push_iid (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    MeasurePreserving (fun z : Sample => fun i => N e he he' (z i))
      (rawLaw e) (normalizedLaw e he he') := by
  have HM := (N e he he').continuous.measurable
  refine ⟨measurable_pi_lambda _ (fun i => HM.comp (measurable_pi_apply i)),?_⟩
  letI := rawMarginal_prob e he he'
  have hK : IsProbabilityMeasure (planar.restrict (K e he he')) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,K_unit]⟩
  have (i : Fin 3) : IsProbabilityMeasure (((ENNReal.ofReal (mass e))⁻¹ • planar.restrict (P e)).map (N e he he')) := by
    rw [push_single]
    exact hK
  rw [rawLaw,normalizedLaw,Measure.pi_map_pi (f:=fun (_ : Fin 3) => N e he he') (fun _ => HM.aemeasurable)]
  simp_rw [push_single]

theorem normalizedLaw_prob (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    IsProbabilityMeasure (normalizedLaw e he he') := by
  haveI : IsProbabilityMeasure (planar.restrict (K e he he')) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,K_unit]⟩
  unfold normalizedLaw
  infer_instance

theorem K_convex (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    Convex ℝ (K e he he') := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  have F := N_linear e he he'
  refine ⟨a • x + b • y,P_convex e hx hy ha hb hab,?_⟩
  rw [F.map_add,F.map_smul,F.map_smul]

/-- A uniform strengthened version of the quantitative Part II bound on the printed family.
This concerns the actual normalized iid hull-frontier probability, not its exact value. -/
theorem all_small_floor_pentagons (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    K e he he' = N e he he' '' convexHull ℝ (pentagonVertices e) ∧
    IsCompact (K e he he') ∧ Convex ℝ (K e he he') ∧ planar (K e he he') = 1 ∧
    (∀ z∈K e he he', 0≤z.2) ∧
    K e he he' ∩ {z : Pt | z.2=0} = Sylvester.floorSet ∧
    (normalizedLaw e he he') univ = 1 ∧ MeasurableSet {z | Sylvester.floorEvent z} ∧
    ENNReal.ofReal (1644157209101/7881787089701:ℝ) <
      (normalizedLaw e he he') {z | Sylvester.floorEvent z} := by
  have H : MeasurableSet {z | Sylvester.floorEvent z} := by
    have E : {z | Sylvester.floorEvent z} = Sylvester.fullEvent :=
      Set.ext fun z => (Sylvester.fullEvent_eq z).symm
    exact E ▸ Sylvester.fullEvent_measurable
  refine ⟨by rw [← pentagon_exact e he (by linarith)]; rfl,
    (P_compact e).image (N e he he').continuous,K_convex e he he',K_unit e he he',
    ?_,K_floor e he he',(normalizedLaw_prob e he he').measure_univ,H,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [N_apply]
    exact mul_nonneg (div_nonneg he.le (mass_pos e he he').le) hx.2.2.1
  · have E : rawEvent e = (fun z : Sample => fun i => N e he he' (z i)) ⁻¹' {z | Sylvester.floorEvent z} :=
      Set.ext (event_map_iff e he he')
    have P := push_iid e he he'
    rw [← P.map_eq,Measure.map_apply P.measurable H,← E]
    refine (lt_of_lt_of_le ?_ (uniform_raw_bound e he he'))
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    norm_num

#print axioms all_small_floor_pentagons
end SylvesterFamily
