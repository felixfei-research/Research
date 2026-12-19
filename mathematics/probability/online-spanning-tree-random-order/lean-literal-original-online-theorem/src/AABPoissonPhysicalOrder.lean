import AABPoissonScoreVarianceBound
import AABActualShadowExpectation
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def clockFirstEquiv (n : ℕ) : PoissonMarkedOffer n ≃ᵐ ℝ × (CompleteEdge n × ℝ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)

def poissonRawTime (h : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 h)

def poissonRawLabelPrice (n : ℕ) (M : ℝ) : Measure (CompleteEdge n × ℝ) :=
  Measure.count.prod ((volume : Measure ℝ).restrict (Ioc 0 (M/n)))

theorem cheapPoisson_clock_first (n : ℕ) (h M : ℝ) :
    MeasurePreserving (clockFirstEquiv n) (cheapPoissonIntensity n h M)
      ((poissonRawTime h).prod (poissonRawLabelPrice n M)) := by
  let a : Measure (CompleteEdge n) := Measure.count
  let b : Measure ℝ := poissonRawTime h
  let c : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 (M/n))
  change MeasurePreserving (clockFirstEquiv n) (a.prod (b.prod c)) (b.prod (a.prod c))
  haveI : IsFiniteMeasure a := by infer_instance
  haveI : IsFiniteMeasure b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : IsFiniteMeasure c := by dsimp [c]; infer_instance
  have h1 := (measurePreserving_prodAssoc a b c).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap (id : ℝ→ℝ)) ((a.prod b).prod c) ((b.prod a).prod c) := by
    refine ⟨measurable_swap.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
  have h3 := measurePreserving_prodAssoc b a c
  exact h3.comp (h2.comp h1)

def normPoissonMeasure {X : Type*} [MeasurableSpace X] (m : Measure X) : Measure X :=
  (m Set.univ)⁻¹ • m

theorem normPoissonMeasure_probability {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (hm : m Set.univ ≠ 0) : IsProbabilityMeasure (normPoissonMeasure m) := by
  constructor
  rw [normPoissonMeasure,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]

theorem cheapPoisson_clock_first_probability (n : ℕ) {h M : ℝ} (hh : 0≤h) (hM : 0≤M) :
    MeasurePreserving (clockFirstEquiv n) (cheapPoissonPointLaw n h M)
      ((normPoissonMeasure (poissonRawTime h)).prod (normPoissonMeasure (poissonRawLabelPrice n M))) := by
  have H := cheapPoisson_clock_first n h M
  refine ⟨H.measurable,?_⟩
  let b := poissonRawTime h
  let c := poissonRawLabelPrice n M
  haveI : IsFiniteMeasure b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : IsFiniteMeasure c := by dsimp [c,poissonRawLabelPrice]; infer_instance
  have he : ((cheapPoissonRate n h M : ℝ≥0) : ℝ≥0∞) = b Set.univ * c Set.univ := by
    rw [← cheapPoissonIntensity_mass n hh hM,← Measure.prod_prod,Set.univ_prod_univ,
      ← H.map_eq,Measure.map_apply H.measurable MeasurableSet.univ,Set.preimage_univ]
  change Measure.map (clockFirstEquiv n) (cheapPoissonPointLaw n h M) =
    (normPoissonMeasure b).prod (normPoissonMeasure c)
  rw [cheapPoissonPointLaw,Measure.map_smul,H.map_eq,he,normPoissonMeasure,normPoissonMeasure,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,ENNReal.mul_inv (Or.inr (measure_ne_top c _)) (Or.inl (measure_ne_top b _))]

theorem cheapPoissonRate_variance_scale {n : ℕ} (hn : 2≤n) {h M B : ℝ}
    (hh : 0≤h) (hM : 0≤M) :
    (cheapPoissonRate n h M : ℝ)*(B/n)^2 ≤ h*M*B^2/(2*n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc0 : (0:ℝ)≤Fintype.card (CompleteEdge n) := by positivity
  have hc : 2*(Fintype.card (CompleteEdge n):ℝ)≤(n:ℝ)^2 := by
    exact_mod_cast (show 2*Fintype.card (CompleteEdge n)≤n^2 by
      rw [completeEdge_card_double,pow_two]; exact Nat.sub_le _ _)
  rw [cheapPoissonRate,Real.coe_toNNReal _ (by positivity)]
  have hk : 0≤h*M*B^2 := by positivity
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*n)).mpr
  have hb := mul_le_mul_of_nonneg_right hc hk
  apply (le_of_mul_le_mul_right _ (show 0<(n:ℝ)^2 by positivity))
  calc
    (Fintype.card (CompleteEdge n):ℝ)*h*(M/n)*(B/n)^2*(2*n)*(n:ℝ)^2 =
        2*(Fintype.card (CompleteEdge n):ℝ)*(h*M*B^2) := by field_simp
    _ ≤ (h*M*B^2)*(n:ℝ)^2 := by simpa only [mul_comm ((n:ℝ)^2)] using hb

#print axioms cheapPoisson_clock_first_probability
#print axioms cheapPoissonRate_variance_scale
end AABFluid
