import AABPoissonFiniteJanossyMatch
import AABPoissonCompletionIntensity
open MeasureTheory ProbabilityTheory Set Function Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem poisson_empty_window_probability {r T : ℝ} (hr : 0<r) (hT : 0≤T) :
    poissonPMF ((r*T).toNNReal) 0 = expMeasure r (Ioi T) := by
  rw [expMeasure_survival hr,if_pos hT]
  change ENNReal.ofReal (poissonPMFReal ((r*T).toNNReal) 0) = _
  simp [poissonPMFReal,Real.coe_toNNReal _ (mul_nonneg hr.le hT)]

private def intervalGenerator : Set (Set ℝ) :=
  {s | ∃ a b : ℝ, a < b ∧ Ioc a b = s}

private def bounded_intervals_span (c : ℝ≥0∞) (hc : c≠⊤) :
    (c • (volume : Measure ℝ)).FiniteSpanningSetsIn intervalGenerator := by
  let A (i : ℕ) := Ioc (-(i:ℝ)-1) ((i:ℝ)+1)
  refine ⟨A,?_,?_,?_⟩
  · intro i
    exact ⟨_,_,by change -(i:ℝ)-1 < (i:ℝ)+1; linarith [Nat.cast_nonneg (α:=ℝ) i],rfl⟩
  · intro i
    rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioc]
    exact ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top
  · ext x
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      obtain ⟨i,hi⟩ := exists_nat_gt |x|
      refine Set.mem_iUnion.mpr ⟨i,?_⟩
      change -(i:ℝ)-1 < x ∧ x ≤ (i:ℝ)+1
      constructor <;> linarith [neg_abs_le x,le_abs_self x]

theorem poissonClockMap_all_borel_intensity {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η) :
    (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict {z | z.1<1}).map
      (poissonCompletionClockMap n η) =
      ENNReal.ofReal (4/(n:ℝ)) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let c := ENNReal.ofReal (4/(n:ℝ))
  have g : MeasurableSpace.generateFrom intervalGenerator = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ioc ℝ).symm
  have π : IsPiSystem intervalGenerator := isPiSystem_Ioc (id : ℝ→ℝ) (id : ℝ→ℝ)
  have hv : (volume : Measure ℝ).FiniteSpanningSetsIn intervalGenerator := by
    simpa using bounded_intervals_span 1 ENNReal.one_ne_top
  rw [← Measure.prod_smul_left]
  symm
  apply Measure.prod_eq_generateFrom g g π π (bounded_intervals_span c ENNReal.ofReal_ne_top) hv
  rintro s ⟨a,b,hab,rfl⟩ t ⟨u,v,huv,rfl⟩
  rw [poissonClockMap_rectangle_intensity hn hη hab.le huv.le, Measure.smul_apply,smul_eq_mul,
    Real.volume_Ioc,Real.volume_Ioc]
  unfold c
  rw [← ENNReal.ofReal_mul (show 0 ≤ 4/(n:ℝ) from by positivity), ← ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ 4/(n:ℝ) from by positivity) (sub_nonneg.mpr hab.le))]
  congr 1
  ring

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def completionLogLabelMap (n : ℕ) (η : ℝ) (z : CompleteEdge n × (ℝ×ℝ)) :
    CompleteEdge n × (ℝ×ℝ) := (z.1,poissonCompletionClockMap n η z.2)

theorem completionLogLabel_all_borel_intensity {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ((Measure.count : Measure (CompleteEdge n)).prod
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict {z | z.1<1})).map
        (completionLogLabelMap n η) =
      ENNReal.ofReal (4/(n:ℝ)) • ((Measure.count : Measure (CompleteEdge n)).prod
        ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  change ((Measure.count : Measure (CompleteEdge n)).prod _).map
      (Prod.map id (poissonCompletionClockMap n η)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (poissonCompletionClockMap_meas n η),
    Measure.map_id,poissonClockMap_all_borel_intensity hn hη,Measure.prod_smul_right]

theorem completionLogLabel_cross_edges_mass {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    (C : Finset (CompleteEdge n)) {a b u v : ℝ} (hab : a≤b) (huv : u≤v) :
    ((Measure.count : Measure (CompleteEdge n)).prod
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict {z | z.1<1})).map
        (completionLogLabelMap n η) ((C : Set (CompleteEdge n)) ×ˢ (Ioc a b ×ˢ Ioc u v)) =
      ENNReal.ofReal ((4/(n:ℝ)) * C.card * (b-a) * (v-u)) := by
  rw [completionLogLabel_all_borel_intensity hn hη,Measure.smul_apply,smul_eq_mul,
    Measure.prod_prod,Measure.prod_prod,Measure.count_apply_finset,
    Real.volume_Ioc,Real.volume_Ioc]
  norm_cast
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) C.card),
    ← ENNReal.ofReal_mul (show 0 ≤ 4/(n:ℝ) from by positivity)]
  congr 1
  ring

#print axioms completionLogLabel_cross_edges_mass
#print axioms poisson_empty_window_probability
#print axioms completionLogLabel_all_borel_intensity
end AABFluid
