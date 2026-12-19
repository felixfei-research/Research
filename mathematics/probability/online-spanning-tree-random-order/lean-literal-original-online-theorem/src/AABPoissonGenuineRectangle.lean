import AABPoissonRectangleLaw
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1300000
local instance : MeasurableSpace (CompleteEdge n) := ⊤
local instance : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev PoissonMarkedOffer (n : ℕ) := CompleteEdge n × ℝ × ℝ

def cheapPoissonIntensity (n : ℕ) (h M : ℝ) : Measure (PoissonMarkedOffer n) :=
  Measure.count.prod
    ((volume : Measure ℝ).restrict (Set.Ioc 0 h) |>.prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (M/n))))

def cheapPoissonRate (n : ℕ) (h M : ℝ) : ℝ≥0 :=
  Real.toNNReal ((Fintype.card (CompleteEdge n):ℝ)*h*(M/n))

def cheapPoissonPointLaw (n : ℕ) (h M : ℝ) : Measure (PoissonMarkedOffer n) :=
  (↑(cheapPoissonRate n h M) : ℝ≥0∞)⁻¹ • cheapPoissonIntensity n h M

theorem cheapPoissonIntensity_mass (n : ℕ) {h M : ℝ} (hh : 0≤h) (hM : 0≤M) :
    cheapPoissonIntensity n h M Set.univ = ↑(cheapPoissonRate n h M) := by
  unfold cheapPoissonIntensity cheapPoissonRate
  simp only [Measure.prod_prod,← Set.univ_prod_univ]
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc]
  simp only [sub_zero,Measure.count_univ]
  change _ = ENNReal.ofReal ((Fintype.card (CompleteEdge n):ℝ)*h*(M/n))
  have hpc : 0≤M/(n:ℝ) := by positivity
  rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hh),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [ENat.card_eq_coe_fintype_card,mul_assoc]

theorem cheapPoissonRate_pos {n : ℕ} (hn : 2≤n) {h M : ℝ} (hh : 0<h) (hM : 0<M) :
    0<cheapPoissonRate n h M := by
  haveI : Nonempty (CompleteEdge n) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change (0:ℕ)<1; omega⟩⟩
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc : (0:ℝ)<Fintype.card (CompleteEdge n) := by exact_mod_cast Fintype.card_pos
  unfold cheapPoissonRate
  exact Real.toNNReal_pos.mpr (mul_pos (mul_pos hc hh) (div_pos hM hN))

theorem cheapPoissonPointLaw_probability {n : ℕ} (hn : 2≤n) {h M : ℝ} (hh : 0<h) (hM : 0<M) :
    IsProbabilityMeasure (cheapPoissonPointLaw n h M) := by
  have hp := cheapPoissonRate_pos hn hh hM
  refine ⟨?_⟩
  rw [cheapPoissonPointLaw,Measure.smul_apply,smul_eq_mul,cheapPoissonIntensity_mass n hh.le hM.le]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') ENNReal.coe_ne_top

theorem cheapPoissonPointLaw_integral_intensity {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (f : PoissonMarkedOffer n → ℝ) :
    (cheapPoissonRate n h M:ℝ)*(∫ p,f p ∂cheapPoissonPointLaw n h M) =
      ∫ p,f p ∂cheapPoissonIntensity n h M := by
  have hp : (0:ℝ)<cheapPoissonRate n h M := by exact_mod_cast cheapPoissonRate_pos hn hh hM
  rw [cheapPoissonPointLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.coe_toReal,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

#print axioms cheapPoissonPointLaw_probability
#print axioms cheapPoissonPointLaw_integral_intensity

theorem genuineCheapPoisson_past_test_intensity {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M)
    (a b : ℝ) (score : PoissonMarkedOffer n → Finset (PoissonMarkedOffer n) → ℝ)
    (test : Finset (PoissonMarkedOffer n) → ℝ) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hs : ∀ x past, ‖score x past‖≤B) (ht : ∀ past, ‖test past‖≤C)
    (hm : ∀ k, Measurable (fun p : PoissonMarkedOffer n × (Fin k → PoissonMarkedOffer n) =>
      if a≤p.1.2.1 ∧ p.1.2.1<b then
        test (strictMarkedHistory (fun z => z.2.1) p.2 a)*
          score p.1 (strictMarkedHistory (fun z => z.2.1) p.2 p.1.2.1)
      else 0)) :
    let r := cheapPoissonRate n h M
    let ν := cheapPoissonPointLaw n h M
    poissonRectangleExpected r ν (fun k x => test (strictMarkedHistory (fun z => z.2.1) x a) *
        ∑ i : Fin k, if a≤(x i).2.1 ∧ (x i).2.1<b then
          score (x i) (strictMarkedHistory (fun z => z.2.1) x (x i).2.1) else 0) =
      ∑' k : ℕ, poissonPMFReal r k *
        ∫ p : PoissonMarkedOffer n × (Fin k → PoissonMarkedOffer n), if a≤p.1.2.1 ∧ p.1.2.1<b then
          test (strictMarkedHistory (fun z => z.2.1) p.2 a)*
            score p.1 (strictMarkedHistory (fun z => z.2.1) p.2 p.1.2.1)
        else 0 ∂(cheapPoissonIntensity n h M).prod (Measure.pi fun _ : Fin k => ν) := by
  let r := cheapPoissonRate n h M
  let ν := cheapPoissonPointLaw n h M
  letI : IsProbabilityMeasure ν := cheapPoissonPointLaw_probability hn hh hM
  have hr : (0:ℝ)<r := by exact_mod_cast cheapPoissonRate_pos hn hh hM
  let f (k : ℕ) (p : PoissonMarkedOffer n × (Fin k → PoissonMarkedOffer n)) :=
    if a≤p.1.2.1 ∧ p.1.2.1<b then
      test (strictMarkedHistory (fun z => z.2.1) p.2 a)*
        score p.1 (strictMarkedHistory (fun z => z.2.1) p.2 p.1.2.1) else 0
  let W (k : ℕ) := Measure.pi (fun _ : Fin k => ν)
  dsimp only
  rw [poissonRectangle_past_test_compensation r ν (fun z : PoissonMarkedOffer n => z.2.1)
    a b score test hB hC hs ht hm]
  change (r:ℝ) * (∑' k : ℕ, poissonPMFReal r k * ∫ p, f k p ∂ν.prod (W k)) =
    ∑' k : ℕ, poissonPMFReal r k * ∫ p, f k p ∂(cheapPoissonIntensity n h M).prod (W k)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hν : ν = ((↑r : ℝ≥0∞)⁻¹) • cheapPoissonIntensity n h M := rfl
  conv_lhs =>
    rw [hν,Measure.prod_smul_left,integral_smul_measure,ENNReal.toReal_inv,ENNReal.coe_toReal,smul_eq_mul]
  field_simp [hr.ne']
  <;> ring

#print axioms genuineCheapPoisson_past_test_intensity
