import AABPoissonCompletionRace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1300000

def completionThreshold (n : ℕ) (t : ℝ) : ℝ := 4 / ((n:ℝ)*(1-t))

def completionPhysicalStrip (n : ℕ) (a b u v : ℝ) : Set (ℝ×ℝ) :=
  {z | z.1 ∈ Set.Ioc a b ∧ u*completionThreshold n z.1 < z.2 ∧ z.2 ≤ v*completionThreshold n z.1}

theorem completionPhysicalStrip_meas (n : ℕ) (a b u v : ℝ) :
    MeasurableSet (completionPhysicalStrip n a b u v) := by
  let f (z : ℝ×ℝ) := completionThreshold n z.1
  have hf : Measurable f := measurable_const.div
    (measurable_const.mul (measurable_const.sub measurable_fst))
  exact (measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_lt (measurable_const.mul hf) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul hf)))

theorem physicalCompletionStrip_intensity {n : ℕ} (hn : 0<n) {a b u v : ℝ}
    (hab : a≤b) (hb : b<1) (huv : u≤v) :
    (volume.prod (volume : Measure ℝ)) (completionPhysicalStrip n a b u v) =
      ENNReal.ofReal ((4/(n:ℝ))*(v-u)*Real.log ((1-a)/(1-b))) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let f (t : ℝ) := (4/(n:ℝ))*(v-u)*(1-t)⁻¹
  have hm (t : ℝ) :
      (volume : Measure ℝ) (Prod.mk t ⁻¹' completionPhysicalStrip n a b u v) =
        (Set.Ioc a b).indicator (fun t => ENNReal.ofReal (f t)) t := by
    by_cases ht : t∈Set.Ioc a b
    · have he : Prod.mk t ⁻¹' completionPhysicalStrip n a b u v =
          Set.Ioc (u*completionThreshold n t) (v*completionThreshold n t) := by
        ext x
        change (t ∈ Set.Ioc a b ∧ u*completionThreshold n t < x ∧ x ≤ v*completionThreshold n t) ↔ _
        simp [ht]
      rw [he,Real.volume_Ioc,indicator_of_mem ht]
      congr 1
      unfold completionThreshold f
      have hT : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr (ht.2.trans_lt hb))
      field_simp [hT,hn0.ne']
      <;> ring
    · rw [indicator_of_notMem ht]
      have he : Prod.mk t ⁻¹' completionPhysicalStrip n a b u v = ∅ := by
        ext x
        change (t ∈ Set.Ioc a b ∧ u*completionThreshold n t < x ∧ x ≤ v*completionThreshold n t) ↔ _
        simp [ht]
      rw [he,measure_empty]
  have hfi : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
    exact fun t ht => ne_of_gt (sub_pos.mpr (ht.2.trans_lt hb))
  have his : Integrable f ((volume : Measure ℝ).restrict (Set.Ioc a b)) :=
    hfi.1
  have hfn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] f := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hT : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hb)
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hn0.le) (sub_nonneg.mpr huv)) (inv_nonneg.mpr hT.le)
  rw [Measure.prod_apply (completionPhysicalStrip_meas n a b u v)]
  simp_rw [hm]
  rw [lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal his hfn]
  rw [← intervalIntegral.integral_of_le hab]
  congr 1
  unfold f
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1,
    integral_inv_of_pos (sub_pos.mpr hb) (sub_pos.mpr (hab.trans_lt hb))]

#print axioms physicalCompletionStrip_intensity

def poissonCompletionClockMap (n : ℕ) (η : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (Real.log (η/(1-z.1)),z.2/completionThreshold n z.1)

theorem poissonCompletionClockMap_meas (n : ℕ) (η : ℝ) : Measurable (poissonCompletionClockMap n η) := by
  have h : Measurable (fun z : ℝ×ℝ => completionThreshold n z.1) :=
    measurable_const.div (measurable_const.mul (measurable_const.sub measurable_fst))
  exact (Real.measurable_log.comp (measurable_const.div (measurable_const.sub measurable_fst))).prodMk
    (measurable_snd.div h)

theorem poissonClockMap_rectangle_intensity {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    {a b u v : ℝ} (hab : a≤b) (huv : u≤v) :
    (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict {z | z.1<1}).map
      (poissonCompletionClockMap n η) (Set.Ioc a b ×ˢ Set.Ioc u v) =
      ENNReal.ofReal ((4/(n:ℝ))*(v-u)*(b-a)) := by
  let ta := 1-η*Real.exp (-a)
  let tb := 1-η*Real.exp (-b)
  have hta : ta<1 := sub_lt_self _ (mul_pos hη (Real.exp_pos _))
  have htb : tb<1 := sub_lt_self _ (mul_pos hη (Real.exp_pos _))
  have htt : ta≤tb := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hab)) hη.le
    exact sub_le_sub_left h _
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hm : MeasurableSet (Set.Ioc a b ×ˢ Set.Ioc u v) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [Measure.map_apply (poissonCompletionClockMap_meas n η) hm,
    Measure.restrict_apply (hm.preimage (poissonCompletionClockMap_meas n η))]
  have he : (poissonCompletionClockMap n η ⁻¹' (Set.Ioc a b ×ˢ Set.Ioc u v)) ∩
      {z | z.1 < 1} = completionPhysicalStrip n ta tb u v := by
    ext z
    change ((a < Real.log (η/(1-z.1)) ∧ Real.log (η/(1-z.1)) ≤ b) ∧
      (u < z.2/completionThreshold n z.1 ∧ z.2/completionThreshold n z.1 ≤ v)) ∧ z.1 < 1 ↔
      (ta < z.1 ∧ z.1 ≤ tb) ∧ u*completionThreshold n z.1 < z.2 ∧ z.2 ≤ v*completionThreshold n z.1
    by_cases hz : z.1<1
    · have hh : 0<1-z.1 := sub_pos.mpr hz
      have hratio : 0<η/(1-z.1) := div_pos hη hh
      have hT : 0<completionThreshold n z.1 := by unfold completionThreshold; positivity
      have h₁ : a < Real.log (η/(1-z.1)) ↔ ta < z.1 := by
        rw [← Real.exp_lt_exp, Real.exp_log hratio,lt_div_iff₀ hh]
        unfold ta
        rw [Real.exp_neg]
        constructor
        · intro h
          have H : 1-z.1 < (Real.exp a)⁻¹*η :=
            (lt_inv_mul_iff₀ (Real.exp_pos a)).mpr h
          linarith
        · intro h
          have H : 1-z.1 < (Real.exp a)⁻¹*η := by linarith
          exact (lt_inv_mul_iff₀ (Real.exp_pos a)).mp H
      have h₂ : Real.log (η/(1-z.1)) ≤ b ↔ z.1≤tb := by
        rw [← Real.exp_le_exp, Real.exp_log hratio,div_le_iff₀ hh]
        unfold tb
        rw [Real.exp_neg]
        constructor
        · intro h
          have H : (Real.exp b)⁻¹*η ≤ 1-z.1 :=
            (inv_mul_le_iff₀ (Real.exp_pos b)).mpr (by simpa [mul_comm] using h)
          linarith
        · intro h
          have H : (Real.exp b)⁻¹*η ≤ 1-z.1 := by linarith
          simpa [mul_comm] using (inv_mul_le_iff₀ (Real.exp_pos b)).mp H
      simp [h₁,h₂,hz,lt_div_iff₀ hT,div_le_iff₀ hT,mul_comm v]
    · simp only [hz,and_false,false_iff]
      exact fun h => hz (h.1.2.trans_lt htb)
  rw [he,physicalCompletionStrip_intensity hn htt htb huv]
  have hcal : (1-ta)/(1-tb) = Real.exp (b-a) := by
    unfold ta tb
    rw [show 1-(1-η*Real.exp (-a)) = η*Real.exp (-a) by ring,
      show 1-(1-η*Real.exp (-b)) = η*Real.exp (-b) by ring,
      mul_div_mul_left _ _ hη.ne', ← Real.exp_sub]
    congr 1
    ring
  rw [hcal,Real.log_exp]

#print axioms poissonClockMap_rectangle_intensity
