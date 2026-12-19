import AABPoissonOrderedRuleMeasurable
import AABActualPriceThreshold
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonThresholdPolicy {n K : ℕ} (θ : ActiveType K→ℝ→ℝ) : PoissonVirtualRule n :=
  fun z _ b => decide (∃ j : ActiveType K, z.2.1 ∈ classEdges b K j ∧ (n:ℝ)*z.2.2≤θ j z.1)

theorem poissonThresholdPolicy_measurable {n K : ℕ} (θ : ActiveType K→ℝ→ℝ)
    (hm : ∀ j, Measurable (θ j)) : TapeMeasurablePoissonRule (poissonThresholdPolicy (n:=n) θ) := by
  intro k I
  let D := CheapPhysicalOffer n × ((Fin k→CheapPhysicalOffer n) × VirtualPartition n)
  have hset : MeasurableSet {p : D | ∃ j : ActiveType K,
      p.1.2.1∈classEdges p.2.2 K j ∧ (n:ℝ)*p.1.2.2≤θ j p.1.1} := by
    rw [show {p : D | ∃ j : ActiveType K,
        p.1.2.1∈classEdges p.2.2 K j ∧ (n:ℝ)*p.1.2.2≤θ j p.1.1} =
        ⋃ j : ActiveType K, {p : D | p.1.2.1∈classEdges p.2.2 K j} ∩
          {p : D | (n:ℝ)*p.1.2.2≤θ j p.1.1} by ext p; simp]
    apply MeasurableSet.iUnion
    intro j
    have he : Measurable (fun p : D => p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hb : Measurable (fun p : D => p.2.2) := measurable_snd.comp measurable_snd
    have hg : MeasurableSet {q : CompleteEdge n×VirtualPartition n | q.1∈classEdges q.2 K j} :=
      (Set.to_countable _).measurableSet
    exact (hg.preimage (he.prodMk hb)).inter (measurableSet_le
      (measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      ((hm j).comp (measurable_fst.comp measurable_fst)))
  have he (p : D) : poissonThresholdPolicy (n:=n) θ p.1 (I.image p.2.1) p.2.2 =
      if p∈{q : D | ∃ j : ActiveType K, q.1.2.1∈classEdges q.2.2 K j ∧ (n:ℝ)*q.1.2.2≤θ j q.1.1}
        then true else false := by
    unfold poissonThresholdPolicy
    split <;> simp_all
  simp_rw [he]
  exact measurable_const.piecewise hset measurable_const

theorem poissonThresholdPolicy_on_actual_class {n K : ℕ} (hK : 1≤K) (θ : ActiveType K→ℝ→ℝ)
    (P : Finset (CheapPhysicalOffer n)) (t w : ℝ) (e : CompleteEdge n) (j : ActiveType K)
    (he : e∈classEdges (actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P) K j) :
    poissonAcceptedMark (K:=K) (poissonThresholdPolicy θ) P t e w =
      if (n:ℝ)*w≤θ j t then 1 else 0 := by
  let b := actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P
  have hb := actualPoissonVirtualReplay_valid K hK (poissonThresholdPolicy θ) P
  have hne : b e.val.1 ≠ b e.val.2 := by
    intro heq
    exact classEdges_inactive_none b e heq j he
  obtain ⟨a,ha,hu⟩ := classEdges_active_existsUnique b hb e hne
  have hU (q : ActiveType K) (hq : e∈classEdges b K q) : q=j := (hu q hq).trans (hu j he).symm
  have hh : (∃ q : ActiveType K,e∈classEdges b K q ∧ (n:ℝ)*w≤θ q t) ↔ (n:ℝ)*w≤θ j t := by
    constructor
    · rintro ⟨q,hq,h⟩
      rwa [hU q hq] at h
    · intro h
      exact ⟨j,he,h⟩
  unfold poissonAcceptedMark poissonThresholdPolicy
  change (if decide (∃ q : ActiveType K,e∈classEdges b K q ∧ (n:ℝ)*w≤θ q t) then (1:ℝ) else 0) = _
  simp [hh]

theorem physical_poisson_cutoff_integrals {n : ℕ} (hn : 0<n) {M θ : ℝ}
    (h0 : 0≤θ) (h1 : θ≤M) :
    (∫ w in Ioc 0 (M/n), if (n:ℝ)*w≤θ then (1:ℝ) else 0) = θ/n ∧
    (∫ w in Ioc 0 (M/n), w*(if (n:ℝ)*w≤θ then (1:ℝ) else 0)) = θ^2/(2*(n:ℝ)^2) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hle (w : ℝ) : (n:ℝ)*w≤θ ↔ w≤θ/(n:ℝ) := by rw [le_div_iff₀ hn',mul_comm (n:ℝ) w]
  have hq : 0≤θ/(n:ℝ) := div_nonneg h0 hn'.le
  have he : Iic (θ/(n:ℝ)) ∩ Ioc 0 (M/n) = Ioc 0 (θ/n) := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (div_le_div_of_nonneg_right h1 hn'.le)⟩⟩
  have hf (w : ℝ) : (if (n:ℝ)*w≤θ then (1:ℝ) else 0) = (Iic (θ/(n:ℝ))).indicator (fun _ => 1) w := by
    by_cases hw : w≤θ/(n:ℝ) <;> simp [hle,hw]
  have hg (w : ℝ) : w*(if (n:ℝ)*w≤θ then (1:ℝ) else 0) = (Iic (θ/(n:ℝ))).indicator id w := by
    by_cases h : w≤θ/(n:ℝ) <;> simp [hle,h]
  constructor
  · simp_rw [hf]
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he]
    simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hq]
  · simp_rw [hg]
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
      ← intervalIntegral.integral_of_le hq]
    have H := integral_id (a:=0) (b:=θ/(n:ℝ))
    change (∫ x in 0..θ/(n:ℝ), x) = _
    rw [H]
    field_simp <;> ring

#print axioms poissonThresholdPolicy_measurable
#print axioms physical_poisson_cutoff_integrals
end AABFluid
