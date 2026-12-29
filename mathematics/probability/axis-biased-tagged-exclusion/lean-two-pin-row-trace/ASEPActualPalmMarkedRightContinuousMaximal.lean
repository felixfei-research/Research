import ASEPActualPalmMarkedCylinderMartingaleRightContinuous
import ASEPActualPalmMarkedCorrectedTerminalVariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmDenseMaximalTimes (T:NNReal):Set {s:NNReal//s≤T}:=
  range (fun q:ℚ=>(⟨min T (q:ℝ).toNNReal,min_le_left _ _⟩:{s:NNReal//s≤T}))∪{⟨T,le_rfl⟩}

theorem actualPalmDenseMaximalTimesCountable (T:NNReal): (actualPalmDenseMaximalTimes T).Countable:=
  (Set.countable_range _).union (Set.countable_singleton _)

theorem actualPalmDenseMaximalTimesHit {Ω:Type*} (f:NNReal→Ω→ℝ) (a:Ω) (T:NNReal) (ε:ℝ)
    (hR:∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a))):
    (∃s:NNReal,s≤T∧ε < |f s a|)↔∃s∈actualPalmDenseMaximalTimes T,ε < |f s.1 a|:=by
  constructor
  · rintro ⟨s,hs,hf⟩
    by_cases h:s=T
    · subst s;exact ⟨⟨T,le_rfl⟩,Or.inr rfl,hf⟩
    · have hsT:s<T:=lt_of_le_of_ne hs h
      have H:∀ᶠv:ℝ in 𝓝[≥] (s:ℝ),ε < |f v.toNNReal a|:=by
        have h:=((hR (s:ℝ) s.2).abs.eventually (eventually_gt_nhds (show ε < |f ((s:ℝ).toNNReal) a| by simpa using hf)))
        exact h
      obtain ⟨δ,hδ,hA⟩:=Metric.mem_nhdsWithin_iff.mp H
      have hr: (s:ℝ)<min (T:ℝ) ((s:ℝ)+δ):=lt_min (by exact_mod_cast hsT) (by linarith)
      obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hr
      have hq0:0≤(q:ℝ):=s.2.trans hq1.le
      have hqT:(q:ℝ).toNNReal≤T:=by exact_mod_cast (show ((q:ℝ).toNNReal:ℝ)≤(T:ℝ) by rw [Real.coe_toNNReal _ hq0];exact ((lt_min_iff.mp hq2).1).le)
      have hball:(q:ℝ)∈Metric.ball (s:ℝ) δ:=by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hq1.le)]
        linarith [(lt_min_iff.mp hq2).2]
      have hgood:=hA ⟨hball,hq1.le⟩
      refine ⟨⟨min T (q:ℝ).toNNReal,min_le_left _ _⟩,Or.inl ⟨q,rfl⟩,?_⟩
      change ε < |f (min T (q:ℝ).toNNReal) a|
      rw [min_eq_right hqT]
      exact hgood
  · rintro ⟨s,hs,hf⟩
    exact ⟨s.1,s.2,hf⟩

theorem actualPalmL2RightContinuousMaximal {Ω:Type*} {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:NNReal→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀t,ms t≤m)
    (f:NNReal→Ω→ℝ) (hf:∀t,MemLp (f t) 2 μ) (hAd:∀t,@StronglyMeasurable Ω ℝ _ (ms t) (f t))
    (hM:∀s t,s≤t→∀B,@MeasurableSet Ω (ms s) B→∫a in B,f t a-f s a ∂μ=0)
    (hR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)))
    (ε:ℝ) (hε:0<ε) (T:NNReal):
    μ {a | ∃s:NNReal,s≤T∧ε < |f s a|}≤ENNReal.ofReal ((∫a,(f T a)^2 ∂μ)/ε^2):=by
  let S:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show S.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hC:=actualPalmL2CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>hms htu) (fun t=>hle t.1) (fun t=>f t.1) (f T) (fun t=>hf t.1) (hf T)
    (fun t=>hAd t.1) (fun t B hB=>hM t.1 T t.2 B hB) ε hε times
  apply (measure_mono_ae (show {a|∃s:NNReal,s≤T∧ε < |f s a|}≤ᶠ[ae μ]{a|∃n:ℕ,ε < |f (times n).1 a|} from ?_)).trans hC
  filter_upwards [hR] with a hr ha
  obtain ⟨s,hs,hf⟩:=(actualPalmDenseMaximalTimesHit f a T ε hr).mp ha
  rw [he] at hs
  obtain ⟨n,rfl⟩:=hs
  exact ⟨n,hf⟩

#print axioms actualPalmDenseMaximalTimesCountable
#print axioms actualPalmDenseMaximalTimesHit
#print axioms actualPalmL2RightContinuousMaximal
end
end ASEPTwoPin
