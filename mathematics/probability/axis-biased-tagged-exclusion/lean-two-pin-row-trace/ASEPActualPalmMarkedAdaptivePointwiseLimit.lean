import ASEPActualPalmMarkedUniformPathCompletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCauchyRealEventMeasurable {Ω:Type*} [MeasurableSpace Ω] (F:ℕ→Ω→ℝ)
    (hF:∀n,Measurable (F n)):
    MeasurableSet {a | CauchySeq (fun n=>F n a)}:=by
  let δ:=fun j:ℕ=>((j:ℝ)+1)⁻¹
  have hd:∀j,0<δ j:=fun j=>by unfold δ;positivity
  have hD:Tendsto δ atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hE:{a | CauchySeq (fun n=>F n a)}=⋂j:ℕ,⋃N:ℕ,⋂m:ℕ,⋂n:ℕ,{a|(N≤m∧N≤n)→dist (F m a) (F n a)<δ j}:=by
    ext a
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_iUnion,Metric.cauchySeq_iff]
    constructor
    · intro h j
      obtain ⟨N,H⟩:=h (δ j) (hd j)
      exact ⟨N,fun m n hm=>H m hm.1 n hm.2⟩
    · intro H ε hε
      obtain ⟨j,hj⟩:=(hD.eventually (eventually_lt_nhds hε)).exists
      obtain ⟨N,HN⟩:=H j
      exact ⟨N,fun m hm n hn=>(HN m n ⟨hm,hn⟩).trans hj⟩
  rw [hE]
  apply MeasurableSet.iInter
  intro j;apply MeasurableSet.iUnion
  intro N;apply MeasurableSet.iInter
  intro m;apply MeasurableSet.iInter
  intro n
  by_cases h:N≤m∧N≤n
  · simpa [h] using measurableSet_lt ((hF m).dist (hF n)) (measurable_const (a:=δ j))
  · simp [h]

theorem actualPalmPointwiseRealLimitMeasurable {Ω:Type*} [MeasurableSpace Ω] (F:ℕ→Ω→ℝ)
    (hF:∀n,Measurable (F n)):
    Measurable (actualPalmPointwiseRealLimit F):=by
  let S:={a | CauchySeq (fun n=>F n a)}
  have hS:MeasurableSet S:=actualPalmCauchyRealEventMeasurable F hF
  let G:=fun n=>S.indicator (F n)
  have hG:∀n,Measurable (G n):=fun n=>(hF n).indicator hS
  have H:Tendsto G atTop (𝓝 (actualPalmPointwiseRealLimit F)):=by
    rw [tendsto_pi_nhds]
    intro a
    by_cases ha:a∈S
    · have hx:=actualPalmPointwiseRealLimitTendsto F a ha
      simpa [G,Set.indicator_of_mem ha] using hx
    · have he:actualPalmPointwiseRealLimit F a=0:=by unfold actualPalmPointwiseRealLimit;exact if_neg ha
      rw [he]
      simpa [G,Set.indicator_of_notMem ha] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
  exact measurable_of_tendsto_metrizable hG H

def actualPalmMarkedCompletedEnvMartingale (ρ:ℝ) (p:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):ActualPalmMarkedRealTimePath→ℝ:=
  actualPalmPointwiseRealLimit (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t)

theorem actualPalmMarkedCompletedEnvMartingaleAdapted (ρ:ℝ) (p:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):
    @StronglyMeasurable ActualPalmMarkedRealTimePath ℝ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCompletedEnvMartingale ρ p V g r t):=by
  letI:MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(actualPalmMarkedEnvMartingaleAdapted ρ p (V (r n)) (g (r n)) t).measurable)).stronglyMeasurable

#print axioms actualPalmCauchyRealEventMeasurable
#print axioms actualPalmPointwiseRealLimitMeasurable
#print axioms actualPalmMarkedCompletedEnvMartingaleAdapted
end
end ASEPTwoPin
