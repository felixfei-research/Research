import ASEPActualPalmMarkedNaturalPastCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedPastMeshTime (t:NNReal) (n:ℕ) (v:ℝ):NNReal:=
  min t (actualPalmMarkedMeshTime (n+1) ⌈max 0 v*((n:ℝ)+1)⌉₊)

theorem actualPalmMarkedPastMeshTimeLE (t:NNReal) (n:ℕ) (v:ℝ):
    actualPalmMarkedPastMeshTime t n v≤t:=min_le_left _ _

theorem actualPalmMarkedPastMeshTimeSandwich (t:NNReal) (n:ℕ) (v:ℝ) (hv:0≤v) (hvt:v≤t):
    v≤(actualPalmMarkedPastMeshTime t n v:ℝ)∧
    (actualPalmMarkedPastMeshTime t n v:ℝ)<v+1/((n:ℝ)+1):=by
  unfold actualPalmMarkedPastMeshTime actualPalmMarkedMeshTime
  rw [max_eq_right hv]
  have hn:0<(n:ℝ)+1:=by positivity
  have hceil: v*((n:ℝ)+1)≤(⌈v*((n:ℝ)+1)⌉₊:ℝ):=Nat.le_ceil _
  have hceil':(⌈v*((n:ℝ)+1)⌉₊:ℝ)<v*((n:ℝ)+1)+1:=Nat.ceil_lt_add_one (mul_nonneg hv hn.le)
  push_cast
  change v≤min (t:ℝ) ((⌈v*((n:ℝ)+1)⌉₊:ℝ)/((n:ℝ)+1))∧min (t:ℝ) ((⌈v*((n:ℝ)+1)⌉₊:ℝ)/((n:ℝ)+1))<_
  constructor
  · exact le_min hvt ((le_div_iff₀ hn).mpr hceil)
  · apply lt_of_le_of_lt (min_le_right _ _)
    apply (div_lt_iff₀ hn).mpr
    rw [add_mul,div_mul_cancel₀ _ hn.ne']
    exact hceil'

theorem actualPalmMarkedPastMeshTimeTendsto (t:NNReal) (v:ℝ) (hv:0≤v) (hvt:v≤t):
    Tendsto (fun n:ℕ=>(actualPalmMarkedPastMeshTime t n v:ℝ)) atTop (𝓝[≥] v):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro u hu
      exact Eventually.of_forall fun n=>hu.trans_le (actualPalmMarkedPastMeshTimeSandwich t n v hv hvt).1
    · intro u hu
      have H:Tendsto (fun n:ℕ=>v+1/((n:ℝ)+1)) atTop (𝓝 v):=by
        simpa using (tendsto_const_nhds (x:=v)).add tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [H.eventually (Iio_mem_nhds hu)] with n hn
      exact (actualPalmMarkedPastMeshTimeSandwich t n v hv hvt).2.trans hn
  · exact Eventually.of_forall fun n=>(actualPalmMarkedPastMeshTimeSandwich t n v hv hvt).1

theorem actualPalmMarkedPastMeshRateMeasurable (p:Fin 4→ℝ) (i:Fin 4) (t:NNReal) (n:ℕ):
    @Measurable (ActualPalmMarkedRealTimePath×ℝ) ℝ
      ((actualPalmMarkedNaturalPast t).prod (inferInstance:MeasurableSpace ℝ)) _
      (fun z=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization z.1 (actualPalmMarkedPastMeshTime t n z.2))):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  let F:=fun j:ℕ=>fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (min t (actualPalmMarkedMeshTime (n+1) j)))
  have hF:∀j,Measurable (F j):=fun j=>(actualPalmMarkedRateMeasurable p i).comp (actualPalmMarkedNaturalPastEvaluation t _ (min_le_left _ _))
  change Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>F (k z.2) z.1)
  intro A hA
  have he:(fun z:ActualPalmMarkedRealTimePath×ℝ=>F (k z.2) z.1) ⁻¹' A=
     ⋃j:ℕ,((fun z:ActualPalmMarkedRealTimePath×ℝ=>k z.2) ⁻¹' {j})∩((fun z:ActualPalmMarkedRealTimePath×ℝ=>F j z.1) ⁻¹' A):=by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · exact fun h=>⟨k z.2,rfl,h⟩
    · rintro ⟨j,hj,h⟩
      simpa [hj] using h
  rw [he]
  exact MeasurableSet.iUnion fun j=>(MeasurableSet.singleton j |>.preimage (hk.comp measurable_snd)).inter (hA.preimage ((hF j).comp measurable_fst))

#print axioms actualPalmMarkedPastMeshTimeLE
#print axioms actualPalmMarkedPastMeshTimeSandwich
#print axioms actualPalmMarkedPastMeshTimeTendsto
#print axioms actualPalmMarkedPastMeshRateMeasurable
end
end ASEPTwoPin
