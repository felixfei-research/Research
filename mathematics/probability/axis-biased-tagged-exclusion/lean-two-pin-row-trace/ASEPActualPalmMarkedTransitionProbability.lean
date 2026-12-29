import ASEPActualPalmMarkedFiniteCountMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmMarkedCountBoxTailMass (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (N:ℕ):
    actualPalmMarkedSliceMeasure p hp t ht u (↑(actualPalmCountBox N):Set ActualPalmCountRegister)ᶜ univ≤
      ENNReal.ofReal (Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re):=by
  rw [actualPalmMarkedSliceMass]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (actualPalmMarkedCountTailBound p hp t ht u N)
  apply actualPalmMarkedInfiniteMonotone p hp t ht
  intro z
  rw [actualPalmMarkedCountIndicatorApply,actualPalmMarkedCountIndicatorApply]
  by_cases h:z.2∈actualPalmCountBox N
  · rw [if_neg (show ¬z.2∈(↑(actualPalmCountBox N):Set ActualPalmCountRegister)ᶜ from by simpa using h)]
    split_ifs <;> simp
  · rw [if_pos (show z.2∈(↑(actualPalmCountBox N):Set ActualPalmCountRegister)ᶜ from h),
      if_pos (show z.2∈{c:ActualPalmCountRegister|N≤∑i:Fin 4,c i} from actualPalmCountBoxComplementTail N z.2 h)]

theorem actualPalmMarkedCountTotalMass (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState):
    ∑'c:ActualPalmCountRegister,actualPalmMarkedSliceMeasure p hp t ht u {c} univ=1:=by
  let f:=fun c:ActualPalmCountRegister=>actualPalmMarkedSliceMeasure p hp t ht u {c} univ
  let Z:=∑'c,f c
  have hZ:Z≤1:=by
    unfold Z
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro C
    unfold f
    rw [actualPalmMarkedCountMassFiniteSum]
    calc
      _≤actualPalmMarkedSliceMeasure p hp t ht u (↑C:Set ActualPalmCountRegister) univ+
          actualPalmMarkedSliceMeasure p hp t ht u (↑C:Set ActualPalmCountRegister)ᶜ univ:=le_self_add
      _=1:=actualPalmMarkedCountMassComplement p hp t ht u (↑C:Set ActualPalmCountRegister)
  have hlim:Tendsto (fun N:ℕ=>ENNReal.ofReal (Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re)) atTop (𝓝 0):=by
    let B:=Real.exp ((∑i:Fin 4,p i)*t)*(actualPalmMarkedCountExp u).re
    have hB:0≤B:=by unfold B actualPalmMarkedCountExp;change 0≤Real.exp _*(2:ℝ)^actualPalmMarkedTotalCount u;positivity
    have he:∀N:ℕ,ENNReal.ofReal (Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re)=
      ENNReal.ofReal B*(ENNReal.ofReal (2:ℝ)⁻¹)^N:=by
      intro N
      have H:Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re=B*((2:ℝ)⁻¹)^N:=by unfold B;rw [inv_pow];ring
      rw [H,ENNReal.ofReal_mul hB,ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹)]
    simp_rw [he]
    have hh:ENNReal.ofReal (2:ℝ)⁻¹<1:=by norm_num
    have h:= ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal B) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hh) (Or.inr (ENNReal.ofReal_ne_top (r:=B)))
    simpa using h
  have hzlim:Tendsto (fun N:ℕ=>Z+ENNReal.ofReal (Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re)) atTop (𝓝 Z):=by
    simpa using (tendsto_const_nhds (x:=Z)).add hlim
  apply le_antisymm hZ
  apply ge_of_tendsto hzlim
  filter_upwards with N
  calc
    1=actualPalmMarkedSliceMeasure p hp t ht u (↑(actualPalmCountBox N):Set ActualPalmCountRegister) univ+
      actualPalmMarkedSliceMeasure p hp t ht u (↑(actualPalmCountBox N):Set ActualPalmCountRegister)ᶜ univ:=
      (actualPalmMarkedCountMassComplement p hp t ht u _).symm
    _≤Z+ENNReal.ofReal (Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re):=
      add_le_add (by rw [←actualPalmMarkedCountMassFiniteSum];exact ENNReal.sum_le_tsum _) (actualPalmMarkedCountBoxTailMass p hp t ht u N)

def actualPalmMarkedTransitionMeasure (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState):Measure ActualPalmMarkedState:=
  Measure.sum fun c:ActualPalmCountRegister=>Measure.map (fun η:ActualPalmConfig=>(η,c)) (actualPalmMarkedSliceMeasure p hp t ht u {c})

theorem actualPalmMarkedTransitionProbability (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState):IsProbabilityMeasure (actualPalmMarkedTransitionMeasure p hp t ht u):=by
  constructor
  unfold actualPalmMarkedTransitionMeasure
  rw [Measure.sum_apply (fun c:ActualPalmCountRegister=>Measure.map (fun η:ActualPalmConfig=>(η,c)) (actualPalmMarkedSliceMeasure p hp t ht u {c})) (MeasurableSet.univ:MeasurableSet (univ:Set ActualPalmMarkedState))]
  have H:∀c:ActualPalmCountRegister,Measure.map (fun η:ActualPalmConfig=>(η,c)) (actualPalmMarkedSliceMeasure p hp t ht u {c}) univ=
      actualPalmMarkedSliceMeasure p hp t ht u {c} univ:=by
    intro c
    have hm:Measurable (fun η:ActualPalmConfig=>(η,c)):=measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ]
  simp_rw [H]
  exact actualPalmMarkedCountTotalMass p hp t ht u

#print axioms actualPalmMarkedCountBoxTailMass
#print axioms actualPalmMarkedCountTotalMass
#print axioms actualPalmMarkedTransitionProbability
end
end ASEPTwoPin
