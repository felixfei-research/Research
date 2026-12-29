import ASEPFiniteRangeMarkedFiniteCountMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeMarkedCountBoxTailMass (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (N:ℕ):
    asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑(asepFiniteRangeCountBox D N):Set (ASEPFiniteRangeCountRegister D))ᶜ univ≤
      ENNReal.ofReal (Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re):=by
  rw [asepFiniteRangeMarkedSliceMass]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (asepFiniteRangeMarkedCountTailBound D p hp t ht u N)
  apply asepFiniteRangeMarkedInfiniteMonotone D p hp t ht
  intro z
  rw [asepFiniteRangeMarkedCountIndicatorApply,asepFiniteRangeMarkedCountIndicatorApply]
  by_cases h:z.2∈asepFiniteRangeCountBox D N
  · rw [if_neg (show ¬z.2∈(↑(asepFiniteRangeCountBox D N):Set (ASEPFiniteRangeCountRegister D))ᶜ from by simpa using h)]
    split_ifs <;> simp
  · rw [if_pos (show z.2∈(↑(asepFiniteRangeCountBox D N):Set (ASEPFiniteRangeCountRegister D))ᶜ from h),
      if_pos (show z.2∈{c:ASEPFiniteRangeCountRegister D|N≤∑i:{z:Site // z∈D},c i} from asepFiniteRangeCountBoxComplementTail D N z.2 h)]

theorem asepFiniteRangeMarkedCountTotalMass (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D):
    ∑'c:ASEPFiniteRangeCountRegister D,asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c} univ=1:=by
  let f:=fun c:ASEPFiniteRangeCountRegister D=>asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c} univ
  let Z:=∑'c,f c
  have hZ:Z≤1:=by
    unfold Z
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro C
    unfold f
    rw [asepFiniteRangeMarkedCountMassFiniteSum]
    calc
      _≤asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑C:Set (ASEPFiniteRangeCountRegister D)) univ+
          asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑C:Set (ASEPFiniteRangeCountRegister D))ᶜ univ:=le_self_add
      _=1:=asepFiniteRangeMarkedCountMassComplement D p hp t ht u (↑C:Set (ASEPFiniteRangeCountRegister D))
  have hlim:Tendsto (fun N:ℕ=>ENNReal.ofReal (Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re)) atTop (𝓝 0):=by
    let B:=Real.exp ((∑i∈D,p i)*t)*(asepFiniteRangeMarkedCountExp D u).re
    have hB:0≤B:=by unfold B asepFiniteRangeMarkedCountExp;change 0≤Real.exp _*(2:ℝ)^asepFiniteRangeMarkedTotalCount D u;positivity
    have he:∀N:ℕ,ENNReal.ofReal (Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re)=
      ENNReal.ofReal B*(ENNReal.ofReal (2:ℝ)⁻¹)^N:=by
      intro N
      have H:Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re=B*((2:ℝ)⁻¹)^N:=by unfold B;rw [inv_pow];ring
      rw [H,ENNReal.ofReal_mul hB,ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹)]
    simp_rw [he]
    have hh:ENNReal.ofReal (2:ℝ)⁻¹<1:=by norm_num
    have h:= ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal B) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hh) (Or.inr (ENNReal.ofReal_ne_top (r:=B)))
    simpa using h
  have hzlim:Tendsto (fun N:ℕ=>Z+ENNReal.ofReal (Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re)) atTop (𝓝 Z):=by
    simpa using (tendsto_const_nhds (x:=Z)).add hlim
  apply le_antisymm hZ
  apply ge_of_tendsto hzlim
  filter_upwards with N
  calc
    1=asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑(asepFiniteRangeCountBox D N):Set (ASEPFiniteRangeCountRegister D)) univ+
      asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑(asepFiniteRangeCountBox D N):Set (ASEPFiniteRangeCountRegister D))ᶜ univ:=
      (asepFiniteRangeMarkedCountMassComplement D p hp t ht u _).symm
    _≤Z+ENNReal.ofReal (Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re):=
      add_le_add (by rw [←asepFiniteRangeMarkedCountMassFiniteSum];exact ENNReal.sum_le_tsum _) (asepFiniteRangeMarkedCountBoxTailMass D p hp t ht u N)

def asepFiniteRangeMarkedTransitionMeasure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D):Measure (ASEPFiniteRangeMarkedState D):=
  Measure.sum fun c:ASEPFiniteRangeCountRegister D=>Measure.map (fun η:ActualPalmConfig=>(η,c)) (asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c})

theorem asepFiniteRangeMarkedTransitionProbability (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D):IsProbabilityMeasure (asepFiniteRangeMarkedTransitionMeasure D p hp t ht u):=by
  constructor
  unfold asepFiniteRangeMarkedTransitionMeasure
  rw [Measure.sum_apply (fun c:ASEPFiniteRangeCountRegister D=>Measure.map (fun η:ActualPalmConfig=>(η,c)) (asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c})) (MeasurableSet.univ:MeasurableSet (univ:Set (ASEPFiniteRangeMarkedState D)))]
  have H:∀c:ASEPFiniteRangeCountRegister D,Measure.map (fun η:ActualPalmConfig=>(η,c)) (asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c}) univ=
      asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c} univ:=by
    intro c
    have hm:Measurable (fun η:ActualPalmConfig=>(η,c)):=measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ]
  simp_rw [H]
  exact asepFiniteRangeMarkedCountTotalMass D p hp t ht u

#print axioms asepFiniteRangeMarkedCountBoxTailMass
#print axioms asepFiniteRangeMarkedCountTotalMass
#print axioms asepFiniteRangeMarkedTransitionProbability
end
end ASEPTwoPin
