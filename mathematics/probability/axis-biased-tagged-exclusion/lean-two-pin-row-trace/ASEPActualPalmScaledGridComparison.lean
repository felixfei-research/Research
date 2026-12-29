import ASEPActualPalmScaledGridModulusTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmScaledGridCover (T:NNReal) (hT:0<T) (m:ℕ) (hm:0<m)
    (t:NNReal) (ht:t≤T):
    ∃j:Fin m,∃v:NNReal,v≤T/(m:NNReal)∧t=(j.val:NNReal)*(T/(m:NNReal))+v:=by
  let D:=T/(m:NNReal)
  have hm':0<(m:NNReal):=by exact_mod_cast hm
  have hD:0<D:=div_pos hT hm'
  have he:(m:NNReal)*D=T:=by unfold D;rw [mul_comm,div_mul_cancel₀ _ hm'.ne']
  by_cases h:t=T
  · have hj:m-1<m:=by omega
    refine ⟨⟨m-1,hj⟩,D,le_rfl,?_⟩
    change t=((m-1:ℕ):NNReal)*D+D
    have hnat:m-1+1=m:=by omega
    calc
      t=T:=h
      _=(m:NNReal)*D:=he.symm
      _=(((m-1:ℕ):NNReal)+1)*D:=by congr 1;exact_mod_cast hnat.symm
      _=_:=by ring
  · have hlt:t<T:=lt_of_le_of_ne ht h
    let j:=⌊t/D⌋₊
    have hj:j<m:=(Nat.floor_lt (zero_le _)).mpr ((div_lt_iff₀ hD).mpr (by rwa [he]))
    have hl:(j:NNReal)*D≤t:=(le_div_iff₀ hD).mp (Nat.floor_le (zero_le _))
    have hu:t<((j:NNReal)+1)*D:=(div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (t/D))
    refine ⟨⟨j,hj⟩,t-(j:NNReal)*D,?_ ,?_⟩
    · change t-(j:NNReal)*D≤D
      exact tsub_le_iff_right.mpr (by rw [add_comm,←add_one_mul];exact hu.le)
    · change t=(j:NNReal)*D+(t-(j:NNReal)*D)
      exact (add_tsub_cancel_of_le hl).symm

theorem actualPalmScaledGridComparison {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:NNReal→Ω→ℝ) (T:NNReal) (hT:0<T) (m:ℕ) (hm:0<m) (ε:ℝ):
    μ (actualPalmScaledPathDifferenceEvent X Y T ε)≤
    (∑j:Fin m,μ {a|ε/3*Real.sqrt (T:ℝ)<
      |X ((j.val:NNReal)*(T/(m:NNReal))) a-Y ((j.val:NNReal)*(T/(m:NNReal))) a|})+
    μ (actualPalmScaledGridModulusEvent X T m (ε/3))+
    μ (actualPalmScaledGridModulusEvent Y T m (ε/3)):=by
  let D:=T/(m:NNReal)
  let A:=fun j:Fin m=>{a|ε/3*Real.sqrt (T:ℝ)<
    |X ((j.val:NNReal)*D) a-Y ((j.val:NNReal)*D) a|}
  let B:=actualPalmScaledGridModulusEvent X T m (ε/3)
  let C:=actualPalmScaledGridModulusEvent Y T m (ε/3)
  apply le_trans (b:=μ (((⋃j:Fin m,A j)∪B)∪C)) _
    ((measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans (add_le_add_right (measure_iUnion_fintype_le μ A) _)) _))
  apply measure_mono
  intro a ha
  obtain ⟨t,ht,hbad⟩:=ha
  obtain ⟨j,u,hu,he⟩:=actualPalmScaledGridCover T hT m hm t ht
  let r:NNReal:=(j.val:NNReal)*D
  change t=r+u at he
  by_contra hn
  have ha':|X r a-Y r a|≤ε/3*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hn (Or.inl (Or.inl (mem_iUnion.mpr ⟨j,h⟩))))
  have hb':|X (r+u) a-X r a|≤ε/3*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hn (Or.inl (Or.inr ⟨j,u,hu,h⟩)))
  have hc':|Y (r+u) a-Y r a|≤ε/3*Real.sqrt (T:ℝ):=
    le_of_not_gt (fun h=>hn (Or.inr ⟨j,u,hu,h⟩))
  change ε*Real.sqrt (T:ℝ)< |X t a-Y t a| at hbad
  rw [he,show X (r+u) a-Y (r+u) a=(X (r+u) a-X r a)+(X r a-Y r a)-(Y (r+u) a-Y r a) by ring] at hbad
  have h1:=abs_sub_le ((X (r+u) a-X r a)+(X r a-Y r a)) 0 (Y (r+u) a-Y r a)
  simp only [sub_zero,zero_sub,abs_neg] at h1
  linarith [abs_add_le (X (r+u) a-X r a) (X r a-Y r a)]

#print axioms actualPalmScaledGridCover
#print axioms actualPalmScaledGridComparison
end
end ASEPTwoPin
