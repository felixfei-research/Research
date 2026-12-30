import ASEP1DLabFieldCutoffExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldRate (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (η:ℤ→Bool):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑u∈D,p i.val.1*q u i.val.1*labArrowGateReal η u i.val.1
def labFieldRateBound (S D:Finset ℤ) (p:ℤ→ℝ) (C:ℝ):ℝ:=
  (∑i:{z:Site//z∈embeddedSupport S},p i.val.1)*(D.card:ℝ)*C
theorem labArrowGateReal_if (η:ℤ→Bool) (u z:ℤ):
    labArrowGateReal η u z= if η u=true ∧ η (u+z)=false then 1 else 0:=by
  unfold labArrowGateReal labOccReal
  cases η u <;> cases η (u+z) <;> norm_num
theorem labFieldRateCutoff_reindex (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (K:ℕ):
    labFieldRateCutoff S p q a t K=labFieldRate S (Finset.Icc (tagPosition S a t-(K:ℤ)) (tagPosition S a t+(K:ℤ))) p q (actualLabOccupation S a t):=by
  unfold labFieldRateCutoff labFieldRate
  apply Finset.sum_congr rfl
  intro i hi
  let X:=tagPosition S a t
  have he(b:ℤ):labFieldWeight S q b i.val.1 a t*relativeArrowRateAt S p b i a t=
      p i.val.1*q (X+b) i.val.1*labArrowGateReal (actualLabOccupation S a t) (X+b) i.val.1:=by
    rw [relativeArrowRateAt_lab S hS p b i a t,labArrowGateReal_if]
    unfold labFieldWeight
    change q (X+b) i.val.1*(if actualLabOccupation S a t (X+b)=true∧actualLabOccupation S a t (X+b+i.val.1)=false then p i.val.1 else 0)=_
    split_ifs <;> ring
  simp_rw [he]
  apply Finset.sum_bij (fun b _=>X+b)
  · intro b hb
    rw [Finset.mem_Icc] at hb ⊢
    omega
  · intro b hb c hc h
    omega
  · intro u hu
    rw [Finset.mem_Icc] at hu
    refine ⟨u-X,?_,by omega⟩
    rw [Finset.mem_Icc];omega
  · intro b hb;rfl
theorem labFieldRate_inter (S D A:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (η:ℤ→Bool):
    labFieldRate S A p q η=labFieldRate S (A∩D) p q η:=by
  unfold labFieldRate
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro u hu hn
  have h:u∉D:=fun h=>hn (Finset.mem_inter.mpr ⟨hu,h⟩)
  rw [hq u h,mul_zero,zero_mul]
theorem labFieldRate_bound (S D A:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hB:∀u z,|q u z|≤C) (η:ℤ→Bool):
    |labFieldRate S A p q η|≤labFieldRateBound S D p C:=by
  rw [labFieldRate_inter S D A p q hq]
  unfold labFieldRate labFieldRateBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i:{z:Site//z∈embeddedSupport S},p i.val.1*(D.card:ℝ)*C:=by
      apply Finset.sum_le_sum
      intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈A∩D,p i.val.1*C:=by
          apply Finset.sum_le_sum
          intro u hu
          rw [abs_mul,abs_mul,abs_of_nonneg (hp i.val.1)]
          exact (mul_le_of_le_one_right (mul_nonneg (hp _) (abs_nonneg _)) (labArrowGateReal_bound η u i.val.1)).trans (mul_le_mul_of_nonneg_left (hB _ _) (hp _))
        _≤∑u∈D,p i.val.1*C:=Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _=>mul_nonneg (hp _) hC)
        _=_:=by simp [nsmul_eq_mul];ring
    _=_:=by rw [Finset.sum_mul,Finset.sum_mul]
theorem labFieldRateCutoff_eventually (S D:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    ∀ᶠK:ℕ in atTop,labFieldRateCutoff S p q a t K=labFieldRate S D p q (actualLabOccupation S a t):=by
  let X:=tagPosition S a t
  have H:∀u∈D,∀ᶠK:ℕ in atTop,u∈Finset.Icc (X-(K:ℤ)) (X+(K:ℤ)):=by
    intro u hu
    filter_upwards [eventually_ge_atTop (Int.natAbs (u-X))] with K hK
    have H:|u-X|≤(K:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast hK
    rw [Finset.mem_Icc]
    omega
  filter_upwards [(Finset.eventually_all _).mpr H] with K hK
  rw [labFieldRateCutoff_reindex S hS p q a t K,labFieldRate_inter S D _ p q hq,Finset.inter_eq_right.mpr hK]
#print axioms labArrowGateReal_if
#print axioms labFieldRateCutoff_reindex
#print axioms labFieldRate_inter
#print axioms labFieldRate_bound
#print axioms labFieldRateCutoff_eventually
end
end ASEP1D
