import ASEP1DLabFieldMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldCountQ (D:Finset ℤ) (u z:ℤ):ℝ:=if u∈D then 1 else 0
def labFieldCount (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  labFieldJumpTotal S D (labFieldCountQ D) a 0 t
def labFieldCountAdapted (S D:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  labFieldAdapted S (labFieldCountQ D) t a
theorem labFieldCountQ_support (D:Finset ℤ):∀u∉D,∀z,labFieldCountQ D u z=0:=by intro u hu z;unfold labFieldCountQ;rw [if_neg hu]
theorem labFieldCountQ_bound (D:Finset ℤ):∀u z,|labFieldCountQ D u z|≤1:=by intro u z;unfold labFieldCountQ;split_ifs <;> norm_num
theorem labFieldCount_eqCard (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (hf:(labFieldJumpTimes S D a t).Finite):
    labFieldCount S D a t=(hf.toFinset.card:ℝ):=by
  unfold labFieldCount labFieldJumpTotal
  rw [dif_pos hf]
  have h:∀v∈hf.toFinset,(if 0<v∧v≤t then labFieldAt S (labFieldCountQ D) a v else 0)=1:=by
    intro v hv
    obtain ⟨hv0,hvt,u,hu,z,hz⟩:=(Set.Finite.mem_toFinset hf).mp hv
    rw [if_pos ⟨hv0,hvt⟩,labFieldAt_legal S _ _ _ u z hz]
    simp [labFieldCountQ,hu]
  rw [Finset.sum_congr rfl h]
  simp
theorem labFieldCount_mono (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite):
    Monotone (labFieldCount S D a):=by
  intro s t hst
  rw [labFieldCount_eqCard S D a s (hf s),labFieldCount_eqCard S D a t (hf t)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hv0,hvs,hleg⟩:=(Set.Finite.mem_toFinset _).mp hv
  exact (Set.Finite.mem_toFinset _).mpr ⟨hv0,hvs.trans hst,hleg⟩
theorem labFieldCount_initial (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:(labFieldJumpTimes S D a 0).Finite):
    labFieldCount S D a 0=0:=by
  rw [labFieldCount_eqCard S D a 0 hf]
  have h: hf.toFinset=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have H:0<v∧v≤0:=⟨((Set.Finite.mem_toFinset _).mp hv).1,((Set.Finite.mem_toFinset _).mp hv).2.1⟩
    exact not_lt_of_ge H.2 H.1
  rw [h]
  simp
theorem labFieldCount_rate_nonneg (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (η:ℤ→Bool):
    0≤labFieldRate S D p (labFieldCountQ D) η:=by
  unfold labFieldRate
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro u hu
  rw [labFieldCountQ,if_pos hu,labArrowGateReal_if]
  split_ifs <;> simp [hp i.val.1]
theorem labFieldCount_adapted_exactAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,labFieldCountAdapted S D t a=labFieldCount S D a t:=
  labFieldAdapted_exactAE S D hS ρ hρ hρ1 p hp _ (labFieldCountQ_support D)
theorem labFieldCount_integrable (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):
    Integrable (fun a=>labFieldCount S D a t) (pathLaw S ρ hρ hρ1 p hp):=
  (labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos _ (labFieldCountQ_support D) 1 (by norm_num) (labFieldCountQ_bound D) 0 t (zero_le _) Set.univ MeasurableSet.univ).1
theorem labFieldCount_mean_bound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):
    (∫a,labFieldCount S D a t∂pathLaw S ρ hρ hρ1 p hp)≤labFieldRateBound S D p 1*(t:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=(labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos _ (labFieldCountQ_support D) 1 (by norm_num) (labFieldCountQ_bound D) 0 t (zero_le _) Set.univ MeasurableSet.univ).2
  rw [Measure.restrict_univ] at H
  unfold labFieldCount
  rw [H]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  have H':=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p (labFieldCountQ D) (actualLabOccupation S a v.toNNReal)) (C:=labFieldRateBound S D p 1*(t:ℝ)) (Eventually.of_forall fun a=>by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=labFieldRateBound S D p 1) (f:=fun v=>labFieldRate S D p (labFieldCountQ D) (actualLabOccupation S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp _ (labFieldCountQ_support D) 1 (by norm_num) (labFieldCountQ_bound D) _)
    simpa only [sub_zero,abs_of_nonneg (NNReal.coe_nonneg t)] using h)
  simpa only [measureReal_univ_eq_one,mul_one,NNReal.coe_zero] using H' 
#print axioms labFieldCountQ_support
#print axioms labFieldCountQ_bound
#print axioms labFieldCount_eqCard
#print axioms labFieldCount_mono
#print axioms labFieldCount_initial
#print axioms labFieldCount_rate_nonneg
#print axioms labFieldCount_adapted_exactAE
#print axioms labFieldCount_integrable
#print axioms labFieldCount_mean_bound
end
end ASEP1D
