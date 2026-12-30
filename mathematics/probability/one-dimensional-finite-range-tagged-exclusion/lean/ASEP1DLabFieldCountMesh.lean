import ASEP1DLabFieldCountConditional
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labFieldCountNat (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℕ:=
  if h:(labFieldJumpTimes S D a t).Finite then h.toFinset.card else 0
theorem labFieldCountNat_eq (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (hf:(labFieldJumpTimes S D a t).Finite):
    (labFieldCountNat S D a t:ℝ)=labFieldCount S D a t:=by
  unfold labFieldCountNat
  rw [dif_pos hf,labFieldCount_eqCard S D a t hf]
theorem labFieldCountNat_mono (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite):
    Monotone (labFieldCountNat S D a):=by
  intro s t hst
  have H:=labFieldCount_mono S D a hf hst
  rw [←labFieldCountNat_eq S D a s (hf s),←labFieldCountNat_eq S D a t (hf t)] at H
  exact_mod_cast H
theorem labFieldCountNat_smallStep (S D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite)
    (T:NNReal):
    ∃δ:ℝ,0<δ∧∀s t:NNReal,s≤t→t≤T→(t:ℝ)-(s:ℝ)<δ→labFieldCountNat S D a t≤labFieldCountNat S D a s+1:=by
  let J:=(hf T).toFinset
  obtain ⟨δ,hδ,hgap⟩:=finiteJumpSet_minGap J
  refine ⟨δ,hδ,?_⟩
  intro s t hst ht hwidth
  let A:=(hf s).toFinset
  let B:=(hf t).toFinset
  have hsub:A⊆B:=by
    intro v hv
    obtain ⟨h0,hs,hleg⟩:=(Set.Finite.mem_toFinset (hf s)).mp hv
    exact (Set.Finite.mem_toFinset (hf t)).mpr ⟨h0,hs.trans hst,hleg⟩
  have hJ:B⊆J:=by
    intro v hv
    obtain ⟨h0,htv,hleg⟩:=(Set.Finite.mem_toFinset (hf t)).mp hv
    exact (Set.Finite.mem_toFinset (hf T)).mpr ⟨h0,htv.trans ht,hleg⟩
  have htime:∀v∈B\A,s<v∧v≤t:=by
    intro v hv
    obtain ⟨hvB,hvA⟩:=Finset.mem_sdiff.mp hv
    obtain ⟨h0,htv,hleg⟩:=(Set.Finite.mem_toFinset (hf t)).mp hvB
    refine ⟨lt_of_not_ge fun H=>hvA ((Set.Finite.mem_toFinset (hf s)).mpr ⟨h0,H,hleg⟩),htv⟩
  have hcard:(B\A).card≤1:=by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra H
    rcases lt_or_gt_of_ne H with huv|hvu
    · have H':=hgap u (hJ (Finset.mem_sdiff.mp hu).1) v (hJ (Finset.mem_sdiff.mp hv).1) huv
      have hs: (s:ℝ)≤(u:ℝ):=NNReal.coe_le_coe.mpr (htime u hu).1.le
      have ht':(v:ℝ)≤(t:ℝ):=NNReal.coe_le_coe.mpr (htime v hv).2
      linarith
    · have H':=hgap v (hJ (Finset.mem_sdiff.mp hv).1) u (hJ (Finset.mem_sdiff.mp hu).1) hvu
      have hs: (s:ℝ)≤(v:ℝ):=NNReal.coe_le_coe.mpr (htime v hv).1.le
      have ht':(u:ℝ)≤(t:ℝ):=NNReal.coe_le_coe.mpr (htime u hu).2
      linarith
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  unfold labFieldCountNat
  rw [dif_pos (hf t),dif_pos (hf s)]
  have H:=Finset.card_le_card hsub
  change B.card≤A.card+1
  omega
def labCountClipMoment (K n:ℕ):ℝ:=∑j∈Finset.range n,(2*(min j K:ℝ)+1)
theorem labCountClipMoment_nonneg (K n:ℕ):0≤labCountClipMoment K n:=by
  unfold labCountClipMoment
  apply Finset.sum_nonneg
  intro j hj
  positivity
theorem labCountClipMoment_le (K n:ℕ):labCountClipMoment K n≤(2*(K:ℝ)+1)*n:=by
  unfold labCountClipMoment
  calc
    _≤∑j∈Finset.range n,(2*(K:ℝ)+1):=Finset.sum_le_sum fun j hj=>by
      have h:(min j K:ℝ)≤K:=min_le_right _ _
      linarith
    _=_:=by simp [nsmul_eq_mul];ring
theorem labCountClipMoment_eqSq (K n:ℕ) (h:n≤K):labCountClipMoment K n=(n:ℝ)^2:=by
  induction n with
  | zero=>simp [labCountClipMoment]
  | succ n ih=>
    have hn:n≤K:=by omega
    unfold labCountClipMoment at *
    rw [Finset.sum_range_succ,ih hn,min_eq_left (Nat.cast_le.mpr hn : (n:ℝ)≤(K:ℝ))]
    push_cast
    ring
theorem labCountClipMoment_diff (K n m:ℕ) (hnm:n≤m) (hm:m≤n+1):
    labCountClipMoment K m-labCountClipMoment K n=(2*(min n K:ℝ)+1)*((m:ℝ)-(n:ℝ)):=by
  have H:m=n∨m=n+1:=by omega
  rcases H with rfl|rfl
  · simp
  · unfold labCountClipMoment
    rw [Finset.sum_range_succ]
    push_cast
    ring
#print axioms labFieldCountNat_eq
#print axioms labFieldCountNat_mono
#print axioms labFieldCountNat_smallStep
#print axioms labCountClipMoment_nonneg
#print axioms labCountClipMoment_le
#print axioms labCountClipMoment_eqSq
#print axioms labCountClipMoment_diff
end
end ASEP1D
