import ASEP1DLabFieldMartingaleMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def markedPieceMartingale (E:Finset Site) (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ)
    (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath E):ℝ:=
  ∑i∈Finset.range n,(M i (labTimeClip (τ i) (τ (i+1)) t) a-M i (τ i) a)
theorem markedPieceMartingale_adapted (E:Finset Site) (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ)
    (hM:∀i t,@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast E t) (M i t))
    (τ:ℕ→NNReal) (n:ℕ) (t:NNReal):
    @StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast E t) (markedPieceMartingale E M τ n t):=by
  unfold markedPieceMartingale
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_sum
  intro i hi
  by_cases h:t≤τ i
  · have H:=labTimeClip_below (τ i) (τ (i+1)) t h
    simp_rw [H,sub_self]
    exact measurable_const
  · have ht:τ i≤t:=le_of_not_ge h
    have H:labTimeClip (τ i) (τ (i+1)) t≤t:=by unfold labTimeClip;exact max_le ht (min_le_left _ _)
    exact (((hM i _).mono (asepFiniteRangeMarkedNaturalPastMono E H)).sub ((hM i _).mono (asepFiniteRangeMarkedNaturalPastMono E ht))).measurable
theorem markedPieceMartingale_memLp2 (E:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath E))
    (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (hM:∀i t,MemLp (M i t) 2 μ)
    (τ:ℕ→NNReal) (n:ℕ) (t:NNReal):
    MemLp (markedPieceMartingale E M τ n t) 2 μ:=by
  unfold markedPieceMartingale
  apply memLp_finset_sum
  intro i hi
  exact (hM i _).sub (hM i _)
theorem markedPieceMartingale_natural (E:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath E)) [IsFiniteMeasure μ]
    (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (hM:∀i,asepFiniteRangeMarkedNaturalMartingaleProperty E μ (M i))
    (hL:∀i t,MemLp (M i t) 2 μ) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    asepFiniteRangeMarkedNaturalMartingaleProperty E μ (markedPieceMartingale E M τ n):=by
  have hI:∀t,Integrable (markedPieceMartingale E M τ n t) μ:=fun t=>(markedPieceMartingale_memLp2 E μ M hL τ n t).integrable (by norm_num)
  refine ⟨fun t=>markedPieceMartingale_adapted E M (fun i=>(hM i).1) τ n t,hI,?_⟩
  intro s t hst B hB
  let c:=fun i v=>labTimeClip (τ i) (τ (i+1)) v
  have hN(i:ℕ):c i s≤c i t:=by unfold c labTimeClip;gcongr
  have hJ(i:ℕ):Integrable (fun a=>M i (c i t) a-M i (τ i) a) μ:=((hM i).2.1 _).sub ((hM i).2.1 _)
  have hK(i:ℕ):Integrable (fun a=>M i (c i s) a-M i (τ i) a) μ:=((hM i).2.1 _).sub ((hM i).2.1 _)
  change (∫a in B,∑i∈Finset.range n,(M i (c i t) a-M i (τ i) a)∂μ)=∫a in B,∑i∈Finset.range n,(M i (c i s) a-M i (τ i) a)∂μ
  rw [integral_finset_sum _ (fun i _=>(hJ i).integrableOn),integral_finset_sum _ (fun i _=>(hK i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hts:τ (i+1)≤s
  · have Hs:c i s=τ (i+1):=labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) hts
    have Ht:c i t=τ (i+1):=labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) (hts.trans hst)
    rw [Hs,Ht]
  · have hsc:s≤c i s:=by unfold c labTimeClip;rw [min_eq_left (le_of_not_ge hts)];exact le_max_right _ _
    have hB':@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast E (c i s)) B:=asepFiniteRangeMarkedNaturalPastMono E hsc B hB
    rw [integral_sub ((hM i).2.1 _).integrableOn ((hM i).2.1 _).integrableOn,
        integral_sub ((hM i).2.1 _).integrableOn ((hM i).2.1 _).integrableOn,
        (hM i).2.2 _ _ (hN i) B hB']
theorem markedPieceMartingale_terminalEnergy (E:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath E)) [IsFiniteMeasure μ]
    (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (hM:∀i,asepFiniteRangeMarkedNaturalMartingaleProperty E μ (M i))
    (hL:∀i t,MemLp (M i t) 2 μ) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    (∫a,(markedPieceMartingale E M τ n (τ n) a)^2∂μ)=∑i∈Finset.range n,∫a,(M i (τ (i+1)) a-M i (τ i) a)^2∂μ:=by
  let X:=fun i a=>M i (τ (i+1)) a-M i (τ i) a
  have hLp(i:ℕ):MemLp (X i) 2 μ:=(hL i _).sub (hL i _)
  have hcross(i j:ℕ)(hij:i<j)(hj:j<n):(∫a,X i a*X j a∂μ)=0:=by
    have hXi:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast E (τ j)) (X i):=
      ((hM i).1 _).mono (asepFiniteRangeMarkedNaturalPastMono E (hτ (by omega:i+1≤j))) |>.sub (((hM i).1 _).mono (asepFiniteRangeMarkedNaturalPastMono E (hτ hij.le)))
    have hZero:∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast E (τ j)) B→∫a in B,X j a∂μ=0:=by
      intro B hB
      unfold X
      rw [integral_sub ((hM j).2.1 _).integrableOn ((hM j).2.1 _).integrableOn,(hM j).2.2 _ _ (hτ (Nat.le_succ _)) B hB,sub_self]
    exact actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE E _) μ (X j) ((hLp j).integrable (by norm_num)) hZero (X i) hXi ((hLp i).integrable_mul (hLp j))
  have he(a:ASEPFiniteRangeMarkedRealTimePath E):markedPieceMartingale E M τ n (τ n) a=∑i∈Finset.range n,X i a:=by
    unfold markedPieceMartingale X
    apply Finset.sum_congr rfl
    intro i hi
    rw [labTimeClip_above _ _ _ (hτ (Nat.le_succ _)) (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))]
  simp_rw [he]
  exact orthogonalFiniteSum_square μ n X hLp hcross
#print axioms markedPieceMartingale_adapted
#print axioms markedPieceMartingale_memLp2
#print axioms markedPieceMartingale_natural
#print axioms markedPieceMartingale_terminalEnergy
end
end ASEP1D
