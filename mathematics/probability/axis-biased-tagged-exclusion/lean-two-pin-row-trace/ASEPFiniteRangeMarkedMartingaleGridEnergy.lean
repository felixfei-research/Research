import ASEPFiniteRangeMarkedCylinderJumpBound
import ASEPActualPalmMarkedMartingaleGridEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedMartingaleIncrementSquare (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M)
    (hL:∀t,MemLp (M t) 2 μ) (s t:NNReal) (hst:s≤t):
    (∫a,(M t a-M s a)^2 ∂μ)=(∫a,(M t a)^2 ∂μ)-(∫a,(M s a)^2 ∂μ):=by
  have hN:Integrable (fun a=>M t a-M s a) μ:=(hM.2.1 t).sub (hM.2.1 s)
  have hZero:∀S:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) S→
      (∫a in S,M t a-M s a ∂μ)=0:=by
    intro S hS
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst S hS,sub_self]
  have hCross:=actualPalmIntegrablePastMultiplierZero ((asepFiniteRangeMarkedNaturalPastLE D) s) μ _ hN hZero (M s) (hM.1 s) ((hL s).integrable_mul ((hL t).sub (hL s)))
  have hs:Integrable (fun a=>(M s a)^2) μ:=(memLp_two_iff_integrable_sq (hL s).aestronglyMeasurable).mp (hL s)
  have ht:Integrable (fun a=>(M t a)^2) μ:=(memLp_two_iff_integrable_sq (hL t).aestronglyMeasurable).mp (hL t)
  have hD:Integrable (fun a=>(M t a-M s a)^2) μ:=(memLp_two_iff_integrable_sq ((hL t).sub (hL s)).aestronglyMeasurable).mp ((hL t).sub (hL s))
  have hC:Integrable (fun a=>M s a*(M t a-M s a)) μ:=(hL s).integrable_mul ((hL t).sub (hL s))
  have H:(∫a,(M t a)^2 ∂μ)=(∫a,(M s a)^2 ∂μ)+(∫a,(M t a-M s a)^2 ∂μ):=by
    calc
      _=∫a,(M s a)^2+(M t a-M s a)^2+2*(M s a*(M t a-M s a)) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by ring)
      _=_:=by
        have hSD:Integrable (fun a=>(M s a)^2+(M t a-M s a)^2) μ:=hs.add hD
        rw [integral_add hSD (hC.const_mul 2),integral_add hs hD,integral_const_mul,hCross,mul_zero,add_zero]
  linarith

theorem asepFiniteRangeMarkedMartingaleGridEnergy (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M)
    (hL:∀t,MemLp (M t) 2 μ) (q:ℕ→NNReal) (hq:Monotone q) (N:ℕ):
    (∫a,∑i∈Finset.range N,(M (q (i+1)) a-M (q i) a)^2 ∂μ)=
    (∫a,(M (q N) a)^2 ∂μ)-(∫a,(M (q 0) a)^2 ∂μ):=by
  have hD (i:ℕ):Integrable (fun a=>(M (q (i+1)) a-M (q i) a)^2) μ:=
    (memLp_two_iff_integrable_sq ((hL _).sub (hL _)).aestronglyMeasurable).mp ((hL _).sub (hL _))
  rw [integral_finset_sum _ (fun i _=>hD i)]
  simp_rw [asepFiniteRangeMarkedMartingaleIncrementSquare D μ M hM hL _ _ (hq (Nat.le_succ _))]
  induction N with
  | zero=>simp
  | succ N ih=>rw [Finset.sum_range_succ,ih];ring

#print axioms asepFiniteRangeMarkedMartingaleIncrementSquare
#print axioms asepFiniteRangeMarkedMartingaleGridEnergy
end
end ASEPTwoPin
