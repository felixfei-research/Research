import ASEPActualPalmRationalOneSidedLimits
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRationalLeftOscillationGrid (a:ActualPalmRealTimePath) (x:Site) (L t:ℝ) (hLt:L<t)
    (h:∀u:ℝ,u<t→∀b:Bool,∃q:ℚ,u<(q:ℝ)∧(q:ℝ)<t∧a ((q:ℝ),x)=b):
    ∀n:ℕ,∃q:Fin (n+1)→ℚ,StrictMono q∧(∀i,L<(q i:ℝ)∧(q i:ℝ)<t)∧
      (∀i:Fin n,a ((q i.castSucc:ℝ),x)≠a ((q i.succ:ℝ),x)):=by
  intro n
  induction n with
  | zero=>
    obtain ⟨q,hq,hU,hb⟩:=h L hLt false
    exact ⟨fun _=>q,by apply Fin.strictMono_iff_lt_succ.mpr;intro i;exact Fin.elim0 i,fun _=>⟨hq,hU⟩,fun i=>Fin.elim0 i⟩
  | succ n ih=>
    obtain ⟨q,hq,hB,hA⟩:=ih
    let b:=a ((q (Fin.last n):ℝ),x)
    obtain ⟨r,hqr,hr,hrb⟩:=h (q (Fin.last n):ℝ) (hB (Fin.last n)).2 (!b)
    let q':Fin (n+2)→ℚ:=Fin.snoc (α:=fun _=>ℚ) q r
    have hmono:StrictMono q':=by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      induction i using Fin.lastCases with
      | last=>
        unfold q'
        rw [Fin.snoc_castSucc]
        change q (Fin.last n)<Fin.snoc (α:=fun _=>ℚ) q r (Fin.last (n+1))
        rw [Fin.snoc_last]
        exact_mod_cast hqr
      | cast i=>
        unfold q'
        rw [Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.snoc_castSucc]
        exact hq (Fin.castSucc_lt_succ i)
    refine ⟨q',hmono,?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last=>simpa [q'] using ⟨(hB (Fin.last n)).1.trans hqr,hr⟩
      | cast i=>simpa [q'] using hB i
    · intro i
      induction i using Fin.lastCases with
      | last=>
        unfold q'
        rw [Fin.snoc_castSucc]
        change a ((q (Fin.last n):ℝ),x)≠a ((Fin.snoc (α:=fun _=>ℚ) q r (Fin.last (n+1)):ℝ),x)
        rw [Fin.snoc_last,hrb]
        change b≠(!b)
        cases b <;> decide
      | cast i=>
        unfold q'
        rw [Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.snoc_castSucc]
        exact hA i

theorem actualPalmRationalLeftEventuallyConst (a:ActualPalmRealTimePath) (x:Site) (t:ℝ)
    (hfinite:∀N:ℕ,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤):
    ∃u:ℝ,u<t∧∃b:Bool,∀q:ℚ,u<(q:ℝ)→(q:ℝ)<t→a ((q:ℝ),x)=b:=by
  by_contra h
  push_neg at h
  have hosc:∀u:ℝ,u<t→∀b:Bool,∃q:ℚ,u<(q:ℝ)∧(q:ℝ)<t∧a ((q:ℝ),x)=b:=by
    intro u hu b
    obtain ⟨q,hq,hqt,hb⟩:=h u hu (!b)
    exact ⟨q,hq,hqt,by cases b <;> simpa using hb⟩
  obtain ⟨N,hN⟩:=exists_nat_gt (|t|+1)
  have htN:t<(N:ℝ):=by linarith [le_abs_self t]
  have hNneg:-(N:ℝ)<t:=by linarith [neg_abs_le t]
  apply actualPalmNoUnboundedAlternatingGrid N x a (hfinite N)
  intro n
  obtain ⟨q,hq,hB,hA⟩:=actualPalmRationalLeftOscillationGrid a x (-(N:ℝ)) t hNneg hosc n
  exact ⟨q,hq,fun i=>⟨(hB i).1.le,(hB i).2.le.trans htN.le⟩,hA⟩

#print axioms actualPalmRationalLeftOscillationGrid
#print axioms actualPalmRationalLeftEventuallyConst
end
end ASEPTwoPin
