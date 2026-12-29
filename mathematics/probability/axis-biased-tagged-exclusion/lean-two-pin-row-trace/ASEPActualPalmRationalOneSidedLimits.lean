import ASEPActualPalmAlternatingRationalVariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRationalOscillationGrid (a:ActualPalmRealTimePath) (x:Site) (t U:ℝ) (htU:t<U)
    (h:∀u:ℝ,t<u→∀b:Bool,∃q:ℚ,t<(q:ℝ)∧(q:ℝ)<u∧a ((q:ℝ),x)=b):
    ∀n:ℕ,∃q:Fin (n+1)→ℚ,StrictMono q∧(∀i,t<(q i:ℝ)∧(q i:ℝ)<U)∧
      (∀i:Fin n,a ((q i.castSucc:ℝ),x)≠a ((q i.succ:ℝ),x)):=by
  intro n
  induction n with
  | zero=>
    obtain ⟨q,hq,hU,hb⟩:=h U htU false
    exact ⟨fun _=>q,by apply Fin.strictMono_iff_lt_succ.mpr;intro i;exact Fin.elim0 i,fun _=>⟨hq,hU⟩,fun i=>Fin.elim0 i⟩
  | succ n ih=>
    obtain ⟨q,hq,hB,hA⟩:=ih
    let b:=a ((q 0:ℝ),x)
    obtain ⟨r,hr,hrq,hrb⟩:=h (q 0:ℝ) (hB 0).1 (!b)
    let q':Fin (n+2)→ℚ:=Fin.cons r q
    have hmono:StrictMono q':=by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      induction i using Fin.cases with
      | zero=>
        change r<q 0
        exact_mod_cast hrq
      | succ i=>
        change q i.castSucc<q i.succ
        exact hq (Fin.castSucc_lt_succ i)
    refine ⟨q',hmono,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero=>exact ⟨hr,hrq.trans (hB 0).2⟩
      | succ i=>exact hB i
    · intro i
      induction i using Fin.cases with
      | zero=>
        change a ((r:ℝ),x)≠a ((q 0:ℝ),x)
        rw [hrb]
        change (!b)≠b
        cases b <;> decide
      | succ i=>exact hA i

theorem actualPalmRationalRightEventuallyConst (a:ActualPalmRealTimePath) (x:Site) (t:ℝ)
    (hfinite:∀N:ℕ,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤):
    ∃u:ℝ,t<u∧∃b:Bool,∀q:ℚ,t<(q:ℝ)→(q:ℝ)<u→a ((q:ℝ),x)=b:=by
  by_contra h
  push_neg at h
  have hosc:∀u:ℝ,t<u→∀b:Bool,∃q:ℚ,t<(q:ℝ)∧(q:ℝ)<u∧a ((q:ℝ),x)=b:=by
    intro u hu b
    obtain ⟨q,hq,hqu,hb⟩:=h u hu (!b)
    exact ⟨q,hq,hqu,by cases b <;> simpa using hb⟩
  obtain ⟨N,hN⟩:=exists_nat_gt (|t|+1)
  have htN:t<(N:ℝ):=by linarith [le_abs_self t]
  have hNneg:-(N:ℝ)<t:=by linarith [neg_abs_le t]
  apply actualPalmNoUnboundedAlternatingGrid N x a (hfinite N)
  intro n
  obtain ⟨q,hq,hB,hA⟩:=actualPalmRationalOscillationGrid a x t N htN hosc n
  exact ⟨q,hq,fun i=>⟨hNneg.le.trans (hB i).1.le,(hB i).2.le⟩,hA⟩

#print axioms actualPalmRationalOscillationGrid
#print axioms actualPalmRationalRightEventuallyConst
end
end ASEPTwoPin
