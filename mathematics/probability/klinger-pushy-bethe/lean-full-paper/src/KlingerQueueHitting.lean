import KlingerStreamCons

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def queueHit (D : ℕ) : ℕ→ℕ→Set (ℕ→Bool)
  | 0,C => if C=0 then Set.univ else ∅
  | n+1,C => if C=0 then Set.univ else
      {w | (fun j=>w (j+1)) ∈ queueHit D n (C-1+if w 0 then D else 0)}

theorem queueHit_measurable (D n C : ℕ) : MeasurableSet (queueHit D n C) := by
  induction n generalizing C with
  | zero => simp [queueHit]; split_ifs <;> simp
  | succ n ih =>
    rw [queueHit]
    split_ifs with h
    · exact MeasurableSet.univ
    · have he : {w : ℕ→Bool | (fun j=>w (j+1))∈queueHit D n (C-1+if w 0 then D else 0)} =
        ((fun w : ℕ→Bool=>w 0) ⁻¹' {false} ∩ (fun w j=>w (j+1)) ⁻¹' queueHit D n (C-1)) ∪
        ((fun w : ℕ→Bool=>w 0) ⁻¹' {true} ∩ (fun w j=>w (j+1)) ⁻¹' queueHit D n (C-1+D)) := by
          ext w
          cases hw:w 0 <;> simp [hw]
      rw [he]
      have hhead : Measurable (fun w : ℕ→Bool=>w 0) := measurable_pi_apply _
      have htail : Measurable (fun (w : ℕ→Bool) j=>w (j+1)) := by fun_prop
      exact ((measurableSet_singleton _).preimage hhead |>.inter ((ih _).preimage htail)).union
        ((measurableSet_singleton _).preimage hhead |>.inter ((ih _).preimage htail))

theorem queueHit_mono_succ (D n C : ℕ) : queueHit D n C ⊆ queueHit D (n+1) C := by
  induction n generalizing C with
  | zero => by_cases h:C=0 <;> simp [queueHit,h]
  | succ n ih =>
    by_cases h:C=0
    · simp [queueHit,h]
    · intro w hw
      simp only [queueHit,if_neg h,mem_setOf_eq] at hw ⊢
      exact ih _ hw

def hitProb (D n C : ℕ) (p : ℝ≥0) (hp : p≤1) : ℝ :=
  (vacancyStreamLaw p hp (queueHit D n C)).toReal

theorem hitProb_zero (D C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    hitProb D 0 C p hp=if C=0 then 1 else 0 := by
  unfold hitProb queueHit
  split_ifs <;> simp

theorem hitProb_at_zero (D n : ℕ) (p : ℝ≥0) (hp : p≤1) : hitProb D n 0 p hp=1 := by
  cases n <;> simp [hitProb,queueHit]

theorem hitProb_succ (D n C : ℕ) (hC : 0<C) (p : ℝ≥0) (hp : p≤1) :
    hitProb D (n+1) C p hp=(1-(p:ℝ))*hitProb D n (C-1) p hp+
      (p:ℝ)*hitProb D n (C-1+D) p hp := by
  unfold hitProb
  nth_rw 1 [←stream_cons_law p hp]
  rw [Measure.map_apply streamCons_measurable (queueHit_measurable _ _ _)]
  have he : streamCons ⁻¹' queueHit D (n+1) C =
      ({false} ×ˢ queueHit D n (C-1)) ∪ ({true} ×ˢ queueHit D n (C-1+D)) := by
    ext q
    rcases q with ⟨bit,w⟩
    cases bit <;> simp [queueHit,hC.ne',streamCons]
  rw [he,measure_union]
  · repeat rw [Measure.prod_prod]
    simp only [vacancy_bernoulli_singleton,Bool.false_eq_true,if_false,if_true]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
    simp only [ENNReal.toReal_mul,ENNReal.coe_toReal,NNReal.coe_sub hp,NNReal.coe_one]
  · exact Set.disjoint_left.mpr (by rintro ⟨bit,w⟩ h1 h2; have h1':bit=false:=h1.1; have h2':bit=true:=h2.1; simp_all)
  · exact (measurableSet_singleton _).prod (queueHit_measurable _ _ _)

theorem hitProb_bounds (D n C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    hitProb D n C p hp∈Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  change (vacancyStreamLaw p hp (queueHit D n C)).toReal≤1
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) (show vacancyStreamLaw p hp (queueHit D n C)≤1 from prob_le_one)

theorem hitProb_mono_succ (D n C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    hitProb D n C p hp≤hitProb D (n+1) C p hp := by
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (queueHit_mono_succ _ _ _))

#print axioms queueHit_measurable
#print axioms hitProb_succ
#print axioms hitProb_mono_succ
end PushyBethe
