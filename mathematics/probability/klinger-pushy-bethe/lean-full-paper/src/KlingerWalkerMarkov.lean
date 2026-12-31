import KlingerWalkerVoltageHit
noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe

def walkShiftEvent (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (n : ℕ) (a : Address) : Set (ℕ→WalkerSeed b) :=
  {w | (fun j=>w (n+j))∈F (walkRun b W c n a w)}

theorem walkShiftEvent_zero (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (a : Address) : walkShiftEvent b W c F 0 a=F a := by
  ext w; simp [walkShiftEvent,walkRun]

theorem walkShiftEvent_succ (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (n : ℕ) (a : Address) :
    walkShiftEvent b W c F (n+1) a=
       {w | (fun j=>w (j+1))∈walkShiftEvent b W c F n (walkNext b W c a (w 0))} := by
  ext w
  simp only [walkShiftEvent,mem_setOf_eq,walkRun]
  rw [show (fun j=>w (n+1+j))=(fun j=>w (n+j+1)) by funext j; congr 1; omega]

theorem walkShiftEvent_measurable (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (hF:∀ a,MeasurableSet (F a)) (n : ℕ) (a : Address) :
    MeasurableSet (walkShiftEvent b W c F n a) := by
  induction n generalizing a with
  | zero => rw [walkShiftEvent_zero]; exact hF a
  | succ n ih =>
    rw [walkShiftEvent_succ]
    have he : {w : ℕ→WalkerSeed b | (fun j=>w (j+1))∈walkShiftEvent b W c F n (walkNext b W c a (w 0))} =
      ⋃ u : WalkerSeed b,((fun w=>w 0) ⁻¹' {u}) ∩ ((fun w j=>w (j+1)) ⁻¹'
        walkShiftEvent b W c F n (walkNext b W c a u)) := by ext w; simp
    rw [he]
    exact MeasurableSet.iUnion fun u=>((measurableSet_singleton u).preimage (measurable_pi_apply 0)).inter
      ((ih _).preimage (by fun_prop))

def walkShiftProb (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (n : ℕ) (a : Address) : ℝ :=
  (walkerLaw b (walkShiftEvent b W c F n a)).toReal

theorem walkShiftProb_succ (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F : Address→Set (ℕ→WalkerSeed b)) (hF:∀ a,MeasurableSet (F a)) (n : ℕ) (a : Address) :
    walkShiftProb b W c F (n+1) a=
      (∑ u : WalkerSeed b,walkShiftProb b W c F n (walkNext b W c a u))/((b+1).factorial:ℝ) := by
  unfold walkShiftProb
  nth_rw 1 [←walker_head_tail b]
  rw [Measure.map_apply genericCons_measurable (walkShiftEvent_measurable _ _ _ _ hF _ _)]
  let E (u : WalkerSeed b) : Set (WalkerSeed b×(ℕ→WalkerSeed b)) :=
    {u} ×ˢ walkShiftEvent b W c F n (walkNext b W c a u)
  have he : genericCons ⁻¹' walkShiftEvent b W c F (n+1) a=⋃ u,E u := by
    ext w; rcases w with ⟨u,v⟩; simp [E,walkShiftEvent_succ,genericCons]
  rw [he,measure_iUnion]
  · rw [tsum_fintype,ENNReal.toReal_sum]
    · simp_rw [E,Measure.prod_prod,walkerSeed_singleton,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
      rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm]
    · intro u _
      simp only [E,Measure.prod_prod,walkerSeed_singleton]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.factorial_ne_zero (b+1)))) (measure_ne_top _ _)
  · intro u v hne
    exact Set.disjoint_left.mpr (by rintro ⟨z,w⟩ hu hv; exact hne ((show z=u from hu.1).symm.trans (show z=v from hv.1)))
  · intro u; exact (measurableSet_singleton _).prod (walkShiftEvent_measurable _ _ _ _ hF _ _)

theorem walkShiftProb_compare (b : ℕ) (W : Set Address) (c : WalkConvention)
    (F G : Address→Set (ℕ→WalkerSeed b)) (hF:∀ a,MeasurableSet (F a)) (hG:∀ a,MeasurableSet (G a))
    (K : ℝ) (h:∀ a,K*(walkerLaw b (F a)).toReal≤(walkerLaw b (G a)).toReal) (n : ℕ) (a : Address) :
    K*walkShiftProb b W c F n a≤walkShiftProb b W c G n a := by
  induction n generalizing a with
  | zero => simpa [walkShiftProb,walkShiftEvent_zero] using h a
  | succ n ih =>
    rw [walkShiftProb_succ b W c F hF,walkShiftProb_succ b W c G hG,←mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _=>ih _) (by positivity)

#print axioms walkShiftProb_succ
#print axioms walkShiftProb_compare
end PushyBethe
