import KlingerMachinePotential

noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
namespace PushyBethe
namespace VacancyMachine
variable {b k : ℕ}

def initialCount (b k : ℕ) : ℕ := (b+1)*(∑ n∈Finset.range (k+1),b^n)

def fromStream (hb : 0<b) (p : RoutePolicy b k) (w : ℕ → Bool) : ℕ → VacancyMachine b k
  | 0 => start b k
  | n+1 => step hb p (fromStream hb p w n) (w n)

theorem fromStream_wellFormed (hb : 0<b) (p : RoutePolicy b k) (w : ℕ → Bool) (n : ℕ) :
    (fromStream hb p w n).wellFormed := by
  induction n with
  | zero => exact initial_wellFormed b k
  | succ n ih => exact step_wellFormed hb p _ _ ih

theorem fromStream_agreement (hb : 0<b) (p : RoutePolicy b k) (w : ℕ → Bool)
    (n : ℕ) (hn : ∀ j<n,0<streamQueueAt (b^(k+1)) (initialCount b k) w j) :
    ((fromStream hb p w n).potential:ℤ)=streamQueueAt (b^(k+1)) (initialCount b k) w n := by
  induction n with
  | zero => simp [fromStream,initial_potential,streamQueueAt_zero,initialCount]
  | succ n ih =>
    have hprev := ih (fun j hj=>hn j (by omega))
    have hpos := hn n (by omega)
    have hposI : (0:ℤ)<((fromStream hb p w n).potential:ℤ) := hprev.symm ▸ hpos
    have hp : 0<(fromStream hb p w n).potential := by exact_mod_cast hposI
    have hl := (live_iff_potential_pos _).mpr hp
    rw [fromStream,step_potential_live hb p _ _ (fromStream_wellFormed hb p w n) hl,
       streamQueueAt_succ, Nat.cast_add,Nat.cast_sub (by omega : 1≤(fromStream hb p w n).potential),hprev]
    cases h:w n <;> simp [vacancyNegInc,h] <;> ring

theorem fromStream_agreement_live (hb : 0<b) (p : RoutePolicy b k) (w : ℕ → Bool)
    (n : ℕ) (hn : ∀ j<n,(fromStream hb p w j).live) :
    ((fromStream hb p w n).potential:ℤ)=streamQueueAt (b^(k+1)) (initialCount b k) w n := by
  have hpos : ∀ i<n,0<streamQueueAt (b^(k+1)) (initialCount b k) w i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he := fromStream_agreement hb p w i (fun j hj=>ih j hj (by omega))
      rw [←he]
      exact_mod_cast (live_iff_potential_pos _).mp (hn i hi)
  exact fromStream_agreement hb p w n hpos

def machineFirstStop (hb : 0<b) (p : RoutePolicy b k) (N : ℕ) : Set (ℕ → Bool) :=
  {w | ¬(fromStream hb p w N).live ∧ ∀ j<N,(fromStream hb p w j).live}

theorem machine_first_stop_eq (hb : 0<b) (p : RoutePolicy b k) (N : ℕ) :
    machineFirstStop hb p N=streamFirstStop (b^(k+1)) (initialCount b k) N := by
  ext w
  constructor
  · intro h
    have he := fromStream_agreement_live hb p w N h.2
    have hp : (fromStream hb p w N).potential=0 := by
      by_contra hn
      exact h.1 ((live_iff_potential_pos _).mpr (Nat.pos_of_ne_zero hn))
    refine ⟨by rw [←he,hp]; simp,?_⟩
    intro j hj
    rw [←fromStream_agreement_live hb p w j (fun i hi=>h.2 i (by omega))]
    exact_mod_cast (live_iff_potential_pos _).mp (h.2 j hj)
  · intro h
    have he := fromStream_agreement hb p w N h.2
    refine ⟨?_,?_⟩
    · intro hl
      have hp := (live_iff_potential_pos _).mp hl
      rw [h.1] at he
      omega
    · intro j hj
      have he' := fromStream_agreement hb p w j (fun i hi=>h.2 i (by omega))
      apply (live_iff_potential_pos _).mpr
      have hh := h.2 j hj
      omega

theorem initialCount_pos (b k : ℕ) : 0 < initialCount b k := by
  unfold initialCount
  have hj : 1≤∑ n∈Finset.range (k+1),b^n := by
    calc
      1=b^0 := by simp
      _≤_ := Finset.single_le_sum (fun j hj=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  positivity

theorem machine_actual_first_stop_probability (hb : 0<b) (policy : RoutePolicy b k)
    (p : ℝ≥0) (hp : p≤1) (m : ℕ) :
    let D := b^(k+1)
    let C := initialCount b k
    (siteVacancyLaw (Address ⊕ ℕ) p hp
      ((exposureStream (machineExposure hb policy)) ⁻¹' machineFirstStop hb policy (C+D*m))).toReal =
       (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(C+(D-1)*m) := by
  dsimp
  rw [machine_first_stop_eq]
  exact adaptive_first_stop_probability _ (by positivity) (initialCount_pos _ _) p hp

end VacancyMachine

#print axioms VacancyMachine.fromStream_wellFormed
#print axioms VacancyMachine.fromStream_agreement
#print axioms VacancyMachine.machine_first_stop_eq
#print axioms VacancyMachine.machine_actual_first_stop_probability
end PushyBethe
