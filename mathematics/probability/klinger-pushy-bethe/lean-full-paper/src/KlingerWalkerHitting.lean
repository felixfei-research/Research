import KlingerGenericStream

noncomputable section
open Set MeasureTheory Filter Classical
open scoped BigOperators ENNReal Topology
namespace PushyBethe

instance walkerSeedNonempty (b : ℕ) : Nonempty (WalkerSeed b) := ⟨⟨0,Nat.factorial_pos _⟩⟩

def walkerLaw (b : ℕ) : Measure (ℕ→WalkerSeed b) :=
  Measure.infinitePi (fun _=>uniformFiniteLaw (WalkerSeed b))

instance walkerLaw_prob (b : ℕ) : IsProbabilityMeasure (walkerLaw b) := by unfold walkerLaw; infer_instance

theorem walker_head_tail (b : ℕ) :
    ((uniformFiniteLaw (WalkerSeed b)).prod (walkerLaw b)).map genericCons=walkerLaw b :=
  generic_cons_law _

theorem walkerSeed_singleton (b : ℕ) (u : WalkerSeed b) :
    uniformFiniteLaw (WalkerSeed b) {u}=(((b+1).factorial:ℕ):ℝ≥0∞)⁻¹ := by
  rw [uniformFiniteLaw_set]
  simp

def walkRun (b : ℕ) (W : Set Address) (c : WalkConvention) : ℕ→Address→(ℕ→WalkerSeed b)→Address
  | 0,x,_ => x
  | n+1,x,w => walkRun b W c n (walkNext b W c x (w 0)) (fun j=>w (j+1))

theorem walkRun_mem (b : ℕ) (W : Set Address) (c : WalkConvention) (n : ℕ) {x : Address}
    (hx:x∈W) (w : ℕ→WalkerSeed b) : walkRun b W c n x w∈W := by
  induction n generalizing x w with
  | zero => exact hx
  | succ n ih => exact ih (walkNext_valid b W c hx (w 0)) _

def hitBefore (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address) :
    ℕ→Address→Set (ℕ→WalkerSeed b)
  | 0,x => if x∈A then univ else ∅
  | n+1,x => if x∈A then univ else if x∈B then ∅ else
      {w | (fun j=>w (j+1))∈hitBefore b W c A B n (walkNext b W c x (w 0))}

theorem hitBefore_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (n : ℕ) (x : Address) : MeasurableSet (hitBefore b W c A B n x) := by
  induction n generalizing x with
  | zero => simp only [hitBefore]; split_ifs <;> simp
  | succ n ih =>
    simp only [hitBefore]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · have he : {w : ℕ→WalkerSeed b | (fun j=>w (j+1))∈hitBefore b W c A B n (walkNext b W c x (w 0))} =
          ⋃ u : WalkerSeed b, ((fun w=>w 0) ⁻¹' {u}) ∩ ((fun w j=>w (j+1)) ⁻¹'
            hitBefore b W c A B n (walkNext b W c x u)) := by ext w; simp
      rw [he]
      exact MeasurableSet.iUnion fun u=>((measurableSet_singleton u).preimage (measurable_pi_apply 0)).inter
        ((ih _).preimage (by fun_prop))

theorem hitBefore_mono_succ (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (n : ℕ) (x : Address) : hitBefore b W c A B n x⊆hitBefore b W c A B (n+1) x := by
  induction n generalizing x with
  | zero => by_cases h:x∈A <;> simp [hitBefore,h]
  | succ n ih =>
    by_cases ha:x∈A
    · simp [hitBefore,ha]
    · by_cases hb:x∈B
      · simp [hitBefore,ha,hb]
      · intro w hw
        simp only [hitBefore,if_neg ha,if_neg hb,mem_setOf_eq] at hw ⊢
        exact ih _ hw

def hitBeforeProb (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (n : ℕ) (x : Address) : ℝ := (walkerLaw b (hitBefore b W c A B n x)).toReal

theorem hitBeforeProb_succ (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (n : ℕ) (x : Address) (ha:x∉A) (hb:x∉B) :
    hitBeforeProb b W c A B (n+1) x =
      (∑ u : WalkerSeed b,hitBeforeProb b W c A B n (walkNext b W c x u))/((b+1).factorial:ℝ) := by
  unfold hitBeforeProb
  nth_rw 1 [←walker_head_tail b]
  rw [Measure.map_apply genericCons_measurable (hitBefore_measurable _ _ _ _ _ _ _)]
  let E (u : WalkerSeed b) : Set (WalkerSeed b×(ℕ→WalkerSeed b)) :=
    {u} ×ˢ hitBefore b W c A B n (walkNext b W c x u)
  have he : genericCons ⁻¹' hitBefore b W c A B (n+1) x=⋃ u,E u := by
    ext w; rcases w with ⟨u,v⟩; simp [E,hitBefore,ha,hb,genericCons]
  rw [he,measure_iUnion]
  · rw [tsum_fintype,ENNReal.toReal_sum]
    · simp_rw [E,Measure.prod_prod,walkerSeed_singleton,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
      rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm]
    · intro u _
      simp only [E,Measure.prod_prod,walkerSeed_singleton]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.factorial_ne_zero (b+1)))) (measure_ne_top _ _)
  · intro u v hne
    exact Set.disjoint_left.mpr (by rintro ⟨z,w⟩ hu hv; exact hne ((show z=u from hu.1).symm.trans (show z=v from hv.1)))
  · intro u; exact (measurableSet_singleton _).prod (hitBefore_measurable _ _ _ _ _ _ _)

def eventualHitBefore (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address) (x : Address) :
    Set (ℕ→WalkerSeed b) := ⋃ n,hitBefore b W c A B n x

def eventualHitBeforeProb (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (x : Address) : ℝ := (walkerLaw b (eventualHitBefore b W c A B x)).toReal

theorem hitBeforeProb_tendsto (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (x : Address) : Tendsto (fun n=>hitBeforeProb b W c A B n x) atTop
      (𝓝 (eventualHitBeforeProb b W c A B x)) := by
  have ht := tendsto_measure_iUnion_atTop (μ:=walkerLaw b)
    (monotone_nat_of_le_succ (fun n=>hitBefore_mono_succ b W c A B n x))
  exact (ENNReal.continuousAt_toReal (measure_ne_top (walkerLaw b) _)).tendsto.comp ht

theorem eventualHitBeforeProb_harmonic (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (x : Address) (ha:x∉A) (hb:x∉B) :
    eventualHitBeforeProb b W c A B x =
      (∑ u : WalkerSeed b,eventualHitBeforeProb b W c A B (walkNext b W c x u))/((b+1).factorial:ℝ) := by
  apply tendsto_nhds_unique ((hitBeforeProb_tendsto b W c A B x).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,hitBeforeProb_succ b W c A B _ x ha hb] using
    (tendsto_finset_sum Finset.univ (fun u _=>hitBeforeProb_tendsto b W c A B (walkNext b W c x u))).div_const ((b+1).factorial:ℝ)

#print axioms hitBeforeProb_succ
#print axioms eventualHitBeforeProb_harmonic
end PushyBethe
