import KlingerQueueHitEvent
import KlingerDynamicStep
import KlingerMachineRange

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Topology
namespace PushyBethe

theorem eventualHitProb_exact {D : ℕ} (hD : 2≤D) (p : ℝ≥0) (hp : p≤1) (C : ℕ) :
    eventualHitProb D C p hp=(leastVacancyRoot D p)^C := by
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  by_cases hs:1<(D:ℝ)*p
  · by_cases hr:p<1
    · exact le_antisymm (eventualHitProb_upper hD p hp C) (eventualHitProb_super_lower hD p hp hr hs C)
    · have he : p=1 := le_antisymm hp (le_of_not_gt hr)
      subst p
      have hu : leastVacancyRoot D (1:ℝ)=0 := by
        have h := vacancy_least_root_actual hD (show (1:ℝ)∈Icc 0 1 from ⟨by norm_num,le_rfl⟩)
        apply le_antisymm _ h.1.1.1
        exact h.2 ⟨⟨le_rfl,by norm_num⟩,by simp [zero_pow (by omega : D≠0)]⟩
      rw [NNReal.coe_one,hu]
      by_cases hC:C=0
      · simp [hC,eventualHitProb_zero]
      · exact le_antisymm (by simpa [hu,zero_pow hC] using eventualHitProb_upper hD 1 hp C)
          (by simpa [zero_pow hC] using (eventualHitProb_bounds D C 1 hp).1)
  · have he := eventualHitProb_subcritical hD p hp (le_of_not_gt hs) C
    have hu : leastVacancyRoot D p=1 := le_antisymm (vacancy_least_root_actual hD hp').1.1.2
      (le_of_not_gt (fun h=>hs ((vacancy_least_root_below_one_iff hD hp').mp h)))
    simp [he,hu]

variable {b k : ℕ}

def physicalFiniteTree (hb : 0<b) (r : LocalRoute b k) : Set (Address ⊕ ℕ→Bool) :=
  {ω | (actualWalkable hb r.toPolicy ω).Finite}

theorem finite_tree_stop_iff (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    ω∈physicalFiniteTree hb r ↔ ∃ m,ω∈physicalSearchStop hb r.toPolicy m := by
  constructor
  · intro h
    have he : ∃ n,(physicalSearchRun hb r.toPolicy ω n).tokens=∅ := by
      by_contra! hn
      exact actualWalkable_infinite_no_stop hb r.toPolicy ω
        (fun n=>Finset.nonempty_iff_ne_empty.mpr (hn n)) h
    let m := Nat.find he
    refine ⟨m,Nat.find_spec he,?_⟩
    intro j hj
    exact Finset.nonempty_iff_ne_empty.mpr (Nat.find_min he hj)
  · rintro ⟨m,hm⟩
    rw [physicalFiniteTree,mem_setOf_eq,actualWalkable_finite_on_stop hb r.toPolicy ω m hm.1]
    exact Finset.finite_toSet _

theorem physicalFiniteTree_stream (hb : 0<b) (r : LocalRoute b k) :
    physicalFiniteTree hb r = (exposureStream (VacancyMachine.machineExposure hb r.toPolicy)) ⁻¹'
      queueEventuallyHits (b^(k+1)) (VacancyMachine.initialCount b k) := by
  ext ω
  rw [finite_tree_stop_iff,mem_preimage,queueEventuallyHits_first,mem_iUnion]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨VacancyMachine.initialCount b k+b^(k+1)*m,?_⟩
    rw [←VacancyMachine.machine_first_stop_eq hb r.toPolicy]
    exact (physicalSearchStop_iff hb r.toPolicy m ω).mp hm
  · rintro ⟨N,hN⟩
    rw [←VacancyMachine.machine_first_stop_eq hb r.toPolicy] at hN
    obtain ⟨S,_,_,he⟩ := VacancyMachine.firstStop_terminal_count hb r.toPolicy _ N hN
    rw [he] at hN
    exact ⟨_,(physicalSearchStop_iff hb r.toPolicy S.geo.visited.card ω).mpr hN⟩

theorem actual_finite_tree_probability (hb : 2≤b) (r : LocalRoute b k)
    (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw (Address ⊕ ℕ) p hp (physicalFiniteTree (by omega) r)).toReal =
      (leastVacancyRoot (b^(k+1)) p)^(VacancyMachine.initialCount b k) := by
  have hD : 2≤b^(k+1) := by
    calc
      2≤b := hb
      _≤b^(k+1) := by
        exact Nat.le_pow (by omega)
  have hmeas : MeasurableSet (queueEventuallyHits (b^(k+1)) (VacancyMachine.initialCount b k)) :=
    MeasurableSet.iUnion (fun n=>queueHit_measurable _ _ _)
  rw [physicalFiniteTree_stream,←Measure.map_apply (exposureStream_measurable _) hmeas,exposureStream_iid,
    queueEventuallyHits_probability,eventualHitProb_exact hD]

#print axioms eventualHitProb_exact
#print axioms finite_tree_stop_iff
#print axioms actual_finite_tree_probability
end PushyBethe
