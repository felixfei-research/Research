import ASEP1DPalmInfiniteParticles
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def vacancyEvent (S:Finset ℤ):Set (ℤ→Bool):={η|∀x∈S,η x=false}
theorem vacancyEvent_measurable (S:Finset ℤ):MeasurableSet (vacancyEvent S):=by
  have h:vacancyEvent S=finiteRestriction S ⁻¹' {fun _=>false}:=by
    ext η
    simp only [vacancyEvent,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h;funext x;exact h x x.2
    · intro h x hx;exact congrFun h ⟨x,hx⟩
  rw [h]
  exact (finiteRestriction_measurable S) (measurableSet_singleton _)
theorem rightBlock_succ (k:ℤ) (n:ℕ):rightBlock k (n+1)=insert (k+(n:ℤ)) (rightBlock k n):=by
  unfold rightBlock
  rw [Finset.range_succ,Finset.map_insert]
  rfl
def firstRightGapEvent (n:ℕ):Set (ℤ→Bool):={η| (∀x∈rightBlock 0 n,η x=false) ∧ η (n:ℤ)=true}
theorem firstRightGapEvent_diff (n:ℕ):
    firstRightGapEvent n=vacancyEvent (rightBlock 0 n)\vacancyEvent (rightBlock 0 (n+1)):=by
  rw [rightBlock_succ]
  ext η
  simp only [firstRightGapEvent,vacancyEvent,Set.mem_setOf_eq,Set.mem_diff,Finset.mem_insert,zero_add]
  constructor
  · rintro ⟨h,hn⟩;refine ⟨h,?_⟩;intro hall
    have hh:=hall (n:ℤ) (Or.inl rfl);rw [hn] at hh;contradiction
  · rintro ⟨h,hn⟩;refine ⟨h,?_⟩
    cases he:η (n:ℤ)
    · exfalso;apply hn;intro x hx;rcases hx with rfl|hx
      · exact he
      · exact h x hx
    · rfl
theorem firstRightGapEvent_measurable (n:ℕ):MeasurableSet (firstRightGapEvent n):=by
  rw [firstRightGapEvent_diff];exact (vacancyEvent_measurable _).diff (vacancyEvent_measurable _)
theorem firstRightGap_geometric (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (n:ℕ):
    palmMeasure ρ hρ hρ1 (firstRightGapEvent n)=ENNReal.ofReal (ρ*(1-ρ)^n):=by
  letI:=palmMeasure_probability ρ hρ hρ1
  rw [firstRightGapEvent_diff]
  have hsub:vacancyEvent (rightBlock 0 (n+1))⊆vacancyEvent (rightBlock 0 n):=by
    rw [rightBlock_succ];intro η h x hx;exact h x (Finset.mem_insert_of_mem hx)
  rw [measure_diff hsub (vacancyEvent_measurable _).nullMeasurableSet (measure_ne_top _ _)]
  unfold vacancyEvent
  rw [finiteVacancyMass,finiteVacancyMass]
  simp only [rightBlock,Finset.card_map,Finset.card_range]
  rw [←ENNReal.ofReal_sub _ (pow_nonneg (by linarith:0≤1-ρ) _)]
  congr 1
  rw [pow_succ];ring
#print axioms vacancyEvent_measurable
#print axioms rightBlock_succ
#print axioms firstRightGapEvent_diff
#print axioms firstRightGapEvent_measurable
#print axioms firstRightGap_geometric
end
end ASEP1D
