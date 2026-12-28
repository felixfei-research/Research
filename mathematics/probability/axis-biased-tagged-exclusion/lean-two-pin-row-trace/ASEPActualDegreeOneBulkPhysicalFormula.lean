import ASEPActualDegreeOneBulkPhysicalCoefficients
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkDirectedSupport (ρ:ℝ) (a b:Site) (hab:a≠b) (u:JointOrbitSeq):
    ∀B,¬B⊆({a,b}:Finset Site)→actualBulkDirectedMarkOperator ρ a b (actualDegreeOneCloudCoeff u) B=0:=by
  let H:=fun B=>actualCloudPermutation (Equiv.swap a b) (actualDegreeOneCloudCoeff u) B-actualDegreeOneCloudCoeff u B
  have hs:∀B,¬B⊆({a,b}:Finset Site)→H B=0:=by
    intro B hB
    have ha:B≠{a}:=by intro h;apply hB;simp [h]
    have hb:B≠{b}:=by intro h;apply hB;simp [h]
    simp [H,actualDegreeOneBulkDiff a b hab,ha,hb]
  have hv:=actualVacancyCylinderSupport ρ {a,b} b H hs
  have ho:=actualOccupiedCylinderSupport ρ (insert b {a,b}) a (actualVacancyBlock ρ b H) hv
  intro B hB
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock
  apply ho
  simpa [Finset.insert_comm] using hB

theorem actualDegreeOneBulkDirectedFormula (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (hab:a≠b) (u:JointOrbitSeq) (B:Finset Site):
    let d:=u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)
    let s:ℂ:=Real.sqrt (ρ*(1-ρ))
    actualBulkDirectedMarkOperator ρ a b (actualDegreeOneCloudCoeff u) B=
      if B=∅ then s*d else if B={a} then (1-(ρ:ℂ))*d else if B={b} then -(ρ:ℂ)*d else if B={a,b} then -s*d else 0:=by
  dsimp only
  obtain ⟨h0,ha,hb,hp⟩:=actualDegreeOneBulkDirectedEndpoints ρ hρ hρ1 a b hab u
  by_cases he:B=∅
  · subst B;simpa using h0
  by_cases hA:B={a}
  · subst B;simpa using ha
  by_cases hB:B={b}
  · subst B;simpa [Ne.symm hab] using hb
  by_cases hP:B={a,b}
  · subst B
    have h1:({a,b}:Finset Site)≠{a}:=by intro h;have ht:b∈({a}:Finset Site):=h ▸ (by simp:b∈({a,b}:Finset Site));exact hab (Finset.mem_singleton.mp ht).symm
    have h2:({a,b}:Finset Site)≠{b}:=by intro h;have ht:a∈({b}:Finset Site):=h ▸ (by simp:a∈({a,b}:Finset Site));exact hab (Finset.mem_singleton.mp ht)
    simpa [h1,h2] using hp
  have hsub:¬B⊆({a,b}:Finset Site):=by
    intro hs
    by_cases h1:a∈B <;> by_cases h2:b∈B
    · apply hP;apply Finset.Subset.antisymm hs;intro x hx;simp at hx;rcases hx with rfl|rfl <;> assumption
    · apply hA;ext x;constructor
      · intro hx;have hx':x=a∨x=b:=by simpa using hs hx
        rcases hx' with rfl|rfl
        · simp
        · exact False.elim (h2 hx)
      · intro hx;simpa [Finset.mem_singleton.mp hx] using h1
    · apply hB;ext x;constructor
      · intro hx;have hx':x=a∨x=b:=by simpa using hs hx
        rcases hx' with rfl|rfl
        · exact False.elim (h1 hx)
        · simp
      · intro hx;simpa [Finset.mem_singleton.mp hx] using h2
    · apply he;apply Finset.eq_empty_iff_forall_notMem.mpr;intro x hx
      have hx':x=a∨x=b:=by simpa using hs hx
      rcases hx' with rfl|rfl <;> contradiction
  simp [he,hA,hB,hP,actualDegreeOneBulkDirectedSupport ρ a b hab u B hsub]

#print axioms actualDegreeOneBulkDirectedSupport
#print axioms actualDegreeOneBulkDirectedFormula
end
end ASEPTwoPin
