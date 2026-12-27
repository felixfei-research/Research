import ScottNormalizedIonicCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L₀" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "L₁" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 2100000

/-- Every actual normalized antisymmetric ionic domain vector admits an
actual normalized antisymmetric one-more-electron trial with arbitrarily
small excess energy. The extra electron is sent beyond a compact support
with arbitrarily small true kinetic energy and interelectron repulsion. -/
theorem actual_ionic_escape_trial (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (u:(molecularHamiltonian (s:=s) idx R Z).domain)(hu:(u:L₀)∈fermionicSector idx)(hn:‖(u:L₀)‖=1)
    (ε:ℝ)(hε:0<ε):
    let A:=molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z
    ∃ q:A.domain,(q:L₁)∈fermionicSector (tagProductIndex e idx) ∧ ‖(q:L₁)‖=1 ∧
      (⟪(q:L₁),A q⟫_ℂ).re < (⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re+ε:=by
  intro A
  obtain ⟨φ,hφ,hs,hanti,hφN,hE⟩:=normalized_fermionic_compact_trial idx R Z u hu hn (ε/3) (by positivity)
  obtain ⟨D,hD⟩:∃ D,tsupport φ⊆closedBall 0 D:=hs.isBounded.subset_closedBall 0
  let Q:ℝ:=(n:ℝ)*3/ε+1
  have hQ:0<Q:=by dsimp [Q];positivity
  have hq:(n:ℝ)/Q<ε/3:=by
    rw [div_lt_iff₀ hQ]
    have h:(ε/3)*Q=(n:ℝ)+ε/3:=by dsimp [Q];field_simp [hε.ne']
    rw [h]
    linarith
  obtain ⟨f,hf,hfs,hfN,hfE,hfar⟩:=exists_escaping_orbital (D+Q) (ε/3) (by positivity)
  change ‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfs‖=1 at hfN
  change freeExpectation f ((contDiff_infty.mp hf) 2) hfs<ε/3 at hfE
  obtain ⟨q,hqa,hqn,hqe⟩:=actual_ionic_wedge_upper e idx R Z hZ t φ hφ hs hanti f hf hfs D Q hQ hD hfar hφN hfN
  refine ⟨q,hqa,hqn,?_⟩
  change (⟪(q:L₁),A q⟫_ℂ).re≤_ at hqe
  linarith

/-- A lower bound of the actual normalized neutral fermionic molecular
Rayleigh energies is also a lower bound of every normalized ionic
Rayleigh energy. No orbital-escape or ionic comparison is assumed. -/
theorem actual_ionic_normalized_lower (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx)→‖(q:L₁)‖=1→
      E≤(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(molecularHamiltonian (s:=s) idx R Z).domain)(hu:(u:L₀)∈fermionicSector idx)(hn:‖(u:L₀)‖=1):
    E≤(⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re:=by
  by_contra! h
  obtain ⟨q,hqa,hqn,hqe⟩:=actual_ionic_escape_trial e idx R Z hZ t u hu hn
    (E-(⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re) (sub_pos.mpr h)
  have hh:=hE q hqa hqn
  linarith

end
end ScottKinetic
#print axioms ScottKinetic.actual_ionic_escape_trial
#print axioms ScottKinetic.actual_ionic_normalized_lower
