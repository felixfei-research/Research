import ASEPActualConveyorEnergy
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def rowBond (x y:Site) : Prop := neighbor x y ∧ (x.2=(-1) ∨ x.2=0) ∧ (y.2=(-1) ∨ y.2=0)

def conveyorRowsEnergy (n:ℕ) (f:Finset Site→ℂ) : ℝ≥0∞ := by
  classical
  exact ∑' e:(Site×Site)×Finset Site, if rowBond e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (‖f e.2-f (swapSet e.1.1 e.1.2 e.2)‖^2) else 0

theorem conveyor_successor_rowBond (x:ℤ) : rowBond (conveyorSite x) (conveyorSite (x+1)) :=
  ⟨conveyorSite_neighbor x,(conveyorSite_on x).2,(conveyorSite_on (x+1)).2⟩

def activeToLatticeEdge (p:ActiveMove) : (Site×Site)×Finset Site := ((conveyorSite p.1,conveyorSite (p.1+1)),p.2)

theorem active_to_edge_inj : Function.Injective activeToLatticeEdge := by
  intro p q h;apply Prod.ext
  · exact conveyorSite_inj (congrArg (fun e: (Site×Site)×Finset Site=>e.1.1) h)
  · exact congrArg (fun e:(Site×Site)×Finset Site=>e.2) h

theorem conveyorActive_le_rows (n:ℕ) (f:Finset Site→ℂ) : conveyorActiveEnergy n f≤conveyorRowsEnergy n f := by
  classical
  unfold conveyorActiveEnergy conveyorRowsEnergy
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective active_to_edge_inj _)
  apply ENNReal.tsum_le_tsum;intro p
  unfold activeMoveEnergy
  by_cases hp:p.2.card=n ∧ conveyorSite p.1∈p.2 ∧ conveyorSite (p.1+1)∉p.2
  · have hr:rowBond (conveyorSite p.1) (conveyorSite (p.1+1)) := conveyor_successor_rowBond _
    rw [if_pos hp]
    change ENNReal.ofReal (‖f (swapSet (conveyorSite p.1) (conveyorSite (p.1+1)) p.2)-f p.2‖^2)≤ if rowBond (conveyorSite p.1) (conveyorSite (p.1+1)) ∧ p.2.card=n then _ else 0
    rw [if_pos ⟨hr,hp.1⟩,norm_sub_rev]; rfl
  · rw [if_neg hp];exact zero_le _

theorem rows_le_global_energy (n:ℕ) (f:Finset Site→ℂ) : conveyorRowsEnergy n f≤complexExchangeEnergy n f := by
  classical
  unfold conveyorRowsEnergy complexExchangeEnergy
  apply ENNReal.tsum_le_tsum;intro e
  split_ifs with h₁ h₂
  · rfl
  · exact (h₂ ⟨h₁.1.1,h₁.2⟩).elim
  · exact zero_le _
  · rfl

/-- Actual degree-linear conveyor shift estimate on the two affected rows. -/
theorem actualConveyorRowsShiftEnergy (n:ℕ) (f:Finset Site→ℂ) :
    shiftNormSq n f≤(n:ℝ≥0∞)*conveyorRowsEnergy n f :=
  (actualConveyorShiftEnergy n f).trans (mul_le_mul_left' (conveyorActive_le_rows n f) _)

#print axioms conveyor_successor_rowBond
#print axioms conveyorActive_le_rows
#print axioms actualConveyorRowsShiftEnergy
end
end ASEPTwoPin
