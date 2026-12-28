import ASEPActualConveyorTelescope
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

abbrev InitialMove := Finset Site×ℤ
abbrev ActiveMove := ℤ×Finset Site

def initialMoves (n:ℕ) : Set InitialMove := {p|p.1.card=n ∧ p.2∈conveyorIndices p.1}

def activeMoves (n:ℕ) : Set ActiveMove := {p|p.2.card=n ∧ conveyorSite p.1∈p.2 ∧ conveyorSite (p.1+1)∉p.2}

def toActiveMove (n:ℕ) (p:initialMoves n) : activeMoves n :=
  ⟨(p.1.2,cloudCut p.1.2 p.1.1),⟨(cloudCut_card _ _).trans p.2.1,
    (cloudCut_active _ _).mpr ((conveyorIndices_mem _ _).mp p.2.2),cloudCut_missing _ _⟩⟩

def fromActiveMove (n:ℕ) (p:activeMoves n) : initialMoves n := by
  let B:=cloudUndo p.1.1 p.1.2
  have hcut:cloudCut p.1.1 B=p.1.2:=cloudCut_undo _ _ p.2.2.2
  have hc:=cloudCut_card p.1.1 B
  rw [hcut] at hc
  have hm:conveyorSite p.1.1∈cloudCut p.1.1 B:=by rw [hcut];exact p.2.2.1
  exact ⟨(B,p.1.1),⟨hc.symm.trans p.2.1,(conveyorIndices_mem B p.1.1).mpr ((cloudCut_active _ _).mp hm)⟩⟩

def actualCloudEdgeEquiv (n:ℕ) : initialMoves n≃activeMoves n where
  toFun:=toActiveMove n
  invFun:=fromActiveMove n
  left_inv:=by intro p;apply Subtype.ext;exact Prod.ext (cloudUndo_cut _ _) rfl
  right_inv:=by intro p;apply Subtype.ext;exact Prod.ext rfl (cloudCut_undo _ _ p.2.2.2)

def cutMoveEnergy (n:ℕ) (f:Finset Site→ℂ) (p:InitialMove) : ℝ≥0∞ :=
  if p.1.card=n ∧ p.2∈conveyorIndices p.1 then ENNReal.ofReal (‖cutDiff f p.1 p.2‖^2) else 0

def activeMoveEnergy (n:ℕ) (f:Finset Site→ℂ) (p:ActiveMove) : ℝ≥0∞ :=
  if p.2.card=n ∧ conveyorSite p.1∈p.2 ∧ conveyorSite (p.1+1)∉p.2 then
    ENNReal.ofReal (‖f (swapSet (conveyorSite p.1) (conveyorSite (p.1+1)) p.2)-f p.2‖^2) else 0

def conveyorActiveEnergy (n:ℕ) (f:Finset Site→ℂ) : ℝ≥0∞ := ∑' p, activeMoveEnergy n f p

theorem exactCloudEdgeEnergy (n:ℕ) (f:Finset Site→ℂ) :
    (∑' p,cutMoveEnergy n f p)=conveyorActiveEnergy n f := by
  classical
  have hS:Function.support (cutMoveEnergy n f)⊆initialMoves n:=by
    intro p hp;by_contra hh
    have hh' : ¬(p.1.card=n ∧ p.2∈conveyorIndices p.1):=hh
    exact hp (by rw [cutMoveEnergy,if_neg hh'])
  have hT:Function.support (activeMoveEnergy n f)⊆activeMoves n:=by
    intro p hp;by_contra hh
    have hh' : ¬(p.2.card=n ∧ conveyorSite p.1∈p.2 ∧ conveyorSite (p.1+1)∉p.2):=hh
    exact hp (by rw [activeMoveEnergy,if_neg hh'])
  unfold conveyorActiveEnergy
  rw [←tsum_subtype_eq_of_support_subset hS,←tsum_subtype_eq_of_support_subset hT]
  trans (∑' p:initialMoves n,activeMoveEnergy n f (actualCloudEdgeEquiv n p).1)
  · apply tsum_congr;intro p
    have h₁:p.1.1.card=n ∧ p.1.2∈conveyorIndices p.1.1:=p.2
    have h₂:(actualCloudEdgeEquiv n p).1.2.card=n ∧ conveyorSite (actualCloudEdgeEquiv n p).1.1∈(actualCloudEdgeEquiv n p).1.2 ∧ conveyorSite ((actualCloudEdgeEquiv n p).1.1+1)∉(actualCloudEdgeEquiv n p).1.2:=(actualCloudEdgeEquiv n p).2
    rw [cutMoveEnergy,if_pos h₁,activeMoveEnergy,if_pos h₂]
    change ENNReal.ofReal (‖cutDiff f p.1.1 p.1.2‖^2)=ENNReal.ofReal (‖f (swapSet (conveyorSite p.1.2) (conveyorSite (p.1.2+1)) (cloudCut p.1.2 p.1.1))-f (cloudCut p.1.2 p.1.1)‖^2)
    rw [cutDiff,cloudCut_step]
  · exact Equiv.tsum_eq (actualCloudEdgeEquiv n) (fun p=>activeMoveEnergy n f p.1)

def shiftNormSq (n:ℕ) (f:Finset Site→ℂ) : ℝ≥0∞ :=
  ∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖f (successorCloud B)-f B‖^2) else 0

theorem actualConveyorShiftEnergy (n:ℕ) (f:Finset Site→ℂ) :
    shiftNormSq n f≤(n:ℝ≥0∞)*conveyorActiveEnergy n f := by
  classical
  unfold shiftNormSq
  rw [←exactCloudEdgeEnergy,ENNReal.tsum_prod (f:=fun (B:Finset Site) (x:ℤ)=>cutMoveEnergy n f (B,x)),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro B
  by_cases hc:B.card=n
  · rw [if_pos hc]
    have hp:=ENNReal.ofReal_le_ofReal (actualCloudShiftBound n f B hc)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at hp
    apply hp.trans
    gcongr
    rw [tsum_eq_sum (s:=conveyorIndices B) (fun x hx=>by simp [cutMoveEnergy,hc,hx])]
    apply Finset.sum_le_sum;intro x hx; simp [cutMoveEnergy,hc,hx]
  · rw [if_neg hc];exact zero_le _

#print axioms exactCloudEdgeEnergy
#print axioms actualConveyorShiftEnergy
end
end ASEPTwoPin
