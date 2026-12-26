import LondonActualIMSAssignment
import LondonActualUniformSpinfulNeutralDefectC6
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]

abbrev LondonAssignmentFiber (home:J→Option I)(k:Option I):= {i:J// home i=k}
abbrev LondonNeutralNuclei (home:J→Option I):={i:I//Fintype.card (LondonAssignmentFiber home (some i))=1}
abbrev LondonIonicNuclei (home:J→Option I):={i:I//Fintype.card (LondonAssignmentFiber home (some i))≠1}

def londonIsNeutralElectron (home:J→Option I)(j:J):Prop:=∃i:LondonNeutralNuclei home,home j=some i.1
instance (home:J→Option I):DecidablePred (londonIsNeutralElectron home):=fun j=>Classical.propDecidable _
abbrev LondonDefectElectrons (home:J→Option I):={j:J//¬londonIsNeutralElectron home j}

/-- The local one-electron fiber has one and only one actual electron. -/
def londonNeutralElectron (home:J→Option I)(i:LondonNeutralNuclei home):LondonAssignmentFiber home (some i.1):=
  Classical.choose (Fintype.card_eq_one_iff.mp i.2)
lemma london_neutral_electron_unique (home:J→Option I)(i:LondonNeutralNuclei home)(j:LondonAssignmentFiber home (some i.1)):
    j=londonNeutralElectron home i:=Classical.choose_spec (Fintype.card_eq_one_iff.mp i.2) j

def londonNeutralElectronEquiv (home:J→Option I):LondonNeutralNuclei home≃{j:J//londonIsNeutralElectron home j}:=
  Equiv.ofBijective (fun i=>⟨(londonNeutralElectron home i).1,⟨i,(londonNeutralElectron home i).2⟩⟩) (by
    constructor
    · intro i k h
      have H:=congrArg (fun j:{j:J//londonIsNeutralElectron home j}=>home j.1) h
      change home (londonNeutralElectron home i).1=home (londonNeutralElectron home k).1 at H
      rw [(londonNeutralElectron home i).2,(londonNeutralElectron home k).2] at H
      exact Subtype.ext (Option.some.inj H)
    · intro j
      obtain ⟨i,hi⟩:=j.2
      refine ⟨i,?_⟩
      apply Subtype.ext
      exact (congrArg Subtype.val (london_neutral_electron_unique home i ⟨j.1,hi⟩)).symm)

/-- Exact electron index reorganization of an arbitrary assignment:
its neutral labels are the singly occupied nuclei, spectators are
precisely all other electrons. -/
def londonNeutralAssignmentEquiv (home:J→Option I):(LondonNeutralNuclei home⊕LondonDefectElectrons home)≃J:=
  (Equiv.sumCongr (londonNeutralElectronEquiv home) (Equiv.refl _)).trans (Equiv.sumCompl (londonIsNeutralElectron home))

theorem actual_london_neutral_assignment_equiv (home:J→Option I):
    (∀i:LondonNeutralNuclei home,home (londonNeutralAssignmentEquiv home (Sum.inl i))=some i.1) ∧
    (∀j:LondonDefectElectrons home,londonNeutralAssignmentEquiv home (Sum.inr j)=j.1)∧
    Fintype.card (LondonNeutralNuclei home)+Fintype.card (LondonDefectElectrons home)=Fintype.card J:=by
  refine ⟨?_,?_,?_⟩
  · intro i
    change home (londonNeutralElectron home i).1=some i.1
    exact (londonNeutralElectron home i).2
  · intro j;rfl
  · rw [←Fintype.card_sum]
    exact Fintype.card_congr (londonNeutralAssignmentEquiv home)

/-- Each spectator electron has either an ionic home or the exterior.
A spectator cannot be assigned to a singly occupied nucleus. -/
def londonSpectatorHome (home:J→Option I)(j:LondonDefectElectrons home):Option (LondonIonicNuclei home):=
  match h:home j.1 with
  | none=>none
  | some i=>some ⟨i,by
      intro hi
      exact j.2 ⟨⟨i,hi⟩,h⟩⟩

lemma london_spectator_home_readout (home:J→Option I)(j:LondonDefectElectrons home):
    (londonSpectatorHome home j).map Subtype.val=home j.1:=by
  unfold londonSpectatorHome;split <;> simp_all

/-- Every electron in an ionic fiber survives as a spectator, and
there are no duplicated or lost ionic electrons. -/
def londonIonicAsSpectator (home:J→Option I)(i:LondonIonicNuclei home)
    (j:LondonAssignmentFiber home (some i.1)):LondonDefectElectrons home:=⟨j.1,by
  rintro ⟨k,hk⟩
  have he:some i.1=some k.1:=j.2.symm.trans hk
  have hk':k.1=i.1:=(Option.some.inj he).symm
  exact i.2 (hk' ▸ k.2)⟩

lemma london_ionic_as_spectator_home (home:J→Option I)(i:LondonIonicNuclei home)
    (j:LondonAssignmentFiber home (some i.1)):
    londonSpectatorHome home (londonIonicAsSpectator home i j)=some i:=by
  let k:=londonIonicAsSpectator home i j
  have H:=london_spectator_home_readout home k
  have hk:home k.1=some i.1:=j.2
  rw [hk] at H
  change londonSpectatorHome home k=some i
  cases h:londonSpectatorHome home k with
  | none=>rw [h] at H;simp at H
  | some v=>rw [h] at H;simp only [Option.map_some,Option.some.injEq] at H;exact congrArg some (Subtype.ext H)

def londonIonicSpectatorFiberEquiv (home:J→Option I)(i:LondonIonicNuclei home):
    LondonAssignmentFiber home (some i.1)≃{j:LondonDefectElectrons home//londonSpectatorHome home j=some i}:=
  Equiv.ofBijective (fun j=>⟨londonIonicAsSpectator home i j,london_ionic_as_spectator_home home i j⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z:{j:LondonDefectElectrons home//londonSpectatorHome home j=some i}=>z.1.1) h)
    · intro j
      have H:=london_spectator_home_readout home j.1
      rw [j.2] at H
      refine ⟨⟨j.1.1,H.symm⟩,?_⟩
      apply Subtype.ext;apply Subtype.ext;rfl)

theorem actual_london_ionic_spectator_count (home:J→Option I)(i:LondonIonicNuclei home):
    Fintype.card {j:LondonDefectElectrons home//londonSpectatorHome home j=some i}=
      Fintype.card (LondonAssignmentFiber home (some i.1)):=
  (Fintype.card_congr (londonIonicSpectatorFiberEquiv home i)).symm

#print axioms actual_london_neutral_assignment_equiv
#print axioms actual_london_ionic_spectator_count
end
end LondonLower
