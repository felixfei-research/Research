import ASEPActualVerticalOrbitCoordinates
import ASEPActualOrbitLowLegCross
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

theorem verticalShiftCloud_card (k:ℤ) (B:Finset Site) : (verticalShiftCloud k B).card=B.card:=by simp [verticalShiftCloud]

def DegreeCloud (n:ℕ):= { B:positiveCloud // B.val.card=n}
def BottomDegreeCloud (n:ℕ):= { B:BottomCloud // B.val.card=n}

def degreeCoords (n:ℕ) (B:DegreeCloud n) : BottomDegreeCloud n×ℤ :=
  (⟨orbitRep B.val,by change (verticalShiftCloud _ B.val.val).card=n;rw [verticalShiftCloud_card];exact B.property⟩,
    cloudBottom B.val.val B.val.property)

def degreeAssemble (n:ℕ) (q:BottomDegreeCloud n×ℤ) : DegreeCloud n :=
  ⟨orbitAssemble (q.1.val,q.2),by change (verticalShiftCloud _ q.1.val.val).card=n;rw [verticalShiftCloud_card];exact q.1.property⟩

theorem degreeAssemble_coords (n:ℕ) (B:DegreeCloud n) :
    degreeAssemble n (degreeCoords n B)=B:=by
  apply Subtype.ext
  exact orbitAssemble_coords B.val

theorem degreeCoords_assemble (n:ℕ) (q:BottomDegreeCloud n×ℤ) :
    degreeCoords n (degreeAssemble n q)=q:=by
  have he:=orbitCoords_assemble (q.1.val,q.2)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst he
  · exact congrArg (fun p:BottomCloud×ℤ=>p.2) he

def actualDegreeOrbitEquiv (n:ℕ) :DegreeCloud n≃BottomDegreeCloud n×ℤ :=
  ⟨degreeCoords n,degreeAssemble n,degreeAssemble_coords n,degreeCoords_assemble n⟩

theorem actualDegreeOrbitTsum (n:ℕ) (f:Finset Site→ℝ≥0∞) :
    (∑' B:DegreeCloud n,f B.val.val)=∑' A:BottomDegreeCloud n,∑' k:ℤ,f (verticalShiftCloud k A.val.val):=by
  trans ∑' q:BottomDegreeCloud n×ℤ,f (verticalShiftCloud q.2 q.1.val.val)
  · exact ((actualDegreeOrbitEquiv n).symm.tsum_eq (fun B:DegreeCloud n=>f B.val.val)).symm
  · exact ENNReal.tsum_prod (f:=fun (A:BottomDegreeCloud n) (k:ℤ)=>f (verticalShiftCloud k A.val.val))

def actualDegreeCloudEquiv (n:ℕ) (hn:0<n) : {B:Finset Site // B.card=n}≃DegreeCloud n :=
  ⟨fun B=>⟨⟨B.val,Finset.card_pos.mp (by rw [B.property];exact hn)⟩,B.property⟩,fun B=>⟨B.val.val,B.property⟩,
    by intro B;apply Subtype.ext;rfl,by intro B;apply Subtype.ext;apply Subtype.ext;rfl⟩

theorem actualCloudDegreeOrbitTsum (n:ℕ) (hn:0<n) (f:Finset Site→ℝ≥0∞) :
    (∑' B:{B:Finset Site // B.card=n},f B.val)=∑' A:BottomDegreeCloud n,∑' k:ℤ,f (verticalShiftCloud k A.val.val):=by
  rw [←actualDegreeOrbitTsum n f]
  simpa only [actualDegreeCloudEquiv,Equiv.coe_fn_symm_mk] using ((actualDegreeCloudEquiv n hn).symm.tsum_eq (fun B:{B:Finset Site // B.card=n}=>f B.val)).symm

#print axioms actualDegreeOrbitEquiv
#print axioms actualCloudDegreeOrbitTsum
end
end ASEPTwoPin
