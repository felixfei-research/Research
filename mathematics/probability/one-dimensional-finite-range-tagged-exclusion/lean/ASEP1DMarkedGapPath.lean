import ASEP1DMarkedPhysicalArrowRoot
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def MarkedGapStep (g h:ℤ→ℕ):Prop:=
  ∃u z:ℤ,0 < |z| ∧ |z|≤2 ∧ palmOccupation (gapDecode g) u=true∧palmOccupation (gapDecode g) (u+z)=false∧
    gapDecode h=markedArrowUpdate u z (gapDecode g)
inductive MarkedGapPath : (ℤ→ℕ)→(ℤ→ℕ)→ℕ→Prop
  | nil (g:ℤ→ℕ):MarkedGapPath g g 0
  | cons {g h k:ℤ→ℕ} {n:ℕ}:MarkedGapStep g h→MarkedGapPath h k n→MarkedGapPath g k (n+1)
theorem nearestVacancyPath_marked {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPath g h n):MarkedGapPath g h n:=by
  induction H with
  | nil=>exact MarkedGapPath.nil _
  | cons h1 h2 ih=>
    obtain ⟨u,z,hz,hg1,hg2,he⟩:=nearestVacancyStep_physical h1
    exact MarkedGapPath.cons ⟨u,z,by omega,by omega,hg1,hg2,he⟩ ih
theorem markedGapPath_append {g h k:ℤ→ℕ} {n m:ℕ} (H:MarkedGapPath g h n) (J:MarkedGapPath h k m):MarkedGapPath g k (n+m):=by
  induction H with
  | nil=>simpa using J
  | @cons g h l n hstep hpath ih=>
    have K:=MarkedGapPath.cons hstep (ih J)
    rw [show n+1+m=n+m+1 by omega]
    exact K
theorem markedGapStep_encode (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:0 < |z|) (hz2:|z|≤2)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    MarkedGapStep (gapSequence η) (gapSequence (markedArrowUpdate u z η)):=by
  refine ⟨u,z,hz,hz2,?_,?_,?_⟩
  · rwa [gapDecode_encode η hη.1 hη.2]
  · rwa [gapDecode_encode η hη.1 hη.2]
  · have htwo:=markedPhysicalArrow_twoSided η hη u z (by intro H;rw [H,abs_zero] at hz;omega) hu hv
    rw [gapDecode_encode η hη.1 hη.2,gapDecode_encode _ htwo.1 htwo.2]
theorem markedGapPath_three (η a b c:ℤ→Bool) (hη:labTwoSided η)
    (u1 z1 u2 z2 u3 z3:ℤ) (hz1:0 < |z1|∧|z1|≤2) (hz2:0 < |z2|∧|z2|≤2) (hz3:0 < |z3|∧|z3|≤2)
    (h1:palmOccupation η u1=true∧palmOccupation η (u1+z1)=false) (ha:a=markedArrowUpdate u1 z1 η)
    (h2:palmOccupation a u2=true∧palmOccupation a (u2+z2)=false) (hb:b=markedArrowUpdate u2 z2 a)
    (h3:palmOccupation b u3=true∧palmOccupation b (u3+z3)=false) (hc:c=markedArrowUpdate u3 z3 b):
    MarkedGapPath (gapSequence η) (gapSequence c) 3:=by
  have haI:labTwoSided a:=by rw [ha];exact markedPhysicalArrow_twoSided η hη u1 z1 (by intro H;rw [H,abs_zero] at hz1;omega) h1.1 h1.2
  have hbI:labTwoSided b:=by rw [hb];exact markedPhysicalArrow_twoSided a haI u2 z2 (by intro H;rw [H,abs_zero] at hz2;omega) h2.1 h2.2
  have H1:MarkedGapStep (gapSequence η) (gapSequence a):=ha ▸ markedGapStep_encode η hη u1 z1 hz1.1 hz1.2 h1.1 h1.2
  have H2:MarkedGapStep (gapSequence a) (gapSequence b):=hb ▸ markedGapStep_encode a haI u2 z2 hz2.1 hz2.2 h2.1 h2.2
  have H3:MarkedGapStep (gapSequence b) (gapSequence c):=hc ▸ markedGapStep_encode b hbI u3 z3 hz3.1 hz3.2 h3.1 h3.2
  exact MarkedGapPath.cons H1 (MarkedGapPath.cons H2 (MarkedGapPath.cons H3 (MarkedGapPath.nil _)))
#print axioms nearestVacancyPath_marked
#print axioms markedGapPath_append
#print axioms markedGapStep_encode
#print axioms markedGapPath_three
end
end ASEP1D
