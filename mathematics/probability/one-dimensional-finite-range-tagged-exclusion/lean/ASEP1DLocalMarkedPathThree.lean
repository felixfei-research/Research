import ASEP1DLocalMarkedGapPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem localMarkedGapStep_encode (η:ℤ→Bool) (hη:labTwoSided η) (B u z:ℤ) (hB:|u|≤B) (hz:0 < |z|) (hz2:|z|≤2)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    LocalMarkedGapStep B (gapSequence η) (gapSequence (markedArrowUpdate u z η)):=by
  refine ⟨u,z,hB,hz,hz2,?_,?_,?_⟩
  · rwa [gapDecode_encode η hη.1 hη.2]
  · rwa [gapDecode_encode η hη.1 hη.2]
  · have htwo:=markedPhysicalArrow_twoSided η hη u z (by intro H;rw [H,abs_zero] at hz;omega) hu hv
    rw [gapDecode_encode η hη.1 hη.2,gapDecode_encode _ htwo.1 htwo.2]
theorem localMarkedGapPath_three (η a b c:ℤ→Bool) (hη:labTwoSided η)
    (B u1 z1 u2 z2 u3 z3:ℤ) (hB1:|u1|≤B) (hB2:|u2|≤B) (hB3:|u3|≤B) (hz1:0 < |z1|∧|z1|≤2) (hz2:0 < |z2|∧|z2|≤2) (hz3:0 < |z3|∧|z3|≤2)
    (h1:palmOccupation η u1=true∧palmOccupation η (u1+z1)=false) (ha:a=markedArrowUpdate u1 z1 η)
    (h2:palmOccupation a u2=true∧palmOccupation a (u2+z2)=false) (hb:b=markedArrowUpdate u2 z2 a)
    (h3:palmOccupation b u3=true∧palmOccupation b (u3+z3)=false) (hc:c=markedArrowUpdate u3 z3 b):
    LocalMarkedGapPath B (gapSequence η) (gapSequence c) 3:=by
  have haI:labTwoSided a:=by rw [ha];exact markedPhysicalArrow_twoSided η hη u1 z1 (by intro H;rw [H,abs_zero] at hz1;omega) h1.1 h1.2
  have hbI:labTwoSided b:=by rw [hb];exact markedPhysicalArrow_twoSided a haI u2 z2 (by intro H;rw [H,abs_zero] at hz2;omega) h2.1 h2.2
  have H1:LocalMarkedGapStep B (gapSequence η) (gapSequence a):=ha ▸ localMarkedGapStep_encode η hη B u1 z1 hB1 hz1.1 hz1.2 h1.1 h1.2
  have H2:LocalMarkedGapStep B (gapSequence a) (gapSequence b):=hb ▸ localMarkedGapStep_encode a haI B u2 z2 hB2 hz2.1 hz2.2 h2.1 h2.2
  have H3:LocalMarkedGapStep B (gapSequence b) (gapSequence c):=hc ▸ localMarkedGapStep_encode b hbI B u3 z3 hB3 hz3.1 hz3.2 h3.1 h3.2
  exact LocalMarkedGapPath.cons H1 (LocalMarkedGapPath.cons H2 (LocalMarkedGapPath.cons H3 (LocalMarkedGapPath.nil _)))
#print axioms localMarkedGapStep_encode
#print axioms localMarkedGapPath_three
end
end ASEP1D
