import ASEP1DCylinderPairLift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem embeddedRate_reflect (p:ℤ→ℝ):(fun z=>embeddedRate p (-z))=embeddedRate (fun z=>p (-z)):=by
  funext z
  unfold embeddedRate
  by_cases h:z.2=0
  · have h':(-z).2=0:=by simpa using h
    rw [if_pos h',if_pos h]
    rfl
  · have h':(-z).2≠0:=by simpa using h
    rw [if_neg h',if_neg h]
theorem lineMarkedGenerator_reflectedAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ G))=
      inner ℝ (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS (fun z=>p (-z)) (fun z=>hp _) L hL hZ F)) (lineCylinderToLp ρ hρ hρ1 G):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  obtain ⟨U,hU,hG⟩:=G.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let W:=lineCylinderWindow U
  let f:=lineCylinderCoeff ρ R F.1
  let g:=lineCylinderCoeff ρ U G.1
  let q':=embeddedRate (fun z=>p (-z))
  let V':=asepFiniteRangeCylinderSupport D V
  let W':=asepFiniteRangeCylinderSupport D W
  let f':=asepFiniteRangeCylinderGenerator ρ D q' V f
  let g':=asepFiniteRangeCylinderGenerator ρ D q W g
  have hf:∀B,¬B⊆V→f B=0:=lineCylinderCoeff_support ρ R F.1
  have hg:∀B,¬B⊆W→g B=0:=lineCylinderCoeff_support ρ U G.1
  have hf':∀B,¬B⊆V'→f' B=0:=asepFiniteRangeCylinderGeneratorSupport ρ D q' V f hf
  have hg':∀B,¬B⊆W'→g' B=0:=asepFiniteRangeCylinderGeneratorSupport ρ D q W g hg
  let A:=lineGeneratorLinear true S hS p hp L hL hZ G
  let B:=lineGeneratorLinear true S hS (fun z=>p (-z)) (fun z=>hp _) L hL hZ F
  have hA:∀η:Site→Bool,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W' g' η=(A.1 (lineConfig η):ℂ):=by
    intro η
    unfold W' g' D q W g
    rw [lineCylinder_generator_eval ρ hρ hρ1 S p hS U L hU hL hZ G.1 hG]
    change (lineGeneratorRaw true S p U L G.1 (lineConfig η):ℂ)=_
    rw [←lineGeneratorLinear_evalRadius true S hS p hp L U hL hU hZ G hG]
  have hB:∀η:Site→Bool,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V' f' η=(B.1 (lineConfig η):ℂ):=by
    intro η
    unfold V' f' D q' V f
    rw [lineCylinder_generator_eval ρ hρ hρ1 S (fun z=>p (-z)) hS R L hR hL hZ F.1 hF]
    change (lineGeneratorRaw true S (fun z=>p (-z)) R L F.1 (lineConfig η):ℂ)=_
    rw [←lineGeneratorLinear_evalRadius true S hS _ _ L R hL hR hZ F hF]
  have E1:=cylinderPairLift_inner ρ hρ hρ1 F A V W' f g' hf hg' (fun η=>lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF η) hA
  have E2:=cylinderPairLift_inner ρ hρ hρ1 B G V' W f' g hf' hg hB (fun η=>lineCylinderCoeff_eval ρ hρ hρ1 U G.1 hG η)
  change _=_ at E1 E2
  rw [E1,E2]
  have hIm:D.image (fun z=>-z)=D:=by
    ext z
    constructor
    · intro hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;exact (embeddedSupport_negClosed S hsym x).2 hx
    · intro hz;exact Finset.mem_image.mpr ⟨-z,(embeddedSupport_negClosed S hsym z).2 hz,neg_neg _⟩
  have H:=asepFiniteRangeCylinderLpAdjoint ρ D (embeddedSupport_nonzero S hS) q V W f g hf hg
  rw [hIm,show (fun z=>q (-z))=q' from embeddedRate_reflect p] at H
  exact congrArg Complex.re H
#print axioms embeddedRate_reflect
#print axioms lineMarkedGenerator_reflectedAdjoint
end
end ASEP1D
