import ASEPActualPalmActualCylinderGeneratorEval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

theorem actualPalmPhysicalCylinderForwardReverseAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V W T:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0)
    (hVT:V⊆T) (hWT:W⊆T) (hFT:actualPalmCylinderSupport W⊆T) (hRT:actualPalmReflectedCylinderSupport V⊆T):
    let s:=Real.sqrt (ρ*(1-ρ))
    (∑a:({z:Site//z∈T})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      star (actualCylinderEval ρ s V u (actualCylinderMaskExtend T a))*
      actualPalmPhysicalCylinderGenerator ρ s p W v (actualCylinderMaskExtend T a))=
    ∑a:({z:Site//z∈T})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      star (actualPalmPhysicalReflectedGenerator ρ s p V u (actualCylinderMaskExtend T a))*
      actualCylinderEval ρ s W v (actualCylinderMaskExtend T a):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))
  let F:=actualPalmCylinderGenerator ρ p W v
  let R:=actualPalmCylinderReflectedGenerator ρ p V u
  have hf:∀B,¬B⊆actualPalmCylinderSupport W→F B=0:=actualPalmCylinderGeneratorSupport ρ p W v hV
  have hr:∀B,¬B⊆actualPalmReflectedCylinderSupport V→R B=0:=actualPalmReflectedGeneratorSupport ρ p V u hU
  have heF (η:Site→Bool):actualPalmPhysicalCylinderGenerator ρ s p W v η=actualCylinderEval ρ s T F η:=by
    rw [←actualPalmCylinderGeneratorEval ρ hρ hρ1 p W v hV,actualCylinderEvalEnlarge ρ s _ T hFT F hf]
  have heR (η:Site→Bool):actualPalmPhysicalReflectedGenerator ρ s p V u η=actualCylinderEval ρ s T R η:=by
    rw [←actualPalmReflectedGeneratorEval ρ hρ hρ1 p V u hU,actualCylinderEvalEnlarge ρ s _ T hRT R hr]
  change (∑a:({z:Site//z∈T})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      star (actualCylinderEval ρ s V u (actualCylinderMaskExtend T a))*actualPalmPhysicalCylinderGenerator ρ s p W v (actualCylinderMaskExtend T a))=
    ∑a:({z:Site//z∈T})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      star (actualPalmPhysicalReflectedGenerator ρ s p V u (actualCylinderMaskExtend T a))*actualCylinderEval ρ s W v (actualCylinderMaskExtend T a)
  simp_rw [heF,heR,actualCylinderEvalEnlarge ρ s V T hVT u hU,actualCylinderEvalEnlarge ρ s W T hWT v hV]
  change actualCylinderPhysicalInner ρ s T u F=actualCylinderPhysicalInner ρ s T R v
  rw [actualCylinderPhysicalInnerExact ρ s hs hχ T u F (fun B h=>hf B (fun h'=>h (h'.trans hFT))),
    actualCylinderPhysicalInnerExact ρ s hs hχ T R v (fun B h=>hV B (fun h'=>h (h'.trans hWT)))]
  exact actualPalmCylinderGeneratorAdjoint ρ p V W u v hU hV

#print axioms actualPalmPhysicalCylinderForwardReverseAdjoint
end
end ASEPTwoPin
