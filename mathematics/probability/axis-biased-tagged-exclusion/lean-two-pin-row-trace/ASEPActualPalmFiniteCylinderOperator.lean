import ASEPActualPalmCylinderPhysicalOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderCoefficientInnerFiniteLeft (V:Finset Site) (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0):
    actualCylinderCoefficientInner u v=∑B∈V.powerset,star (u B)*v B:=by
  unfold actualCylinderCoefficientInner
  exact tsum_eq_sum (fun B hB=>by rw [hU B (fun h=>hB (Finset.mem_powerset.mpr h)),star_zero,zero_mul])

theorem actualCylinderCoefficientInnerSumRight {ι:Type*} (I:Finset ι) (V:Finset Site) (u:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (v:ι→Finset Site→ℂ):
    actualCylinderCoefficientInner u (fun B=>∑i∈I,v i B)=∑i∈I,actualCylinderCoefficientInner u (v i):=by
  simp_rw [actualCylinderCoefficientInnerFiniteLeft V u _ hU,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem actualCylinderCoefficientInnerSumLeft {ι:Type*} (I:Finset ι) (W:Finset Site) (v:Finset Site→ℂ)
    (hV:∀B,¬B⊆W→v B=0) (u:ι→Finset Site→ℂ):
    actualCylinderCoefficientInner (fun B=>∑i∈I,u i B) v=∑i∈I,actualCylinderCoefficientInner (u i) v:=by
  simp_rw [actualCylinderCoefficientInnerFiniteRight W _ v hV,Complex.star_def,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actualCylinderCoefficientInnerAddRight (V:Finset Site) (u v w:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0):
    actualCylinderCoefficientInner u (fun B=>v B+w B)=actualCylinderCoefficientInner u v+actualCylinderCoefficientInner u w:=by
  simp_rw [actualCylinderCoefficientInnerFiniteLeft V u _ hU,mul_add,Finset.sum_add_distrib]

theorem actualCylinderCoefficientInnerAddLeft (W:Finset Site) (u v w:Finset Site→ℂ) (hW:∀B,¬B⊆W→w B=0):
    actualCylinderCoefficientInner (fun B=>u B+v B) w=actualCylinderCoefficientInner u w+actualCylinderCoefficientInner v w:=by
  simp_rw [actualCylinderCoefficientInnerFiniteRight W _ w hW,star_add,add_mul,Finset.sum_add_distrib]

theorem actualCylinderCoefficientInnerScaleRight (V:Finset Site) (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (c:ℝ):
    actualCylinderCoefficientInner u (fun B=>(c:ℂ)*v B)=(c:ℂ)*actualCylinderCoefficientInner u v:=by
  simp_rw [actualCylinderCoefficientInnerFiniteLeft V u _ hU]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro B _;ring

theorem actualCylinderCoefficientInnerScaleLeft (W:Finset Site) (u v:Finset Site→ℂ) (hV:∀B,¬B⊆W→v B=0) (c:ℝ):
    actualCylinderCoefficientInner (fun B=>(c:ℂ)*u B) v=(c:ℂ)*actualCylinderCoefficientInner u v:=by
  simp_rw [actualCylinderCoefficientInnerFiniteRight W _ v hV,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro B _;ring

def actualPalmDirectionGenerator (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(∑x∈actualPalmBulkAffectedSites V (actualPalmDirection j),actualPalmBulkSiteOperator ρ (actualPalmDirection j) x g B)+
    actualPalmTaggedMarkOperator ρ j g B

def actualPalmCylinderGenerator (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>∑i:Fin 4,(p i:ℂ)*actualPalmDirectionGenerator ρ V (actualNearestTagKind i) g B

def actualPalmCylinderReflectedGenerator (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>∑i:Fin 4,(p i:ℂ)*actualPalmDirectionGenerator ρ V (actualPalmReverseTagKind (actualNearestTagKind i)) g B

theorem actualPalmDirectionGeneratorInnerRight (ρ:ℝ) (V W:Finset Site) (j:TaggedShiftKind) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualPalmDirectionGenerator ρ W j v)=actualPalmCylinderDirectionForwardPair ρ j u v:=by
  unfold actualPalmDirectionGenerator actualPalmCylinderDirectionForwardPair
  rw [actualCylinderCoefficientInnerAddRight V u _ _ hU,actualCylinderCoefficientInnerSumRight _ V u hU]
  congr 1
  symm
  apply tsum_eq_sum
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ W _ x v hV hx]
  unfold actualCylinderCoefficientInner
  simp

theorem actualPalmDirectionGeneratorInnerLeft (ρ:ℝ) (V W:Finset Site) (j:TaggedShiftKind) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner (actualPalmDirectionGenerator ρ V (actualPalmReverseTagKind j) u) v=
      actualPalmCylinderDirectionReversePair ρ j u v:=by
  unfold actualPalmDirectionGenerator actualPalmCylinderDirectionReversePair
  rw [actualCylinderCoefficientInnerAddLeft W _ _ v hV,actualCylinderCoefficientInnerSumLeft _ W v hV]
  congr 1
  symm
  apply tsum_eq_sum
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ V _ x u hU hx]
  unfold actualCylinderCoefficientInner
  simp

theorem actualPalmCylinderGeneratorAdjoint (ρ:ℝ) (p:Fin 4→ℝ) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualPalmCylinderGenerator ρ p W v)=
      actualCylinderCoefficientInner (actualPalmCylinderReflectedGenerator ρ p V u) v:=by
  unfold actualPalmCylinderGenerator actualPalmCylinderReflectedGenerator
  rw [actualCylinderCoefficientInnerSumRight _ V u hU,actualCylinderCoefficientInnerSumLeft _ W v hV]
  simp_rw [actualCylinderCoefficientInnerScaleRight V u _ hU,actualCylinderCoefficientInnerScaleLeft W _ v hV,
      actualPalmDirectionGeneratorInnerRight ρ V W _ u v hU hV,
      actualPalmDirectionGeneratorInnerLeft ρ V W _ u v hU hV]
  exact actualPalmCylinderForwardReverseAdjoint ρ p V W u v hU hV

#print axioms actualPalmDirectionGeneratorInnerRight
#print axioms actualPalmDirectionGeneratorInnerLeft
#print axioms actualPalmCylinderGeneratorAdjoint
end
end ASEPTwoPin
