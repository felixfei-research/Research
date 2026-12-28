import ASEPActualDegreeOneTransportBoundedSource
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmSiteAxis (k:Fin 2) (x:Site):ℤ:=if k=0 then x.1 else x.2
def actualPalmSiteIndex (x:Site):Fin 2→ℤ:=fun k=>actualPalmSiteAxis k x
def actualPalmTaggedVelocity (p:Fin 4→ℝ) (k:Fin 2):ℝ:=∑i:Fin 4,p i*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)

def actualPalmTaggedDriftCoeffWeight (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (i:Fin 4):ℂ:=
  (-Real.sqrt (ρ*(1-ρ))*p i*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ):ℝ)

def actualPalmTaggedDriftCoeff (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (B:Finset Site):ℂ:=
  ∑i:Fin 4,if B={actualNearestLanding i} then actualPalmTaggedDriftCoeffWeight ρ p k i else 0

def actualPalmTaggedDriftSupport:Finset Site:=Finset.univ.image actualNearestLanding

theorem actualPalmTaggedDriftCoeffSupport (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) :
    ∀B,¬B⊆actualPalmTaggedDriftSupport→actualPalmTaggedDriftCoeff ρ p k B=0:=by
  intro B hB
  unfold actualPalmTaggedDriftCoeff
  apply Finset.sum_eq_zero;intro i _
  rw [if_neg (by intro e;apply hB;rw [e];intro x hx;have he:=Finset.mem_singleton.mp hx;subst x;exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]

theorem actualPalmTaggedDriftCoeffDegree (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (B:Finset Site) (h:B.card≠1):
    actualPalmTaggedDriftCoeff ρ p k B=0:=by
  unfold actualPalmTaggedDriftCoeff
  apply Finset.sum_eq_zero;intro i _
  rw [if_neg (by intro e;apply h;rw [e];simp)]

theorem actualPalmTaggedCenteredDriftEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (k:Fin 2) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k) η=
      ((∑i:Fin 4,p i*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*
        (1-actualBulkOccupancy (η (actualNearestLanding i))))-(1-ρ)*actualPalmTaggedVelocity p k:ℝ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  unfold actualPalmTaggedDriftCoeff
  rw [actualCylinderEvalSum]
  unfold actualPalmTaggedVelocity
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,Complex.ofReal_sum]
  apply Finset.sum_congr rfl;intro i _
  unfold actualCylinderEval
  have hi:{actualNearestLanding i}∈actualPalmTaggedDriftSupport.powerset:=Finset.mem_powerset.mpr (by
    intro x hx;have he:=Finset.mem_singleton.mp hx;subst x;exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [Finset.sum_eq_single {actualNearestLanding i}]
  · simp only [if_true,Finset.prod_singleton]
    unfold actualPalmTaggedDriftCoeffWeight actualBulkCentered
    push_cast
    have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
    change (-(s:ℂ)*(p i:ℂ)*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℂ))*
      ((((actualBulkOccupancy (η (actualNearestLanding i)):ℝ):ℂ)-(ρ:ℂ))/(s:ℂ))=_
    field_simp
    <;> ring
  · intro B hB hne;simp [hne]
  · exact fun h=>False.elim (h hi)

def actualPalmTaggedFourierSource (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):ℂ:=
  ∑i:Fin 4,actualPalmTaggedDriftCoeffWeight ρ p k i*mFourier (actualPalmSiteIndex (actualNearestLanding i)) z

theorem actualPalmTaggedFourierSourceBound (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):
    ‖actualPalmTaggedFourierSource ρ p k z‖≤∑i:Fin 4,‖actualPalmTaggedDriftCoeffWeight ρ p k i‖:=by
  unfold actualPalmTaggedFourierSource
  apply (norm_sum_le _ _).trans
  simp [mFourier_point_norm]

#print axioms actualPalmTaggedCenteredDriftEval
#print axioms actualPalmTaggedFourierSourceBound
end
end ASEPTwoPin
