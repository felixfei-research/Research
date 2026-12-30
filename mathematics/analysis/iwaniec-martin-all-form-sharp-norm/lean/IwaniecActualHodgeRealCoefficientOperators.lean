import IwaniecActualHodgeCanonicalRestrictedNorms
import IwaniecActualRealLpDegreeIdentification
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable (m:ℕ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "U" => ActualExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
variable (p:ℝ≥0∞) [Fact (1≤p)] (hp:1<p) (hpt:p≠⊤)
local notation "L" => Lp W p (volume:Measure V)
local notation "RL" => Lp U p (volume:Measure V)

def actualCanonicalRealCoefficient : RL→L[ℝ]RL :=
  let e:=actualRealLpIdentification (n:=m+1) p
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((actualCanonicalReal m p hp hpt).comp e.toLinearIsometry.toContinuousLinearMap)

def actualCanonicalRealCoefficientDegree (k:ℕ) :
    actualRealCoefficientDegreeLp (n:=m+1) p k→L[ℝ]actualRealCoefficientDegreeLp (n:=m+1) p k :=
  let e:=actualRealLpDegreeIdentification (n:=m+1) p k
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((actualCanonicalRealDegree m p hp hpt k).comp e.toLinearIsometry.toContinuousLinearMap)

theorem actual_Hodge_real_coefficient_full_norm :
    ‖actualCanonicalRealCoefficient m p hp hpt‖=actualHodgeSharpConstant p.toReal := by
  rw [actualCanonicalRealCoefficient,actual_isometric_transport_norm,actual_Hodge_canonical_real_full_norm]

theorem actual_Hodge_real_coefficient_degree_norm (k:ℕ) (hk:k≤m+2) :
    ‖actualCanonicalRealCoefficientDegree m p hp hpt k‖=
       if k=0∨k=m+2 then 1 else actualHodgeSharpConstant p.toReal := by
  rw [actualCanonicalRealCoefficientDegree,actual_isometric_transport_norm,actual_Hodge_canonical_real_degree_norm m p hp hpt k hk]

theorem actual_Hodge_real_coefficient_embed_action (f:RL) :
    actualRealLpEmbed p (actualCanonicalRealCoefficient m p hp hpt f)=actualHodgeLpCanonical m p hp hpt (actualRealLpEmbed p f) := by
  let e:=actualRealLpIdentification (n:=m+1) p
  have he:e (actualCanonicalRealCoefficient m p hp hpt f)=actualCanonicalReal m p hp hpt (e f) := by
    change e (e.symm (actualCanonicalReal m p hp hpt (e f)))=_
    rw [e.apply_symm_apply]
  exact congrArg Subtype.val he

theorem actual_Hodge_real_degree_embedding_action (k:ℕ) (f:actualRealCoefficientDegreeLp (n:=m+1) p k) :
    actualRealLpEmbed p (actualCanonicalRealCoefficientDegree m p hp hpt k f).1 =
      actualHodgeLpCanonical m p hp hpt (actualRealLpEmbed p f.1) := by
  let e:=actualRealLpDegreeIdentification (n:=m+1) p k
  have he:e (actualCanonicalRealCoefficientDegree m p hp hpt k f)=actualCanonicalRealDegree m p hp hpt k (e f) := by
    change e (e.symm (actualCanonicalRealDegree m p hp hpt k (e f)))=_
    rw [e.apply_symm_apply]
  exact congrArg Subtype.val he

#print axioms IwaniecMartin.actualCanonicalRealCoefficient
#print axioms IwaniecMartin.actualCanonicalRealCoefficientDegree
#print axioms IwaniecMartin.actual_Hodge_real_coefficient_full_norm
#print axioms IwaniecMartin.actual_Hodge_real_coefficient_degree_norm
#print axioms IwaniecMartin.actual_Hodge_real_coefficient_embed_action
#print axioms IwaniecMartin.actual_Hodge_real_degree_embedding_action
end IwaniecMartin
