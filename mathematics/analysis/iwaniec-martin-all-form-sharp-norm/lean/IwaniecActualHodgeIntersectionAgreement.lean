import IwaniecActualJointSchwartzLimit
import IwaniecActualHodgeSchwartzAgreement
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
variable (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]

theorem actual_Hodge_Lp_intersection_agreement (hp:2<p) (f:V→W)
    (hf:MemLp f (ENNReal.ofReal p) volume) (h2:MemLp f 2 volume) :
    actualHodgeLpUpper p hp (hf.toLp f)=ᵐ[volume] actualHodgeL2 (h2.toLp f) := by
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩

  obtain ⟨g,_,hg,hg2⟩:=actual_joint_Schwartz_limit f (ENNReal.ofReal p) 2 (by simp) (by simp) hf h2
  have hq:= (actualHodgeLpUpper (n:=n) p hp).continuous.continuousAt.tendsto.comp hg
  have hL2:=(actualHodgeL2 (n:=n)).continuous.continuousAt.tendsto.comp hg2
  exact actual_Lp_joint_limit_ae _ _ _ _ hq hL2 (fun j=>actual_Hodge_Lp_schwartz_agreement p hp (g j))

theorem actual_Hodge_Lp_cross_exponent_agreement (q:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
    (hp:2<p) (hq:2<q) (f:V→W)
    (hf:MemLp f (ENNReal.ofReal p) volume) (h2:MemLp f (ENNReal.ofReal q) volume) :
    actualHodgeLpUpper p hp (hf.toLp f)=ᵐ[volume] actualHodgeLpUpper q hq (h2.toLp f) := by
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩

  obtain ⟨g,_,hg,hg2⟩:=actual_joint_Schwartz_limit f (ENNReal.ofReal p) (ENNReal.ofReal q) (by simp) (by simp) hf h2
  have hP:= (actualHodgeLpUpper (n:=n) p hp).continuous.continuousAt.tendsto.comp hg
  have hQ:= (actualHodgeLpUpper (n:=n) q hq).continuous.continuousAt.tendsto.comp hg2
  exact actual_Lp_joint_limit_ae _ _ _ _ hP hQ (fun j=>(actual_Hodge_Lp_schwartz_agreement p hp (g j)).trans
    (actual_Hodge_Lp_schwartz_agreement q hq (g j)).symm)

#print axioms IwaniecMartin.actual_Hodge_Lp_intersection_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_cross_exponent_agreement
end IwaniecMartin
