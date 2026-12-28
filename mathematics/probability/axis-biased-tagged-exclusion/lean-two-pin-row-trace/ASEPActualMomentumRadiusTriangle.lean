import ASEPActualShiftedLogKernel
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem unitToMomentum_add (x y:UnitAddCircle):unitToMomentum (x+y)=unitToMomentum x+unitToMomentum y:=by
  change AddCircle.equivAddCircle (1:ℝ) (2*Real.pi) (by norm_num) (by positivity) (x+y)=_
  exact map_add _ _ _

theorem actualPrincipal_minimal (z:UnitAddCircle) (r:ℝ) (hr:(r:MomentumCircle)=unitToMomentum z):
    |actualPrincipalCoord z|≤|r|:=by
  have he:(((r-actualPrincipalCoord z:ℝ):MomentumCircle))=0:=by
    rw [QuotientAddGroup.mk_sub,hr,actualPrincipalCoord_rep,sub_self]
  obtain ⟨k,hk⟩:=(AddCircle.coe_eq_zero_iff (2*Real.pi)).mp he
  by_cases hk0:k=0
  · subst k;simp at hk
    have heq:r=actualPrincipalCoord z:=by linarith
    rw [heq]
  · have habs:1≤|(k:ℝ)|:=by exact_mod_cast Int.one_le_abs hk0
    rw [zsmul_eq_mul] at hk
    have hA:2*Real.pi≤|r-actualPrincipalCoord z|:=by
      rw [←hk,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
      nlinarith [Real.pi_pos]
    have hT:=abs_sub r (actualPrincipalCoord z)
    have hz:=actualPrincipalCoord_abs z
    linarith

theorem actualPrincipal_add_abs (x y:UnitAddCircle):
    |actualPrincipalCoord (x+y)|≤|actualPrincipalCoord x|+|actualPrincipalCoord y|:=by
  apply (actualPrincipal_minimal (x+y) (actualPrincipalCoord x+actualPrincipalCoord y) (by
    rw [QuotientAddGroup.mk_add,actualPrincipalCoord_rep,actualPrincipalCoord_rep,unitToMomentum_add])).trans
  exact abs_add_le _ _

theorem unitToMomentum_neg (x:UnitAddCircle):unitToMomentum (-x)=-unitToMomentum x:=by
  change AddCircle.equivAddCircle (1:ℝ) (2*Real.pi) (by norm_num) (by positivity) (-x)=_
  exact map_neg _ _

theorem actualPrincipal_neg_abs (x:UnitAddCircle):|actualPrincipalCoord (-x)|=|actualPrincipalCoord x|:=by
  have h1:=actualPrincipal_minimal (-x) (-actualPrincipalCoord x) (by
    rw [QuotientAddGroup.mk_neg,actualPrincipalCoord_rep,unitToMomentum_neg])
  have h2:=actualPrincipal_minimal x (-actualPrincipalCoord (-x)) (by
    rw [QuotientAddGroup.mk_neg,actualPrincipalCoord_rep,unitToMomentum_neg,neg_neg])
  rw [abs_neg] at h1 h2
  exact le_antisymm h1 h2

def physicalMomentumAbsVector (z:UnitTorus2):EuclideanSpace ℝ (Fin 2):=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j=>|actualPrincipalCoord (z j)|)

theorem physicalMomentumRadius_norm (z:UnitTorus2):physicalMomentumRadius z=‖physicalMomentumAbsVector z‖:=by
  rw [EuclideanSpace.norm_eq]
  unfold physicalMomentumAbsVector physicalMomentumRadius
  simp [EuclideanSpace.equiv,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

theorem physicalMomentumRadius_add (x y:UnitTorus2):physicalMomentumRadius (x+y)≤physicalMomentumRadius x+physicalMomentumRadius y:=by
  rw [physicalMomentumRadius_norm,physicalMomentumRadius_norm,physicalMomentumRadius_norm]
  apply le_trans _ (norm_add_le _ _)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum;intro j hj
  change ‖|actualPrincipalCoord (x j+y j)|‖^2≤‖|actualPrincipalCoord (x j)|+|actualPrincipalCoord (y j)|‖^2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,abs_of_nonneg (show 0≤|actualPrincipalCoord (x j)|+|actualPrincipalCoord (y j)| by positivity)]
  exact (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).2 (actualPrincipal_add_abs _ _)

theorem physicalMomentumRadius_neg (z:UnitTorus2):physicalMomentumRadius (-z)=physicalMomentumRadius z:=by
  unfold physicalMomentumRadius
  congr 1
  simp only [Pi.neg_apply]
  rw [←sq_abs (actualPrincipalCoord (-z 0)),←sq_abs (actualPrincipalCoord (-z 1)),actualPrincipal_neg_abs,actualPrincipal_neg_abs,sq_abs,sq_abs]

#print axioms physicalMomentumRadius_add
#print axioms physicalMomentumRadius_neg
end
end ASEPTwoPin
