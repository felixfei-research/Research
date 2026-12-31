import BaurGenericFriedrichs
import BaurFriedrichsHilbertForm
noncomputable section
open Set
open scoped InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 5000000

structure BaurActualFormData (E F:Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F] where
  J:E→L[ℂ] F
  injective:Function.Injective J
  dense:DenseRange J
  q:E→E→ℂ
  inner_eq:∀ w z:E,⟪w,z⟫_ℂ=⟪J w,J z⟫_ℂ+q w z

section generic
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (A:BaurActualFormData E F)

def baurFriedrichsGraph (x y:F):Prop:=baurGenericOperatorGraph A.J x y

theorem baur_form_data_operator (x y:F):
    baurFriedrichsGraph A x y ↔ baurGenericOperatorFormRelation A.J A.q x y :=
  baur_generic_operator_matches_form A.J A.q A.inner_eq x y

theorem baur_form_data_selfadjoint (x y:F):
    baurFriedrichsGraph A x y ↔ ∀ w v:F,baurFriedrichsGraph A w v→⟪w,y⟫_ℂ=⟪v,x⟫_ℂ :=
  baur_generic_operator_selfadjoint_graph A.J x y

theorem baur_form_data_dense: Dense {x:F|∃ y,baurFriedrichsGraph A x y} := by
  have H:{x:F|∃ y,baurFriedrichsGraph A x y}=Set.range (baurGenericResolvent A.J):=by
    ext x
    exact baur_generic_operator_domain A.J x
  rw [H]
  exact baur_generic_resolvent_dense A.J A.injective A.dense
end generic

def baurPhysicalFormData (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω):
    BaurActualFormData (baurFormSpace B Ω) (baurPhysicalState Ω) where
  J:=baurFormInclusion B hΩ.measurableSet
  injective:=baur_form_inclusion_injective B hΩ.measurableSet
  dense:=baur_form_inclusion_dense B hΩ
  q:=baurFormEnergy
  inner_eq:=baur_form_inner hΩ.measurableSet

#print axioms baurPhysicalFormData
#print axioms baur_form_data_operator
#print axioms baur_form_data_selfadjoint
#print axioms baur_form_data_dense
end BaurAnnulus
