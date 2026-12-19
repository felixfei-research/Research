import SemidiskRigidModel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Matrix Topology

theorem spatialToLocal_measurePreserving (o n : Point) (hn : n.1^2+n.2^2=1) :
    MeasurePreserving (spatialToLocal o n) volume volume := by
  let B := Module.Basis.finTwoProd ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![n.2,-n.1;n.1,n.2]
  let T : Point→ₗ[ℝ] Point := Matrix.toLin B B M
  have hdet : LinearMap.det T=1 := by
    unfold T
    rw [LinearMap.det_toLin]
    unfold M
    rw [Matrix.det_fin_two_of]
    nlinarith only [hn]
  have hT : MeasurePreserving T volume volume := by
    refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; norm_num),hdet]
    simp
  have ha : MeasurePreserving (fun p : Point=>p+(-o)) volume volume :=
    measurePreserving_add_right volume (-o)
  convert hT.comp ha using 1
  funext p
  unfold T B M
  rw [Function.comp_apply,Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp only [spatialToLocal,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;> ring

theorem localToSpatial_measurePreserving (o n : Point) (hn : n.1^2+n.2^2=1) :
    MeasurePreserving (localToSpatial o n) volume volume := by
  have inv : Function.LeftInverse (localToSpatial o n) (spatialToLocal o n) :=
    fun p=>from_to_spatial_inverse o n p hn
  have hp : Continuous (localToSpatial o n) := by unfold localToSpatial; fun_prop
  refine ⟨hp.measurable,?_⟩
  have h := ((spatialToLocal_measurePreserving o n hn).map_eq)
  rw [← h,Measure.map_map hp.measurable (spatialToLocal_measurePreserving o n hn).measurable]
  rw [inv.id,Measure.map_id]
  exact h.symm


#print axioms spatialToLocal_measurePreserving
#print axioms localToSpatial_measurePreserving
end SemidiskModel
