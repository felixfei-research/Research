import SemidiskActualHalfplane
import SemidiskFirstMode
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical

theorem smooth_graph_mass_norm_sq {Ω:Set Point} {f:Point→ℝ} (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω):
    ‖mass Ω (smoothGraph f hf hc hs)‖^2=SemidiskModel.testMass f := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  unfold SemidiskModel.testMass
  apply integral_congr_ae
  filter_upwards [(smoothGraph_ae f hf hc hs).1] with z hz
  change mass Ω (smoothGraph f hf hc hs) z=f z at hz
  rw [hz]
  simp [pow_two]

theorem smooth_graph_energy_norm_sq {Ω:Set Point} {f:Point→ℝ} (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω):
    ‖grad Ω (smoothGraph f hf hc hs)‖^2=∫ p,testEnergy f p := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(smoothGraph_ae f hf hc hs).2] with z hz
  change grad Ω (smoothGraph f hf hc hs) z=actualGradient f z at hz
  rw [hz,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖fderiv ℝ f z (1,0)‖^2+‖fderiv ℝ f z (0,1)‖^2=_
  simp only [Real.norm_eq_abs,sq_abs,testEnergy,dx,dy]

theorem rotation_testEnergy {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (o n z:Point)
    (hn:n∈UnitNormals):
    testEnergy (f ∘ spatialToLocal o n) z=testEnergy f (spatialToLocal o n z):=by
  unfold testEnergy dx dy
  rw [rotationTest_partial hf,rotationTest_partial hf]
  have hE:localRotation n (1,0)=n.2•((1,0):Point)+n.1•((0,1):Point):=by ext <;> simp [localRotation_apply,spatialToLocal]
  have hF:localRotation n (0,1)=(-n.1)•((1,0):Point)+n.2•((0,1):Point):=by ext <;> simp [localRotation_apply,spatialToLocal]
  rw [hE,hF]
  simp only [map_add,map_smul,smul_eq_mul]
  have H:n.1^2+n.2^2=1:=hn
  linear_combination (((fderiv ℝ f (spatialToLocal o n z)) (1,0))^2+
    ((fderiv ℝ f (spatialToLocal o n z)) (0,1))^2)*H

theorem rotation_test_integrals {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (o n:Point)
    (hn:n∈UnitNormals):
    SemidiskModel.testMass (f ∘ spatialToLocal o n)=SemidiskModel.testMass f ∧
    (∫ p,testEnergy (f ∘ spatialToLocal o n) p)=∫ p,testEnergy f p:=by
  have hMP:=spatialToLocal_measurePreserving o n hn
  have hM:Continuous (fun p=>f p^2):=hf.continuous.pow 2
  have hE:Continuous (testEnergy f):=((dx_cont (hf.of_le (by simp))).pow 2).add ((dy_cont (hf.of_le (by simp))).pow 2)
  refine ⟨?_,?_⟩
  · unfold SemidiskModel.testMass
    have H:=integral_map hMP.measurable.aemeasurable (hM.aestronglyMeasurable (μ:=Measure.map (spatialToLocal o n) volume))
    rw [hMP.map_eq] at H
    exact H.symm
  · simp_rw [rotation_testEnergy hf o n _ hn]
    have H:=integral_map hMP.measurable.aemeasurable (hE.aestronglyMeasurable (μ:=Measure.map (spatialToLocal o n) volume))
    rw [hMP.map_eq] at H
    exact H.symm

#print axioms smooth_graph_mass_norm_sq
#print axioms smooth_graph_energy_norm_sq
#print axioms rotation_testEnergy
#print axioms rotation_test_integrals
end SemidiskPhysical
