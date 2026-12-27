import FrohlichActualLabelChart
/-! The actual mass, electronic weak-derivative graph energy, and
ordered Coulomb repulsion are invariant under changing electron labels. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]{q n:ℕ}
local instance (U:Type*)[Fintype U][DecidableEq U](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor U q):=InnerProductSpace.rclikeToReal ℂ _

theorem label_joint_direction (e:I≃J)(j:J)(v:PhysSpace):
    labelJointChart e n (electronicDirection j v,0)=(electronicDirection (e.symm j) v,0):=by
  rw [label_joint_chart_apply]
  congr 1
  funext i
  by_cases h:i=e.symm j
  · subst i; simp [electronicDirection]; rw [e.apply_symm_apply]; simp
  · have h':e i≠j:=fun hz=>h (e.injective (by simpa using hz))
    simp [electronicDirection,Function.update_of_ne h,Function.update_of_ne h']

theorem relabel_jet_apply (e:I≃J)(F:PhysicalSectorTest I q n)(j:J)(l:Fin 3)(p:PhysicalJointSpace J n):
    (relabelPhysicalTest e F).jet (j,l) p=
      labelSpinIso e q (F.jet (e.symm j,l) (labelJointMeasurable e n p)):=by
  unfold PhysicalSectorTest.jet
  let L:ComplexSpinTensor I q→L[ℝ]ComplexSpinTensor J q:=
    (labelSpinIso e q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let C:=labelJointChart e n
  change fderiv ℝ (L∘F.value∘C) p (electronicDirection j (physBasis l),0)=_
  rw [fderiv_comp p L.differentiableAt ((F.smooth.comp C.contDiff).differentiable le_rfl p),
      L.fderiv,ContinuousLinearMap.comp_apply]
  rw [fderiv_comp p (F.smooth.differentiable le_rfl (C p)) C.differentiableAt]
  rw [show fderiv ℝ (⇑C) p=C.toContinuousLinearMap from C.toContinuousLinearMap.fderiv]
  change L (fderiv ℝ F.value (C p) (C (electronicDirection j (physBasis l),0)))=_
  rw [label_joint_direction,show C p=labelJointMeasurable e n p by rw [label_joint_chart_apply,label_joint_measurable_apply]]
  rfl

theorem relabel_mass_exact (e:I≃J)(F:PhysicalSectorTest I q n):
    ‖(relabelPhysicalTest e F).graph.1‖^2=‖F.graph.1‖^2:=by
  rw [←actual_sector_mass_integral,←actual_sector_mass_integral]
  have H:(fun p=>‖(relabelPhysicalTest e F).value p‖^2)=
      (fun p=>‖F.value p‖^2)∘labelJointMeasurable e n:=by
    funext p
    change ‖labelSpinIso e q (F.value (labelJointChart e n p))‖^2=‖F.value (labelJointMeasurable e n p)‖^2
    rw [LinearIsometryEquiv.norm_map,label_joint_chart_apply,label_joint_measurable_apply]
  rw [H]
  exact (label_joint_measurable_preserving e n).integral_comp (labelJointMeasurable e n).measurableEmbedding (fun p=>‖F.value p‖^2)

theorem relabel_jet_norm_exact (e:I≃J)(F:PhysicalSectorTest I q n)(j:J)(l:Fin 3):
    ‖(relabelPhysicalTest e F).graph.2 (j,l)‖^2=‖F.graph.2 (e.symm j,l)‖^2:=by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral,lp_sq_norm_actual_integral]
  have H:(fun p=>‖(relabelPhysicalTest e F).jet (j,l) p‖^2)=
      (fun p=>‖F.jet (e.symm j,l) p‖^2)∘labelJointMeasurable e n:=by
    funext p
    rw [relabel_jet_apply,LinearIsometryEquiv.norm_map]
    rfl
  rw [H]
  exact (label_joint_measurable_preserving e n).integral_comp (labelJointMeasurable e n).measurableEmbedding (fun p=>‖F.jet (e.symm j,l) p‖^2)

theorem relabel_kinetic_exact (e:I≃J)(F:PhysicalSectorTest I q n):
    (∑j:J×Fin 3,‖(relabelPhysicalTest e F).graph.2 j‖^2)=∑i:I×Fin 3,‖F.graph.2 i‖^2:=by
  let E:=e.symm.prodCongr (Equiv.refl (Fin 3))
  calc
    _=∑j:J×Fin 3,‖F.graph.2 (E j)‖^2:=by
      apply Finset.sum_congr rfl
      rintro ⟨j,l⟩ _
      exact relabel_jet_norm_exact e F j l
    _=_:=Equiv.sum_comp E (fun i=>‖F.graph.2 i‖^2)

theorem relabel_repulsion_weight (e:I≃J)(X:J→PhysSpace):
    repulsionWeight (X∘e)=repulsionWeight X:=by
  rw [repulsion_weight_full_sum,repulsion_weight_full_sum]
  calc
    _=∑i:I,∑j:J,(dist (X (e i)) (X j))⁻¹:=by
      apply Finset.sum_congr rfl;intro i _
      exact Equiv.sum_comp e (fun j=> (dist (X (e i)) (X j))⁻¹)
    _=_:=Equiv.sum_comp e (fun i=>∑j:J,(dist (X i) (X j))⁻¹)

theorem relabel_repulsion_exact (e:I≃J)(F:PhysicalSectorTest I q n):
    actualSectorRepulsion (relabelPhysicalTest e F)=actualSectorRepulsion F:=by
  unfold actualSectorRepulsion
  have H:(fun p=>repulsionWeight p.1*‖(relabelPhysicalTest e F).value p‖^2)=
      (fun p=>repulsionWeight p.1*‖F.value p‖^2)∘labelJointMeasurable e n:=by
    funext p
    change repulsionWeight p.1*‖labelSpinIso e q (F.value (labelJointChart e n p))‖^2=_
    rw [LinearIsometryEquiv.norm_map,label_joint_chart_apply]
    simp only [Function.comp_apply,label_joint_measurable_apply,relabel_repulsion_weight]
  rw [H]
  exact (label_joint_measurable_preserving e n).integral_comp (labelJointMeasurable e n).measurableEmbedding (fun p=>repulsionWeight p.1*‖F.value p‖^2)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.relabel_mass_exact
#print axioms NeutralFrohlichFock.relabel_kinetic_exact
#print axioms NeutralFrohlichFock.relabel_repulsion_exact
