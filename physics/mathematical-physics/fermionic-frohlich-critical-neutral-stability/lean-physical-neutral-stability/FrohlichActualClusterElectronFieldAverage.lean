import FrohlichActualClusterFieldFactorRegularity
/-! Exact integration of the physical vertex against the complete
electronic permutation average, with the Coulomb slice singularity
handled by the actual local integrable kernel. -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {I:Type*}[Fintype I][DecidableEq I]

theorem cluster_coulomb_slice_integrable (φ:(I→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(X:I→PhysSpace)(i:I):
    Integrable (fun y=>physicalCoulombField (X i) y*φ (X,y)) volume:=by
  obtain ⟨C,hC,hb,_⟩:=compact_test_bounds_generic φ hφ hc
  obtain ⟨R,hR⟩:=hc.isCompact.isBounded.subset_closedBall (0:(I→PhysSpace)×PhysSpace)
  let M:=2*max 0 R+1
  have hM:0<M:=by unfold M;positivity
  let B:PhysSpace→ℝ:=(closedBall (0:PhysSpace) M).indicator (fun z=>C*physicalCoulombField 0 z)
  have hB:Integrable B volume:=(integrable_indicator_iff measurableSet_closedBall).2 ((physical_coulomb_unit_core_integrable M hM).const_mul C)
  have hF:AEStronglyMeasurable (fun z=>physicalCoulombField 0 z*φ (X,z+X i)) volume:=by
    have hf:Measurable (physicalCoulombField 0):=by unfold physicalCoulombField;fun_prop
    exact hf.aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdom:∀ᵐ z∂(volume:Measure PhysSpace),‖physicalCoulombField 0 z*φ (X,z+X i)‖≤B z:=by
    apply Eventually.of_forall
    intro z
    by_cases hz:z∈closedBall (0:PhysSpace) M
    · rw [show B z=C*physicalCoulombField 0 z from indicator_of_mem hz _,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤physicalCoulombField 0 z by unfold physicalCoulombField;positivity),mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (by unfold physicalCoulombField;positivity)
    · have hzero:φ (X,z+X i)=0:=by
        by_contra H
        have HH:=hR (subset_tsupport _ H)
        rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at HH
        have hXi:‖X i‖≤‖X‖:=norm_le_pi_norm X i
        have hzz:‖z‖≤‖z+X i‖+‖X i‖:=by simpa using norm_sub_le (z+X i) (X i)
        apply hz
        rw [mem_closedBall,dist_zero_right]
        unfold M
        linarith only [HH.1,HH.2,hXi,hzz,le_max_right 0 R]
      rw [show B z=0 from indicator_of_notMem hz _,hzero,mul_zero,norm_zero]
  have hI:=hB.mono' hF hdom
  let e:=MeasurableEquiv.addRight (X i)
  have he:MeasurePreserving e (volume:Measure PhysSpace) volume:=measurePreserving_add_right volume _
  have H:(fun z=>physicalCoulombField 0 z*φ (X,z+X i))=
      (fun y=>physicalCoulombField (X i) y*φ (X,y))∘e:=by
    funext z
    simp [e,physicalCoulombField]
  rw [H] at hI
  exact (he.integrable_comp_emb e.measurableEmbedding).1 hI

def clusterVertexIntegral (φ:(I→PhysSpace)×PhysSpace→ℝ):ℝ:=
  ∫X,∑i:I,∫y,physicalCoulombField (X i) y*φ (X,y) ∂volume ∂particleVolume I

theorem cluster_vertex_perm_integral (φ:(I→PhysSpace)×PhysSpace→ℝ)(π:Equiv.Perm I):
    clusterVertexIntegral (fun p=>φ (p.1∘π,p.2))=clusterVertexIntegral φ:=by
  let e:=MeasurableEquiv.piCongrLeft (fun _:I=>PhysSpace) π.symm
  have he:MeasurePreserving e (particleVolume I) (particleVolume I):=by
    rw [particleVolume_eq_volume]
    exact volume_measurePreserving_piCongrLeft _ _
  have hp(X:I→PhysSpace):e X=X∘π:=by
    funext i
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:I=>PhysSpace) π.symm X (π i)
  unfold clusterVertexIntegral
  have H(X:I→PhysSpace):
      (∑i:I,∫y,physicalCoulombField (X i) y*φ (X∘π,y))=
      ∑i:I,∫y,physicalCoulombField ((e X) i) y*φ (e X,y):=by
    rw [hp]
    exact (Equiv.sum_comp π (fun i=>∫y,physicalCoulombField (X i) y*φ (X∘π,y))).symm
  simp_rw [H]
  exact he.integral_comp e.measurableEmbedding (fun X:I→PhysSpace=>∑i:I,∫y,physicalCoulombField (X i) y*φ (X,y))

theorem cluster_vertex_perm_integrable (φ:(I→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)
    (π:Equiv.Perm I)(i:I):
    Integrable (fun X=>∫y,physicalCoulombField (X i) y*φ (X∘π,y)) (particleVolume I):=by
  let e:=MeasurableEquiv.piCongrLeft (fun _:I=>PhysSpace) π.symm
  have he:MeasurePreserving e (particleVolume I) (particleVolume I):=by
    rw [particleVolume_eq_volume]
    exact volume_measurePreserving_piCongrLeft _ _
  have hp(X:I→PhysSpace):e X=X∘π:=by
    funext i
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:I=>PhysSpace) π.symm X (π i)
  have H:(fun X=>∫y,physicalCoulombField (X i) y*φ (X∘π,y))=
    (fun X=>∫y,physicalCoulombField (X (π.symm i)) y*φ (X,y))∘e:=by
    funext X
    rw [Function.comp_apply,hp]
    simp
  rw [H]
  exact (he.integrable_comp_emb e.measurableEmbedding).2 (fixed_any_particle_coulomb_expectation_integrable φ hφ hc _)

theorem cluster_vertex_average_integral (φ:(I→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(c:ℝ):
    clusterVertexIntegral (fun p=>(c/(Fintype.card (Equiv.Perm I):ℝ))*∑π:Equiv.Perm I,φ (p.1∘π,p.2))=
      c*clusterVertexIntegral φ:=by
  let d:=c/(Fintype.card (Equiv.Perm I):ℝ)
  unfold clusterVertexIntegral
  have H(X:I→PhysSpace)(i:I):
      (∫y,physicalCoulombField (X i) y*(d*∑π:Equiv.Perm I,φ (X∘π,y)))=
        d*∑π:Equiv.Perm I,∫y,physicalCoulombField (X i) y*φ (X∘π,y):=by
    have He:(fun y=>physicalCoulombField (X i) y*(d*∑π:Equiv.Perm I,φ (X∘π,y)))=
      fun y=>d*(∑π:Equiv.Perm I,physicalCoulombField (X i) y*φ (X∘π,y)):=by
      funext y
      rw [←Finset.mul_sum]
      ring
    rw [He,integral_const_mul,integral_finset_sum _]
    intro π _
    have H:=cluster_coulomb_slice_integrable φ hφ hc (X∘π) (π.symm i)
    simpa using H
  change (∫X,∑i:I,∫y,physicalCoulombField (X i) y*(d*∑π:Equiv.Perm I,φ (X∘π,y)) ∂volume ∂particleVolume I)=_
  simp_rw [H,←Finset.mul_sum]
  rw [integral_const_mul]
  have H2(X:I→PhysSpace):
    (∑i:I,∑π:Equiv.Perm I,∫y,physicalCoulombField (X i) y*φ (X∘π,y))=
      ∑π:Equiv.Perm I,∑i:I,∫y,physicalCoulombField (X i) y*φ (X∘π,y):=Finset.sum_comm
  simp_rw [H2]
  rw [integral_finset_sum _ (fun π _=>integrable_finset_sum _ (fun i _=>cluster_vertex_perm_integrable φ hφ hc π i))]
  have H3(π:Equiv.Perm I):
      (∫X,∑i:I,∫y,physicalCoulombField (X i) y*φ (X∘π,y) ∂volume ∂particleVolume I)=clusterVertexIntegral φ:=
    cluster_vertex_perm_integral φ π
  simp_rw [H3,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hC:(Fintype.card (Equiv.Perm I):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm I)).ne'
  unfold d
  rw [show (∫X,∑i:I,∫y,physicalCoulombField (X i) y*φ (X,y) ∂volume ∂particleVolume I)=clusterVertexIntegral φ from rfl]
  field_simp [hC]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_vertex_average_integral
