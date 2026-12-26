import NativeFockR104

/-! Uniform pair separation and field window are automatic on
collision-free compact mass support. Genuine inverse-square field
expectations are continuous, compact-supported, and integrable. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem compact_collisionfree_core_windows (P:(ι→PhysSpace)→ℝ)(hc:HasCompactSupport P)
    (hfree:∀ X∈tsupport P,Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    ∃ δ S:ℝ,0<δ ∧ 0<S ∧
      (∀ X∈tsupport P,∀ i j:ι,i≠j→4*δ≤dist (X i) (X j)) ∧
      (∀ X∈tsupport P,∀ i:ι,‖X i‖+globalRadius c0 α≤S/4) := by
  have hpair(i j:ι)(hij:i≠j):∃ b>0,∀ X∈tsupport P,b≤dist (X i) (X j):=by
    by_cases hne:(tsupport P).Nonempty
    · obtain ⟨X,hX,hmin⟩:=hc.isCompact.exists_isMinOn hne
        (show ContinuousOn (fun X:ι→PhysSpace=>dist (X i) (X j)) (tsupport P) from
          ((continuous_apply i).dist (continuous_apply j)).continuousOn)
      exact ⟨dist (X i) (X j),dist_pos.mpr ((hfree X hX).ne hij),fun Y hY=>hmin hY⟩
    · exact ⟨1,zero_lt_one,fun X hX=>(hne ⟨X,hX⟩).elim⟩
  let b(i j:ι):ℝ:=if h:i≠j then Classical.choose (hpair i j h) else 1
  have hb(i j:ι):0<b i j:=by
    unfold b;split
    · exact (Classical.choose_spec (hpair i j ‹i≠j›)).1
    · exact zero_lt_one
  let d:ℝ:=Finset.univ.inf' Finset.univ_nonempty (fun i:ι=>Finset.univ.inf' Finset.univ_nonempty (b i))
  have hd:0<d:=by
    unfold d
    rw [Finset.lt_inf'_iff]
    intro i _
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hb i j
  obtain ⟨R,hR⟩:=hc.isCompact.isBounded.subset_closedBall (0:ι→PhysSpace)
  let S:=4*(max 0 R+globalRadius c0 α+1)
  have hG:=globalRadius_pos hc0 hα
  refine ⟨d/4,S,by positivity,by unfold S;positivity,?_,?_⟩
  · intro X hX i j hij
    have hb':b i j≤dist (X i) (X j):=by
      unfold b;rw [dif_pos hij]
      exact (Classical.choose_spec (hpair i j hij)).2 X hX
    have hd':d≤b i j:=le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.inf'_le _ (Finset.mem_univ j))
    linarith
  · intro X hX i
    have H:=hR hX
    rw [mem_closedBall,dist_zero_right] at H
    have hi:‖X i‖≤‖X‖:=by simpa using dist_le_pi_dist X (0:ι→PhysSpace) i
    unfold S
    linarith [le_max_right 0 R]

theorem physical_coulomb_expectation_integrable (φ:(ι→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(i:ι):
    Integrable (fun X=>∫ y,physicalCoulombField (X i) y*φ (X,y)) (particleVolume ι) := by
  obtain ⟨C,hC,hb,_⟩:=compact_test_bounds_generic φ hφ hc
  obtain ⟨R,hR⟩:=hc.isCompact.isBounded.subset_closedBall (0:(ι→PhysSpace)×PhysSpace)
  let M:=2*max 0 R+1
  have hM:0<M:=by unfold M;positivity
  let G:=fun X:ι→PhysSpace=>∫ z,physicalCoulombField 0 z*φ (X,z+X i)
  have h0 (X:ι→PhysSpace): (∫ y,physicalCoulombField (X i) y*φ (X,y))=G X := by
    unfold G
    have h:=integral_sub_right_eq_self (μ:=(volume:Measure PhysSpace))
      (fun z=>physicalCoulombField 0 z*φ (X,z+X i)) (X i)
    simpa [physicalCoulombField,sub_add_cancel] using h
  let B:PhysSpace→ℝ:=(closedBall (0:PhysSpace) M).indicator (fun z=>C*physicalCoulombField 0 z)
  have hB:Integrable B volume:=by
    rw [show B=(closedBall (0:PhysSpace) M).indicator (fun z=>C*physicalCoulombField 0 z) from rfl,
      integrable_indicator_iff measurableSet_closedBall]
    exact (physical_coulomb_unit_core_integrable M hM).const_mul C
  have hF:∀ X:ι→PhysSpace,AEStronglyMeasurable (fun z=>physicalCoulombField 0 z*φ (X,z+X i)) volume:=by
    intro X
    have hf:Measurable (physicalCoulombField 0):=by unfold physicalCoulombField;fun_prop
    exact hf.aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdom:∀ X:ι→PhysSpace,∀ᵐ z∂(volume:Measure PhysSpace),‖physicalCoulombField 0 z*φ (X,z+X i)‖≤B z:=by
    intro X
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
        have hXi:‖X i‖≤‖X‖:=by simpa using dist_le_pi_dist X (0:ι→PhysSpace) i
        have hzz:‖z‖≤‖z+X i‖+‖X i‖:=by simpa using norm_sub_le (z+X i) (X i)
        apply hz
        rw [mem_closedBall,dist_zero_right]
        unfold M
        linarith only [HH.1,HH.2,hXi,hzz,le_max_right 0 R]
      rw [show B z=0 from indicator_of_notMem hz _,hzero,mul_zero,norm_zero]
  have hcont:Continuous G := continuous_of_dominated hF hdom hB
    (Eventually.of_forall fun z=>continuous_const.mul (hφ.continuous.comp (by fun_prop)))
  have hcompact:HasCompactSupport G:=by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
    intro X hX
    by_contra H
    have hz(z:PhysSpace):φ (X,z+X i)=0:=by
      by_contra hh
      exact H ⟨_,subset_tsupport _ hh,rfl⟩
    exact hX (by simp [G,hz])
  simp_rw [h0]
  exact hcont.integrable_of_hasCompactSupport hcompact

end NeutralFrohlichFock
