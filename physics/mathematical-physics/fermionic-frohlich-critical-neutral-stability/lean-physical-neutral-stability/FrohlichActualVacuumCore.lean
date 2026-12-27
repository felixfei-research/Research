import FrohlichActualNeutralSpectralLower

/-! An actual nonzero normalized-trial source for every positive spin
multiplicity and finite positive electron count. A compact smooth
Slater polynomial, in the physical vacuum sector, is nonzero at an
explicit configuration. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n

def vacuumNode (i:ι):ℝ:=(Fintype.equivFin ι i).val

theorem vacuum_node_injective : Function.Injective (vacuumNode (ι:=ι)):=by
  intro i j h
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  unfold vacuumNode at h
  exact_mod_cast h

def vacuumLagrange (j:ι)(t:ℝ):ℝ:=
  ∏ k∈Finset.univ.erase j,(t-vacuumNode k)/(vacuumNode j-vacuumNode k)

theorem vacuum_lagrange_node (i j:ι):
    vacuumLagrange j (vacuumNode i)=if i=j then 1 else 0:=by
  unfold vacuumLagrange
  split_ifs with h
  · subst j
    apply Finset.prod_eq_one
    intro k hk
    apply div_self
    exact sub_ne_zero.mpr (fun hh=>(Finset.mem_erase.mp hk).1 (vacuum_node_injective hh).symm)
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    simp

def vacuumSlaterMatrix (X:ι→PhysSpace):Matrix ι ι ℝ:=
  fun i j=>vacuumLagrange j (X i 0)

def vacuumSlater (X:ι→PhysSpace):ℝ:=(vacuumSlaterMatrix X).det

theorem vacuum_slater_smooth:
    ContDiff ℝ 1 (vacuumSlater (ι:=ι)):=by
  unfold vacuumSlater
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro π _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  unfold vacuumSlaterMatrix vacuumLagrange
  apply contDiff_prod
  intro k _
  apply ContDiff.div_const
  apply ContDiff.sub _ contDiff_const
  exact (EuclideanSpace.proj (0:Fin 3)).contDiff.comp (contDiff_apply ℝ PhysSpace (π i))

theorem vacuum_slater_swap (X:ι→PhysSpace)(i j:ι)(h:i≠j):
    vacuumSlater (X∘Equiv.swap i j)=-vacuumSlater X:=by
  unfold vacuumSlater
  change ((vacuumSlaterMatrix X).submatrix (Equiv.swap i j) id).det=-_
  rw [Matrix.det_permute,Equiv.Perm.sign_swap h]
  simp

def vacuumConfiguration (ι:Type*)[Fintype ι][DecidableEq ι]:PhysicalJointSpace ι 0:=
  (fun i=>EuclideanSpace.single 0 (vacuumNode i),0)

theorem vacuum_slater_configuration:
    vacuumSlater (vacuumConfiguration ι).1=1:=by
  unfold vacuumSlater
  have H:vacuumSlaterMatrix (vacuumConfiguration ι).1=(1:Matrix ι ι ℝ):=by
    ext i j
    simp [vacuumSlaterMatrix,vacuumConfiguration,EuclideanSpace.single_apply,vacuum_lagrange_node,Matrix.one_apply]
  rw [H,Matrix.det_one]

def vacuumRadius (ι:Type*)[Fintype ι][DecidableEq ι]:ℝ:=
  physicalJointRadiusSq (vacuumConfiguration ι)+1

theorem vacuum_radius_pos:0<vacuumRadius ι:=by
  unfold vacuumRadius physicalJointRadiusSq
  positivity

def vacuumTrialScalar (p:PhysicalJointSpace ι 0):ℝ:=
  physicalJointBump (vacuumRadius ι) p * vacuumSlater p.1

theorem vacuum_trial_scalar_pos:
    0<vacuumTrialScalar (vacuumConfiguration ι):=by
  unfold vacuumTrialScalar
  rw [vacuum_slater_configuration,mul_one]
  unfold physicalJointBump vacuumRadius
  let x:=physicalJointRadiusSq (vacuumConfiguration ι)
  have hx:0≤x:=by unfold x physicalJointRadiusSq;positivity
  apply Real.smoothTransition.pos_of_pos
  apply sub_pos.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos (by linarith :0<x+1))).2
  nlinarith [sq_nonneg x]

def vacuumTrialValue (q:ℕ)(p:PhysicalJointSpace ι 0):ComplexSpinTensor ι q:=
  WithLp.toLp 2 (fun _ => (vacuumTrialScalar p:ℂ))

theorem vacuum_trial_apply (q:ℕ)(p:PhysicalJointSpace ι 0)(s:ι→Fin q):
    vacuumTrialValue q p s=(vacuumTrialScalar p:ℂ):=rfl

theorem vacuum_trial_smooth (q:ℕ):ContDiff ℝ 1 (vacuumTrialValue (ι:=ι) q):=by
  apply contDiff_piLp' (p:=2)
  intro s
  simp only [vacuum_trial_apply]
  apply Complex.ofRealCLM.contDiff.comp
  exact (physical_joint_bump_smooth _).mul (vacuum_slater_smooth.comp contDiff_fst)

theorem vacuum_trial_compact (q:ℕ):HasCompactSupport (vacuumTrialValue (ι:=ι) q):=by
  apply physical_vector_core_compact
  intro s
  apply HasCompactSupport.of_support_subset_isCompact (physical_joint_bump_compact (ι:=ι) (n:=0) _ (vacuum_radius_pos (ι:=ι)))
  intro p hp
  by_contra H
  have hz:physicalJointBump (vacuumRadius ι) p=0:=by
    by_contra hz
    exact H (subset_tsupport _ hz)
  exact hp (by simp [vacuum_trial_apply,vacuumTrialScalar,hz])

def vacuumPhysicalSectorTest (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ):
    PhysicalSectorTest ι q 0 where
  value:=vacuumTrialValue q
  smooth:=vacuum_trial_smooth q
  compact:=vacuum_trial_compact q
  fermionic:=by
    intro X t s i j hij
    simp only [vacuum_trial_apply,vacuumTrialScalar]
    have hB:physicalJointBump (vacuumRadius ι) (X∘Equiv.swap i j,t)=physicalJointBump (vacuumRadius ι) (X,t):=
      physical_joint_bump_perm _ (Equiv.swap i j) 1 (X,t)
    rw [hB,vacuum_slater_swap X i j hij,mul_neg,Complex.ofReal_neg]
  bosonic:=by
    intro X e z
    have h:(z∘e)=z:=Subsingleton.elim _ _
    rw [h]

theorem vacuum_physical_test_graph_ne_zero (hq:0<q):
    (vacuumPhysicalSectorTest ι q).graph.1≠0:=by
  let F:=vacuumPhysicalSectorTest ι q
  let μ:=physicalSectorMeasure ι 0
  intro h
  have H: (fun x=>F.value x)=ᵐ[μ] (fun _=>0):=by
    have H: (fun x=>F.graph.1 x)=ᵐ[μ] F.value:=(physical_sector_test_memLp F).1.coeFn_toLp
    rw [show F.graph.1=0 from h] at H
    exact H.symm.trans (by simp)
  have H':F.value=(fun _=>0):=(Continuous.ae_eq_iff_eq μ F.smooth.continuous continuous_zero).1 H
  let s:ι→Fin q:=fun _=>⟨0,hq⟩
  have hE:=congrArg (fun f=>f (vacuumConfiguration ι) s) H'
  change (vacuumTrialScalar (vacuumConfiguration ι):ℂ)=0 at hE
  exact (ne_of_gt vacuum_trial_scalar_pos) (Complex.ofReal_eq_zero.mp hE)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.vacuum_physical_test_graph_ne_zero
