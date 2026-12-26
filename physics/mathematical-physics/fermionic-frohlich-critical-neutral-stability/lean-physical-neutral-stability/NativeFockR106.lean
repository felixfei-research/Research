import NativeFockR105

/-! Original finite-Fock physical-form integrability from actual
smooth compact sector functions. No independent kinetic,
number expectation, or Coulomb scalar integrability premise. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U:Type*}[NormedAddCommGroup U][NormedSpace ℝ U][FiniteDimensional ℝ U]
  [MeasureSpace U][BorelSpace U][IsFiniteMeasureOnCompacts (volume:Measure U)][SFinite (volume:Measure U)]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem compact_joint_energy_integrable {n:ℕ}(F:U×Sector n→E)
    (hF:Continuous F)(hc:HasCompactSupport F):
    Integrable (fun X=>sectorEnergy (fun z=>F (X,z))) volume := by
  have hI:Integrable (fun q:U×Sector n=>‖F q‖^2) ((volume:Measure U).prod (ν n)) := by
    have Hc:HasCompactSupport (fun q:U×Sector n=>‖F q‖^2):=by
      apply HasCompactSupport.of_support_subset_isCompact hc
      intro q hq
      by_contra H
      have hz:F q=0:=by by_contra hh;exact H (subset_tsupport _ hh)
      exact hq (by simp [hz])
    exact (hF.norm.pow 2).integrable_of_hasCompactSupport Hc
  exact hI.integral_prod_left

theorem compact_joint_partial_energy_integrable {n:ℕ}(F:U×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(w:U):
    Integrable (fun X=>sectorEnergy (jointPartial F X w)) volume := by
  let G:U×Sector n→E:=fun q=>fderiv ℝ F q (w,0)
  have hG:Continuous G := (hF.continuous_fderiv le_rfl).clm_apply continuous_const
  have hGc:HasCompactSupport G:=by
    apply HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ)
    intro q hq
    by_contra H
    have hz:fderiv ℝ F q=0:=by by_contra hh; exact H (subset_tsupport _ hh)
    exact hq (by simp [G,hz])
  exact compact_joint_energy_integrable G hG hGc

theorem continuousAt_finite_sum_local {V:Type*}[TopologicalSpace V] {j:Type*}
    (s:Finset j)(F:j→V→ℝ)(x:V)(h:∀ i∈s,ContinuousAt (F i) x):
    ContinuousAt (fun y=>∑ i∈s,F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : V=>(0:ℝ)) x)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

theorem core_kinetic_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>physicalLocalKinetic K (coreElectronicPartial ψ X)) (particleVolume ι) := by
  unfold physicalLocalKinetic finiteFockEnergy coreElectronicPartial
  rw [particleVolume_eq_volume]
  exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>
    integrable_finset_sum _ (fun n hn=>compact_joint_partial_energy_integrable (ψ n)
      (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _)))

theorem core_number_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>unshiftedNumberActual K (fun n z=>ψ n (X,z))) (particleVolume ι) := by
  unfold unshiftedNumberActual
  rw [particleVolume_eq_volume]
  exact integrable_finset_sum _ (fun n hn=>
    (compact_joint_energy_integrable (ψ (n+1))
      (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))).continuous (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))).const_mul _)

theorem core_mass_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (jointFockMass K ψ) (particleVolume ι) := by
  have H:=actual_fock_mass_C1 K ψ hs hc
  exact H.1.continuous.integrable_of_hasCompactSupport H.2.1

theorem cutoff_weighted_mass_integrable (P W:(ι→PhysSpace)→ℝ)
    (hP:Continuous P)(hc:HasCompactSupport P)
    (hW:∀ X∈tsupport P,ContinuousAt W X):
    Integrable (fun X=>W X*P X) (particleVolume ι) := by
  have hcont:Continuous (fun X=>W X*P X):=by
    rw [continuous_iff_continuousAt]
    intro X
    by_cases HX:X∈tsupport P
    · exact (hW X HX).mul hP.continuousAt
    · have H:(fun X=>W X*P X)=ᶠ[𝓝 X] (fun _=>0):=by
        filter_upwards [(isClosed_tsupport P).isOpen_compl.mem_nhds (show X∈(tsupport P)ᶜ from HX)] with Y hY
        have hY0:P Y=0:=by by_contra hh;exact hY (subset_tsupport _ hh)
        simp [hY0]
      exact continuousAt_const.congr_of_eventuallyEq H
  have hcomp:HasCompactSupport (fun X=>W X*P X):=by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro X HX
    by_contra H
    have h0:P X=0:=by by_contra hh;exact H (subset_tsupport _ hh)
    exact HX (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hcomp

theorem core_repulsion_integrable (P:(ι→PhysSpace)→ℝ)(hP:Continuous P)(hc:HasCompactSupport P)
    (hfree:∀ X∈tsupport P,Function.Injective X):
    Integrable (fun X=>(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*P X) (particleVolume ι) := by
  apply cutoff_weighted_mass_integrable P _ hP hc
  intro X HX
  apply continuousAt_finite_sum_local
  intro i _
  apply continuousAt_finite_sum_local
  intro j hj
  exact ((continuous_apply i).dist (continuous_apply j)).continuousAt.inv₀
    (dist_ne_zero.mpr ((hfree X HX).ne (Ne.symm (Finset.mem_erase.mp hj).1)))

theorem core_radius_cost_integrable (P:(ι→PhysSpace)→ℝ)(hP:Continuous P)(hc:HasCompactSupport P)
    (hfree:∀ X∈tsupport P,Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    Integrable (fun X=>frameRadiusCost X c0 α*P X) (particleVolume ι) := by
  apply cutoff_weighted_mass_integrable P _ hP hc
  intro X HX
  unfold frameRadiusCost
  apply continuousAt_finite_sum_local
  intro i _
  have H: LipschitzWith (⟨1/2,by norm_num⟩:ℝ≥0) (physicalRadius c0 α i) :=
    LipschitzWith.of_dist_le_mul fun X Y=>by
      rw [Real.dist_eq,dist_eq_norm]
      exact (physical_radius_lipschitz c0 α i X Y).trans_eq (by norm_num;ring)
  exact H.continuous.continuousAt.inv₀ (ne_of_gt (actual_short_frame_radius_pos X (hfree X HX) c0 α hc0 hα i))

theorem core_original_physical_form_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hfree:∀ X∈tsupport (jointFockMass K ψ),Function.Injective X)(α:ℝ):
    Integrable (fun X=>originalPhysicalForm K ψ X α) (particleVolume ι) := by
  have H:=actual_fock_mass_C1 K ψ hs hc
  have D:=actual_finite_joint_density_C1 K ψ hs hc
  have ht:=core_kinetic_integrable K ψ hs hc
  have hn:=core_number_integrable K ψ hs hc
  have hf:Integrable (fun X=>Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))) (particleVolume ι):=
    (integrable_finset_sum _ (fun i _=>physical_coulomb_expectation_integrable (finiteDensityJoint K ψ) D.1 D.2 i)).const_mul _
  have hr:=core_repulsion_integrable (jointFockMass K ψ) H.1.continuous H.2.1 hfree
  unfold originalPhysicalForm
  simp_rw [mul_assoc]
  exact ((ht.add hn).add hf).add (hr.const_mul α)

end NeutralFrohlichFock
