import LondonActualManyCoreGraphBound
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Exact neutral pair potential on the physical site supports, extended
as zero outside the safe pair of localization balls. -/
def londonManyPairCutoff (y:S→E)(ℓ:S→ℝ)(i j:S)(x:S→E):ℝ:=
  if i=j then 0 else if ‖x i‖≤ℓ i ∧ ‖x j‖≤ℓ j then
    londonNeutralPairPotential (y i-y j) (x i) (x j) else 0

lemma london_many_pair_cutoff_measurable (y:S→E)(ℓ:S→ℝ)(i j:S):Measurable (londonManyPairCutoff y ℓ i j):=by
  unfold londonManyPairCutoff
  by_cases h:i=j
  · simp [h]
  · simp only [if_neg h]
    apply Measurable.ite
    · exact (measurableSet_le ((measurable_pi_apply i).norm) measurable_const).inter
        (measurableSet_le ((measurable_pi_apply j).norm) measurable_const)
    · unfold londonNeutralPairPotential
      fun_prop
    · exact measurable_const

lemma london_many_pair_cutoff_bound (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)(i j:S)(x:S→E):
    |londonManyPairCutoff y ℓ i j x|≤8*(dist (y i) (y j))⁻¹:=by
  unfold londonManyPairCutoff
  by_cases h:i=j
  · simp [h]
  · rw [if_neg h]
    by_cases hB:‖x i‖≤ℓ i ∧ ‖x j‖≤ℓ j
    · rw [if_pos hB]
      have hp:0<‖y i-y j‖:=by simpa [dist_eq_norm] using hSep i j h
      rw [dist_eq_norm]
      exact london_neutral_pair_uniform_kernel_bound _ _ _ hp
        (hB.1.trans (by simpa [dist_eq_norm] using hSmall i j h))
        (hB.2.trans (by simpa [dist_comm (y j),dist_eq_norm] using hSmall j i (Ne.symm h)))
    · simp [hB,dist_nonneg]

def londonManyPairCutoffCLM (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)(i j:S):
    Lp ℝ 2 (londonManyMeasure μ S)→L[ℝ]Lp ℝ 2 (londonManyMeasure μ S):=
  londonBoundedScalarCLM _ (londonManyPairCutoff y ℓ i j) (london_many_pair_cutoff_measurable y ℓ i j)
    (by positivity) (london_many_pair_cutoff_bound y ℓ hSep hSmall i j)

def londonManyNeutralCoulomb (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)(u:Lp ℝ 2 (londonManyMeasure μ S)):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,⟪londonManyPairCutoffCLM μ y ℓ hSep hSmall i j u,u⟫_ℝ)

theorem actual_london_many_neutral_coulomb_continuous (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10):
    Continuous (londonManyNeutralCoulomb μ y ℓ hSep hSmall):=by
  unfold londonManyNeutralCoulomb
  apply continuous_const.mul
  apply continuous_finset_sum;intro i _
  apply continuous_finset_sum;intro j _
  exact (londonManyPairCutoffCLM μ y ℓ hSep hSmall i j).continuous.inner continuous_id

/-- The bounded form is exactly the genuine untruncated pair Coulomb
energy on any physical product-supported L² mass, without a residual
boundary or cutoff error. -/
theorem actual_london_many_neutral_coulomb_readout (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)
    (u:Lp ℝ 2 (londonManyMeasure μ S))
    (hSupp:∀ᵐx ∂londonManyMeasure μ S,∀i:S,ℓ i≤‖x i‖→u x=0):
    londonManyNeutralCoulomb μ y ℓ hSep hSmall u=
      (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
        ∫x:S→E,londonNeutralPairPotential (y i-y j) (x i) (x j)*(u x)^2 ∂londonManyMeasure μ S):=by
  unfold londonManyNeutralCoulomb
  congr 1
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  let V:=londonManyPairCutoff y ℓ i j
  let M:=londonManyPairCutoffCLM μ y ℓ hSep hSmall i j
  have hM:∀ᵐx ∂londonManyMeasure μ S,M u x=V x*u x:=
    (london_bounded_scalar_multiplier_memLp _ V (london_many_pair_cutoff_measurable y ℓ i j)
      (show 0≤8*(dist (y i) (y j))⁻¹ by positivity) (london_many_pair_cutoff_bound y ℓ hSep hSmall i j) u).coeFn_toLp
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm]
  by_cases h:i=j
  · rw [if_pos h,←integral_zero]
    apply integral_congr_ae
    filter_upwards [hM] with x hx
    change u x*M u x=0
    rw [hx]
    simp [V,londonManyPairCutoff,h]
  · rw [if_neg h]
    apply integral_congr_ae
    filter_upwards [hM,hSupp] with x hx hs
    rw [hx]
    by_cases hB:‖x i‖≤ℓ i ∧ ‖x j‖≤ℓ j
    · simp [V,londonManyPairCutoff,h,hB];ring
    · push_neg at hB
      by_cases hi:ℓ i≤‖x i‖
      · simp [hs i hi]
      · have hj:ℓ j≤‖x j‖:=(hB (le_of_not_ge hi)).le
        simp [hs j hj]

variable (I:S→Type*)[∀i,Fintype (I i)][∀i,DecidableEq (I i)]

/-- Exact finite tensor readout from the genuine continuous Coulomb form
to the original finite physical Coulomb energy. -/
theorem actual_london_many_finite_coulomb_readout (y:S→E)(ℓ:S→ℝ)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)
    (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)
    (hU:∀i j,u i j∈londonAtomicDirichlet μ (ℓ i))(v:LondonTensorH I)
    (hWave:∀ᵐx ∂londonManyMeasure μ S,(londonManyFiniteTensorGraph μ I u v).1 x=
      londonTensorProductWave μ (fun i=>Option (I i)) (fun i j=>(u i j).1) v x):
    londonManyNeutralCoulomb μ y ℓ hSep hSmall (londonManyFiniteTensorGraph μ I u v).1=
      londonTensorPhysicalCoulombEnergy μ I (fun i j=>(u i j).1) y v:=by
  let ψ:=londonTensorProductWave μ (fun i=>Option (I i)) (fun i j=>(u i j).1) v
  have hLoc:∀ᵐx ∂londonManyMeasure μ S,∀i:S,∀j:Option (I i),ℓ i≤‖x i‖→(u i j).1 (x i)=0:=by
    rw [ae_all_iff];intro i;rw [ae_all_iff];intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (actual_london_dirichlet_zero_exterior μ _ _ (hU i j))
  have hSupp:∀ᵐx ∂londonManyMeasure μ S,∀i:S,ℓ i≤‖x i‖→(londonManyFiniteTensorGraph μ I u v).1 x=0:=by
    filter_upwards [hWave,hLoc] with x hx hL
    intro i hi
    rw [hx]
    unfold londonTensorProductWave
    apply Finset.sum_eq_zero;intro c _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hL i (c i) hi),mul_zero]
  rw [actual_london_many_neutral_coulomb_readout μ y ℓ hSep hSmall _ hSupp]
  unfold londonTensorPhysicalCoulombEnergy
  congr 1
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases h:i=j
  · simp [h]
  · simp only [if_neg h]
    apply integral_congr_ae
    filter_upwards [hWave] with x hx
    rw [hx]

#print axioms actual_london_many_neutral_coulomb_readout
#print axioms actual_london_many_finite_coulomb_readout
end
end LondonLower
