import LondonActualManyBoundedCoulomb
import LondonActualManyProductCoreDensity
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

/-- Every vector of the actual completed many-body Dirichlet core has
vanishing scalar mass outside each physical localization ball, proved
by closure in the actual L² graph. -/
theorem actual_london_many_dirichlet_zero_exterior (ℓ:S→ℝ)(u:LondonManyCovariantGraph μ S)
    (hu:u∈londonManyDirichlet μ ℓ):
    ∀ᵐx ∂londonManyMeasure μ S,∀i:S,ℓ i≤‖x i‖→u.1 x=0:=by
  rw [ae_all_iff]
  intro i
  let ν:=londonManyMeasure μ S
  let B:Set (S→E):={x|ℓ i≤‖x i‖}
  let χ:=B.indicator (fun _:S→E=>(1:ℝ))
  have hχ:Measurable χ:=measurable_const.indicator (measurableSet_le measurable_const ((measurable_pi_apply i).norm))
  have hχB(x:S→E):|χ x|≤1:=by
    by_cases hx:x∈B <;> simp [χ,hx]
  let M:Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 ν:=londonBoundedScalarCLM ν χ hχ zero_le_one hχB
  let Q:Set (LondonManyCovariantGraph μ S):={p|M p.1=0}
  have hQ:IsClosed Q:=isClosed_eq (M.continuous.comp continuous_fst) continuous_const
  let G:=londonManyCoreGraph μ ℓ
  have hRange:(LinearMap.range G:Set (LondonManyCovariantGraph μ S))⊆Q:=by
    intro p hp
    obtain ⟨f,rfl⟩:=hp
    obtain ⟨r,hr,hR⟩:=f.2.2
    change M (G f).1=0
    apply Lp.ext
    have hMass:∀ᵐx ∂ν,(G f).1 x=(f:((S→E)→ℝ)) x:=
      ((london_many_core_contDiff ℓ f).continuous.memLp_of_hasCompactSupport (london_many_core_compact ℓ f)).coeFn_toLp
    have hMult:∀ᵐx ∂ν,M (G f).1 x=χ x*(G f).1 x:=
      (london_bounded_scalar_multiplier_memLp ν χ hχ zero_le_one hχB (G f).1).coeFn_toLp
    filter_upwards [hMass,hMult,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=ν)] with x hx hm hz
    rw [hm,hx,hz,Pi.zero_apply]
    by_cases h:x∈B
    · have h':ℓ i≤‖x i‖:=h
      simp [hR x i ((hr i).le.trans h')]
    · simp [χ,h]
  have hMu:M u.1=0:=closure_minimal hRange hQ hu
  have hMult:∀ᵐx ∂ν,M u.1 x=χ x*u.1 x:=
    (london_bounded_scalar_multiplier_memLp ν χ hχ zero_le_one hχB u.1).coeFn_toLp
  filter_upwards [hMult,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=ν)] with x hx hz
  intro h
  have hB:x∈B:=h
  rw [hMu,hz,Pi.zero_apply,show χ x=1 by unfold χ;rw [indicator_of_mem hB],one_mul] at hx
  exact hx.symm

/-- The exact shifted sum of site kinetic/shell forms is continuous on
the genuine covariant graph. No unbounded interaction is hidden in this
closure argument. -/
theorem actual_london_many_neutral_diagonal_continuous (W:S→E→ℝ)(hW:∀i,Measurable (W i))(δ:S→ℝ)(hδ:∀i,0≤δ i)
    (hB:∀i x,0≤W i x ∧ W i x≤δ i)(e:S→ℝ):
    Continuous (fun u:LondonManyCovariantGraph μ S=>londonManyNeutralBilinear μ W hW δ hδ hB e u u):=by
  unfold londonManyNeutralBilinear
  apply continuous_finset_sum
  intro i _
  have hD:Continuous (fun u:LondonManyCovariantGraph μ S=>u.2 i):=(continuous_apply i).comp continuous_snd
  have hM:Continuous (fun u:LondonManyCovariantGraph μ S=>londonManyShellWeight μ i (W i) (hW i) (hδ i) (hB i) u.1):=
    (londonManyShellWeight μ i (W i) (hW i) (hδ i) (hB i)).continuous.comp continuous_fst
  exact ((continuous_const.mul (hD.inner hD)).sub (hM.inner hM)).sub (continuous_const.mul (continuous_fst.inner continuous_fst))

#print axioms actual_london_many_dirichlet_zero_exterior
#print axioms actual_london_many_neutral_diagonal_continuous
end
end LondonLower
