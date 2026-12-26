import NativeFockR107
import NeutralFrohlichActualAllSingularIntegrability

/-! Actual sector Hilbert-valued electronic wavefunction: the norm
and each kinetic derivative are exactly the finite Fock densities.
This connects the earlier literal Voronoi conditional Hardy theorem
to the same wavefunctions used by the original Hamiltonian. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def sectorElectronicSlice {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(X:ι→PhysSpace):Lp E 2 (ν n) :=
  jointSliceL2 (μ:=ν n) F hF.continuous hc X

theorem sector_electronic_slice_C1 {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F):
    ContDiff ℝ 1 (sectorElectronicSlice F hF hc) :=
  jointSliceL2_contDiff (μ:=ν n) F hF hc

theorem sector_electronic_slice_norm {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(X:ι→PhysSpace):
    ‖sectorElectronicSlice F hF hc X‖^2=sectorEnergy (fun z=>F (X,z)) :=
  lp_sq_norm_actual_integral _ (joint_slice_memLp (μ:=ν n) F hF.continuous hc X)

theorem sector_electronic_slice_compact {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F):
    HasCompactSupport (sectorElectronicSlice F hF hc) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro X hX
  by_contra H
  have hz(z:Sector n):F (X,z)=0:=by
    by_contra h
    exact H ⟨_,subset_tsupport _ h,rfl⟩
  have hE:‖sectorElectronicSlice F hF hc X‖^2=0:=by
    rw [sector_electronic_slice_norm]
    simp [sectorEnergy,hz]
  have hnorm:‖sectorElectronicSlice F hF hc X‖=0:=by nlinarith [norm_nonneg (sectorElectronicSlice F hF hc X)]
  exact hX (norm_eq_zero.mp hnorm)

theorem electronic_direction_eq_probe (i:ι)(w:PhysSpace):
    electronicDirection i w=particleProbeInsertion i w := by
  funext j
  rw [particleProbeInsertion_apply]
  by_cases h:j=i
  · subst j; simp [electronicDirection]
  · simp [electronicDirection,Function.update_of_ne h,h]

theorem sector_electronic_slice_partial_norm {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(X:ι→PhysSpace)(i:ι)(w:PhysSpace):
    ‖actualParticlePartial (sectorElectronicSlice F hF hc) i w X‖^2=
      sectorEnergy (jointPartial F X (electronicDirection i w)) := by
  unfold actualParticlePartial sectorElectronicSlice
  rw [(jointSliceL2_hasFDerivAt (μ:=ν n) F hF hc X).fderiv,←electronic_direction_eq_probe]
  exact jointDerivativeCLM_norm (μ:=ν n) F hF hc X (electronicDirection i w)

def sectorSpinLT (F:(ι→PhysSpace)×Sector n→E)(hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(K q:ℝ):Prop :=
  let ψ:=sectorElectronicSlice F hF hc
  let hs:=sector_electronic_slice_C1 F hF hc
  let hcs:=sector_electronic_slice_compact F hF hc
  ∀ σ:Mask ι,∀ᵐ z∂particleVolume (AnchorIndex σ),0<scalarAnchorMass σ ψ z→
    (K/q^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate (scalarAnchorMass σ ψ z)
      (actualHilbertProbe σ ψ hs hcs z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ ψ z) (actualHilbertProbe σ ψ hs hcs z))

theorem sector_physical_nearest_hardy_from_spinLT {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(K q:ℝ)(hK:0<K)(hq:0<q)
    (hLT:sectorSpinLT F hF hc K q):
    hardyConstant (conditionalCapConstant K 516*physicalCapConstant) q (1/64)*
      (∫ X,(∑ i,(nearestSeparation X i)⁻¹^2)*sectorEnergy (fun z=>F (X,z)) ∂particleVolume ι)≤
      ∑ i,∑ l:Fin 3,∫ X,sectorEnergy (jointPartial F X (electronicDirection i (physBasis l))) ∂particleVolume ι := by
  let ψ:=sectorElectronicSlice F hF hc
  have hs:=sector_electronic_slice_C1 F hF hc
  have hcs:=sector_electronic_slice_compact F hF hc
  have h:=actual_physical_all_spin_nearest_hardy_from_LT ψ hs hcs K q hK hq hLT
  let μ:=stateMeasure (particleVolume ι) ψ
  have hAE:∀ᵐ X∂μ,Function.Injective X:=
    (withDensity_absolutelyContinuous (particleVolume ι) _).ae_le particleVolume_collision_free
  have he:(fun X=>totalPenalty (reciprocalSquareWeights X))=ᵐ[μ]
    (fun X=>∑ i,(nearestSeparation X i)⁻¹^2):=by
    filter_upwards [hAE] with X hx
    unfold totalPenalty
    exact Finset.sum_congr rfl (fun i _=>real_fullPenalty_eq_actual_nearest X hx i)
  change _*(∫ X,totalPenalty (reciprocalSquareWeights X) ∂μ)≤_ at h
  rw [integral_congr_ae he] at h
  have hMassMeas:=actualStateDensity_meas ψ hs
  have hEq:=stateMeasure_integral (particleVolume ι) ψ hMassMeas (fun X=>∑ i,(nearestSeparation X i)⁻¹^2)
  rw [hEq] at h
  unfold ψ at h
  simp_rw [sector_electronic_slice_norm,actualParticleKinetic,sector_electronic_slice_partial_norm] at h
  exact h

end NeutralFrohlichFock
