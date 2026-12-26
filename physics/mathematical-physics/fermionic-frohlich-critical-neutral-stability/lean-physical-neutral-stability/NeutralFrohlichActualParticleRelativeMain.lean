import NeutralFrohlichActualParticleRadius

/-! Combine the actual smooth physical particle Hardy form and the
actual disjoint short-frame estimate. No abstract probe data or
singular integrability/marginal premise remains. Physical realization
of the normalized conditional spin LT and weak Fock identities is
explicitly separate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_neutral_main_smooth_particles_from_LT_frames
    (c0 α Ch Cr Cs C K : ℝ) (q : ℕ)
    (hc0 : 0<c0) (hα : 0<α) (hCh : 0≤Ch) (hCr : 0≤Cr) (hCs : 0≤Cs)
    (hC1 : 16*Ch≤C) (hC2 : 4*Cr+Cs≤C) (hcap0 : C*c0≤1/4)
    (hK : 0<K) (hq : 0<q)
    (F : ∀ X : ι→PhysSpace, ActualShortFieldFrame (E:=E) volume X c0 α Ch Cr)
    (hψ : ContDiff ℝ 1 (fun X=>(F X).ψ)) (hc : HasCompactSupport (fun X=>(F X).ψ))
    (hNorm : (∫ X,‖(F X).ψ‖^2 ∂particleVolume ι)=1)
    (hp : ∀ X i j,‖(F X).p i j‖^2 =
      ‖actualParticlePartial (fun X=>(F X).ψ) i (physBasis j) X‖^2)
    (hLT : ∀ σ : Mask ι, ∀ᵐ z ∂particleVolume (AnchorIndex σ),
      0<scalarAnchorMass σ (fun X=>(F X).ψ) z →
      (K/(q:ℝ)^(2/3:ℝ))*(∫ y,aggregateMass
        (normalizedAggregate (scalarAnchorMass σ (fun X=>(F X).ψ) z)
        (actualHilbertProbe σ (fun X=>(F X).ψ) hψ hc z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ (fun X=>(F X).ψ) z)
        (actualHilbertProbe σ (fun X=>(F X).ψ) hψ hc z)))
    (hG : Integrable (fun X=>shiftedNumber volume (F X).g) (particleVolume ι))
    (hIc : Integrable (fun X=>commutatorCost volume (√α) (F X).p (F X).h (F X).g (F X).bd) (particleVolume ι))
    (hIr : Integrable (fun X=>residualCost volume (√α) (F X).ψ (F X).r (F X).g) (particleVolume ι))
    (H Comm Res scalar : ℝ)
    (hComm : |Comm|≤∫ X,commutatorCost volume (√α) (F X).p (F X).h (F X).g (F X).bd ∂particleVolume ι)
    (hRes : |Res|≤∫ X,residualCost volume (√α) (F X).ψ (F X).r (F X).g ∂particleVolume ι)
    (hScalar : |scalar|≤Cs*α*(∫ X,frameRadiusCost X c0 α*‖(F X).ψ‖^2 ∂particleVolume ι))
    (hExact : H=(∫ X,localKinetic (F X).p ∂particleVolume ι)+
      (∫ X,shiftedNumber volume (F X).g ∂particleVolume ι)-Comm+Res+scalar) :
    (1/2:ℝ)*(∫ X,localKinetic (F X).p ∂particleVolume ι)-
      neutralSpinStabilityConstant K 516 physicalCapConstant (1/64) C c0 q*
        (α+α^2)*(Fintype.card ι:ℝ)≤H := by
  let μ := particleVolume ι
  let ψ : (ι→PhysSpace)→E := fun X=>(F X).ψ
  let P := stateMeasure μ ψ
  let T := ∑ i,actualParticleKinetic ψ i
  let G := ∫ X,shiftedNumber volume (F X).g ∂μ
  let k := hardyConstant (conditionalCapConstant K 516*physicalCapConstant) (q:ℝ) (1/64)
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hMass := actual_particle_mass_integrable ψ hψ hc
  have hR := actual_particle_radius_integrable ψ hψ hc c0 α hc0 hα
  have hTi (i : ι) (j : Fin 3) : Integrable (fun X=>‖(F X).p i j‖^2) μ := by
    simp_rw [hp]
    exact actualParticlePartial_sq_integrable ψ hψ hc i (physBasis j)
  have hT : Integrable (fun X=>localKinetic (F X).p) μ :=
    integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hTi i j))
  have hTeq : (∫ X,localKinetic (F X).p ∂μ)=T := by
    unfold localKinetic T actualParticleKinetic
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hTi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _=>hTi i j)]
    simp_rw [hp]
    rfl
  haveI : IsFiniteMeasure P := stateMeasure_finite μ ψ hMass
  have hPnorm : P.real univ=1 := stateMeasure_real_univ μ ψ hMass hNorm
  have hm := actualStateDensity_meas ψ hψ
  have hPcoll : ∀ᵐ X ∂P,Function.Injective X :=
    (withDensity_absolutelyContinuous μ _).ae_le particleVolume_collision_free
  have hPIR : Integrable (fun X=>frameRadiusCost X c0 α) P := stateMeasure_integrable μ ψ hm _ hR
  have hReq : (∫ X,frameRadiusCost X c0 α ∂P)=∫ X,frameRadiusCost X c0 α*‖ψ X‖^2 ∂μ :=
    stateMeasure_integral μ ψ hm _
  have hFull : Integrable (fun X=>totalPenalty (reciprocalSquareWeights X)) P :=
    stateMeasure_integrable μ ψ hm _ (actual_full_weight_integrable ψ hψ hc)
  have hEq : (fun X=>totalPenalty (reciprocalSquareWeights X)) =ᵐ[P]
      (fun X=>∑ i,(nearestSeparation X i)⁻¹^2) := by
    filter_upwards [hPcoll] with X hX
    unfold totalPenalty
    exact Finset.sum_congr rfl (fun i _=>real_fullPenalty_eq_actual_nearest X hX i)
  have hd : ∀ᵐ X ∂P,∀ i,0<nearestSeparation X i := by
    filter_upwards [hPcoll] with X hX
    exact nearestSeparation_pos X hX
  have hHardy := actual_physical_all_spin_nearest_hardy_from_LT ψ hψ hc K (q:ℝ) hK hqR hLT
  change k*(∫ X,totalPenalty (reciprocalSquareWeights X) ∂P)≤T at hHardy
  rw [integral_congr_ae hEq] at hHardy
  have hk : 0<k := hardyConstant_pos (actual_aggregate_spin_constant_nonneg K hK) hqR.le (by norm_num)
  have hGnonneg : 0≤G := integral_nonneg (fun X=>integral_nonneg (fun y=>sq_nonneg _))
  have hShifted := neutral_shifted_bound_from_actual_short_frames volume μ (fun X : ι→PhysSpace=>X)
    c0 α Ch Cr Cs C hc0 hα hCh hCr hCs hC1 hC2 hcap0 F particleVolume_collision_free
    hMass hNorm hT hG hR hIc hIr H Comm Res scalar hComm hRes hScalar hExact
  rw [hTeq,←hReq] at hShifted
  rw [hTeq]
  exact neutral_shifted_form_stability_of_nearest_hardy P nearestSeparation α C c0 k H T G hPnorm hα
    (by linarith) hc0 hk hGnonneg hd hPIR (hFull.congr hEq) hHardy hShifted
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_neutral_main_smooth_particles_from_LT_frames
