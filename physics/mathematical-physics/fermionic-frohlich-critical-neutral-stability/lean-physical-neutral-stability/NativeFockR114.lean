import NativeFockR113

/-! Exact applicability of ordinary finite-spin mixed-state
Lieb--Thirring to the actual conditional physical Fock sector.
The ordinary analytic inequality remains external. -/
noncomputable section
set_option maxHeartbeats 400000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ E:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E]

theorem ordinary_density_smul (u:(κ→PhysSpace)→E)(c:ℝ)(y:PhysSpace):
    ordinaryParticleDensity (fun X=>c•u X) y=c^2*ordinaryParticleDensity u y := by
  simp_rw [ordinaryParticleDensity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,Finset.mul_sum]

theorem ordinary_kinetic_smul (u:(κ→PhysSpace)→E)(c:ℝ)(i:κ):
    actualParticleKinetic (fun X=>c•u X) i=c^2*actualParticleKinetic u i := by
  have h(X:κ→PhysSpace)(l:Fin 3):actualParticlePartial (fun X=>c•u X) i (physBasis l) X=
      c•actualParticlePartial u i (physBasis l) X:=by
    unfold actualParticlePartial
    change fderiv ℝ (c•u) X (particleProbeInsertion i (physBasis l))=_
    rw [fderiv_const_smul_of_field]; rfl
  simp_rw [actualParticleKinetic,h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,Finset.mul_sum]

theorem masked_spinLT_from_ordinary {n q:ℕ}{S:Type*}[Fintype S]
    (ψ:(ι→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n))
    (hs:ContDiff ℝ 1 ψ)(hcs:HasCompactSupport ψ)(σ:Mask ι)
    (z:AnchorIndex σ→PhysSpace)(KL:ℝ)
    (labels:S→ProbeIndex σ→Fin q)
    (hp:MixedSpeciesFermionic labels (frozenFreeWave σ ψ z))
    (hLT:OrdinaryMixedStateSpinLT (ProbeIndex σ) S n q KL)
    (hm:0<scalarAnchorMass σ ψ z):
    (KL/(q:ℝ)^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate (scalarAnchorMass σ ψ z)
      (actualHilbertProbe σ ψ hs hcs z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ ψ z) (actualHilbertProbe σ ψ hs hcs z)) := by
  let m:=scalarAnchorMass σ ψ z
  let c:ℝ:=(√m)⁻¹
  let w:=frozenFreeWave σ ψ z
  let g:=(fun Y=>c•w Y)
  have hW:=frozen_free_wave_C1 σ ψ hs z
  have hWc:=frozen_free_wave_compact σ ψ hcs z
  have hG:ContDiff ℝ 1 g:=by
    change ContDiff ℝ 1 (c•w)
    exact hW.const_smul c
  have hGc:HasCompactSupport g:=by
    change HasCompactSupport (c•w)
    exact hWc.smul_left
  have hGN:(∫ X,‖g X‖^2 ∂particleVolume (ProbeIndex σ))=1:=by
    simp_rw [g,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
    change c^2* (∫ X,‖w X‖^2 ∂particleVolume (ProbeIndex σ))=1
    rw [frozen_free_wave_mass]
    change ((√m)⁻¹)^2*m=1
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have H:=hLT labels g hG hGc (mixed_species_scaling labels w hp c) hGN
  have hD(y:PhysSpace):ordinaryParticleDensity g y =
      aggregateMass (normalizedAggregate m (actualHilbertProbe σ ψ hs hcs z)) y:=by
    rw [ordinary_density_smul,frozen_free_wave_density]
    unfold normalizedAggregate
    rw [scaledAggregate_mass,actualHilbertProbe_aggregate_mass]
  have hK:(∑ i:ProbeIndex σ,actualParticleKinetic g i)=
      aggregateKinetic (normalizedAggregate m (actualHilbertProbe σ ψ hs hcs z)):=by
    simp_rw [g,ordinary_kinetic_smul,←Finset.mul_sum]
    rw [frozen_free_wave_kinetic_eq σ ψ hs hcs z]
    unfold normalizedAggregate
    rw [scaledAggregate_kinetic]
  change KL/(q:ℝ)^(2/3:ℝ)*(∫ y,ordinaryParticleDensity g y^(5/3:ℝ))≤_ at H
  simp_rw [hD,hK] at H
  exact H

theorem actual_sector_spinLT_from_ordinary [Nontrivial ι]{n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(hPauli:SimultaneousFermionic F)(KL:ℝ)
    (hLT:∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    sectorSpinLT F hF hc KL q := by
  unfold sectorSpinLT
  intro ψ hs hcs σ
  apply Eventually.of_forall
  intro z hm
  exact masked_spinLT_from_ordinary ψ hs hcs σ z KL _ (frozen_spin_Lp_fermionic F hF hc hPauli σ z) (hLT σ) hm

theorem actual_finite_spin_neutral_frohlich_core_from_ordinary
    [Nontrivial ι](K:ℕ)(q:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,SimultaneousFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hfree:∀ X∈tsupport (jointFockMass K ψ),Function.Injective X)
    (hNorm:(∫ X,jointFockMass K ψ X ∂particleVolume ι)=1)
    (KL c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  apply actual_physical_neutral_frohlich_core_stability_from_spinLT K ψ hs hc hB hfree hNorm KL q c0 α C hKL (by exact_mod_cast hq) hc0 hα hC1 hC2 hcap
  intro n hn
  exact actual_sector_spinLT_from_ordinary (ψ n) (hs n hn) (hc n hn) (hPauli n hn) KL (hLT n hn)

end NeutralFrohlichFock
