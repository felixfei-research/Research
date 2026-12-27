import FrohlichActualSuperneutralHamiltonian
/-! The physical superneutral operator has the original stability bound
with the same constant independent of U, and its actual real spectrum
has the corresponding extensive lower bound. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace LinearPMap
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
variable {q:ℕ}{U α:ℝ}{hα:0≤α}{hU:2*α≤U}

theorem actual_superneutral_graph_rayleigh (x:(actualSuperneutralFrohlichHamiltonian ι q U α hα hU).domain):
    ∃u:ActualSuperneutralEnergy ι q U α hα hU,actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU) u=(x:ActualPhysicalFock ι q)∧
    (⟪(x:ActualPhysicalFock ι q),actualSuperneutralFrohlichHamiltonian ι q U α hα hU x⟫_ℂ).re=
      actualSuperneutralOriginalQ U α hα u.free:=by
  let J:=actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)
  obtain ⟨u,hu,H⟩:=actual_shifted_formOperator_rayleigh_generic J actual_superneutral_form_embedding_dense (actualFrohlichShift ι α) x
  refine ⟨u,hu,?_⟩
  have hM:‖(x:ActualPhysicalFock ι q)‖^2=actualFreeMassQ u.free:=by
    rw [←hu,actual_superneutral_form_norm_mass,actual_free_mass_Q_eq]
  rw [actual_superneutral_energy_norm_sq,hM] at H
  exact H

theorem actual_superneutral_operator_energy_lower (hq:0<q)(hαp:0<α)
    (x:(actualSuperneutralFrohlichHamiltonian ι q U α hα hU).domain):
    ∃g:∀n,PhysicalSectorGraph ι q n, ∃hg:g∈physicalFockFormDomain ι q,
      physicalFockGraphMass g=‖(x:ActualPhysicalFock ι q)‖^2∧
      (1/2:ℝ)*physicalFockGraphKinetic g-
        fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)*‖(x:ActualPhysicalFock ι q)‖^2
      ≤ (⟪(x:ActualPhysicalFock ι q),actualSuperneutralFrohlichHamiltonian ι q U α hα hU x⟫_ℂ).re:=by
  obtain ⟨u,hu,hE⟩:=actual_superneutral_graph_rayleigh (hα:=hα) (hU:=hU) x
  let g:=actualFreeFockRead u.free
  let hg:=actual_free_fock_read_domain u.free
  have hm:physicalFockGraphMass g=‖(x:ActualPhysicalFock ι q)‖^2:=by
    rw [←actual_superneutral_form_norm_mass u,hu]
  refine ⟨g,hg,hm,?_⟩
  rw [hE,←hm]
  exact actual_superneutral_original_stability U α hαp hU hq u.free

theorem actual_superneutral_real_spectrum_lower (hq:0<q)(hαp:0<α):
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ))∈
      lowerBounds (londonRealSpectrum (actualSuperneutralFrohlichHamiltonian ι q U α hα hU)):=by
  let c:=fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)
  intro r hr
  by_contra! h
  apply hr
  apply real_resolvent_below_form_lower _ actual_superneutral_Frohlich_selfadjoint h
  intro x
  obtain ⟨g,hg,hm,hE⟩:=actual_superneutral_operator_energy_lower (hα:=hα) (hU:=hU) hq hαp x
  have hK:0≤physicalFockGraphKinetic g:=tsum_nonneg (fun _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  change -c*‖(x:ActualPhysicalFock ι q)‖^2≤_
  change (1/2:ℝ)*physicalFockGraphKinetic g-c*‖(x:ActualPhysicalFock ι q)‖^2≤_ at hE
  linarith only [hE,hK]

theorem actual_superneutral_core_energy_identity (K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    let u:ActualSuperneutralEnergy ι q U α hα hU:=ActualSuperneutralEnergy.mk (actualFreeFockTrunc K F)
    ‖actualSuperneutralFormEmbedding u‖^2=actualCoreMass K F∧
    ‖u‖^2-actualFrohlichShift ι α*‖actualSuperneutralFormEmbedding u‖^2=
      actualCoreKinetic K F+actualCoreNumber K F+Real.sqrt α*actualFiniteField K F+
        (U/2)*actualCoreRepulsion K F:=by
  intro u
  have hM:=actual_superneutral_form_norm_mass u
  change ‖actualSuperneutralFormEmbedding u‖^2=physicalFockGraphMass (actualFreeFockRead (actualFreeFockTrunc K F)) at hM
  rw [actual_free_fock_trunc_read,actual_core_mass_exact] at hM
  refine ⟨hM,?_⟩
  rw [actual_superneutral_energy_norm_sq]
  change actualSuperneutralOriginalQ U α hα (actualFreeFockTrunc K F)=_
  exact actual_superneutral_original_Q_core U α hα K F

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_graph_rayleigh
#print axioms NeutralFrohlichFock.actual_superneutral_operator_energy_lower
#print axioms NeutralFrohlichFock.actual_superneutral_real_spectrum_lower
#print axioms NeutralFrohlichFock.actual_superneutral_core_energy_identity
