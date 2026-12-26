import NativeFockR202
noncomputable section
set_option maxHeartbeats 1700000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem physical_inverse_momentum_fock_mass {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    physicalFockGraphMass (fun n=>physicalInverseMomentumGraph (g n))=physicalFockGraphMass g:=by
  have H:=physical_momentum_fock_mass (fun n=>physicalInverseMomentumGraph (g n))
  simpa only [physical_momentum_inverse_graph] using H.symm

theorem physical_inverse_momentum_fock_kinetic {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    physicalFockGraphKinetic (fun n=>physicalInverseMomentumGraph (g n))=physicalFockGraphKinetic g:=by
  have H:=physical_momentum_fock_kinetic (fun n=>physicalInverseMomentumGraph (g n))
  simpa only [physical_momentum_inverse_graph] using H.symm

theorem physical_inverse_momentum_fock_norm {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    physicalFockFormNormSq (fun n=>physicalInverseMomentumGraph (g n))=physicalFockFormNormSq g:=by
  unfold physicalFockFormNormSq
  have H(n:ℕ):physicalSectorGraphNormSq (physicalInverseMomentumGraph (g n))=physicalSectorGraphNormSq (g n):=by
    have H:=physical_momentum_graph_normSq (physicalInverseMomentumGraph (g n))
    simpa only [physical_momentum_inverse_graph] using H.symm
  simp_rw [H]

theorem physical_closed_momentum_shifted_norm_equivalence {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(α:ℝ)(hα:0≤α):
    let Q:=physicalClosedMomentumForm g hg α hα+
      (actualInteractionMassBound α (1/2) (Fintype.card ι)+1)*physicalFockGraphMass g
    (1/2:ℝ)*physicalFockFormNormSq g≤Q ∧
      Q≤physicalFormBoundConstant ι α*physicalFockFormNormSq g:=by
  intro Q
  let h:=fun n=>physicalInverseMomentumGraph (g n)
  have hh:=physical_inverse_momentum_fock_domain g hg
  have H:=physical_closed_shifted_norm_equivalence h hh α hα
  have he:Q=physicalClosedShiftedForm h hh α hα:=by
    unfold Q
    rw [physical_closed_momentum_exact]
    unfold physicalClosedOriginalForm
    rw [physical_inverse_momentum_fock_mass]
    ring
  rw [he,←physical_inverse_momentum_fock_norm g]
  exact H

/-- The physical UV-free neutral Fröhlich lower bound at exactly U=2α on
the actual full momentum form domain. All finite spin multiplicities and
all positive finite electron counts are included. The sole mathematical
input premise is the ordinary (nonsharp) finite-spin mixed-state kinetic
Lieb–Thirring bound, in its precise slice/probe version. All actual
Fourier normalization, singular Coulomb kernel, sector interactions,
and closed-form transport are established by the imported native chain. -/
theorem actual_neutral_frohlich_full_momentum_form {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀n:ℕ,∀σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*physicalFockGraphKinetic g-
      fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*physicalFockGraphMass g
      ≤physicalClosedMomentumForm g hg α hα.le:=by
  have H:=actual_complex_neutral_frohlich_full_graph_domain (fun n=>physicalInverseMomentumGraph (g n))
    (physical_inverse_momentum_fock_domain g hg) hN KL α hKL hq hα hLT
  rw [physical_inverse_momentum_fock_kinetic,physical_inverse_momentum_fock_mass,←physical_closed_momentum_exact] at H
  exact H

theorem actual_neutral_frohlich_normalized_momentum_form {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀n:ℕ,∀σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL)
    (hNorm:physicalFockGraphMass g=1):
    (1/2:ℝ)*physicalFockGraphKinetic g-
      fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)≤physicalClosedMomentumForm g hg α hα.le:=by
  simpa only [hNorm,mul_one] using actual_neutral_frohlich_full_momentum_form g hg hN KL α hKL hq hα hLT

end NeutralFrohlichFock
