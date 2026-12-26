import NativeFockR150
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem graph_observable_trunc_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(A:∀ n,PhysicalSectorGraph ι q n→ℝ)
    (hA:∀ n g,0≤A n g∧A n g≤physicalSectorGraphNormSq g)(hz:∀ n,A n 0=0):
    (∑' n,A n (physicalFockTruncatedGraph K F n))=∑ n∈Finset.range (K+1),A n ((truncatePhysicalSectorTest K F n).graph) := by
  have hS:Summable (fun n=>A n (physicalFockTruncatedGraph K F n)):=
    Summable.of_nonneg_of_le (fun n=>(hA n _).1) (fun n=>(hA n _).2) (physical_truncated_graph_in_domain K F).2
  simp_rw [truncate_physical_sector_graph]
  rw [←hS.sum_add_tsum_nat_add (K+1)]
  have he(n:ℕ):A (n+(K+1)) (physicalFockTruncatedGraph K F (n+(K+1)))=0:=by
    unfold physicalFockTruncatedGraph
    rw [if_neg (by omega),hz]
  simp_rw [he]
  simp

theorem graph_mass_trunc_exact {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    physicalFockGraphMass (physicalFockTruncatedGraph K F)=integratedCoreMass K (sectorTestValues (truncatePhysicalSectorTest K F)) := by
  unfold physicalFockGraphMass
  rw [graph_observable_trunc_sum K F _ (fun n=>sector_graph_mass_bounds) (fun n=>by simp [physicalSectorGraphMass]),sector_test_mass_sum]
  rfl

theorem graph_kinetic_trunc_exact {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    physicalFockGraphKinetic (physicalFockTruncatedGraph K F)=integratedCoreKinetic K (sectorTestValues (truncatePhysicalSectorTest K F)) := by
  unfold physicalFockGraphKinetic
  rw [graph_observable_trunc_sum K F _ (fun n=>sector_graph_kinetic_bounds) (fun n=>by simp [physicalSectorGraphKinetic]),sector_test_kinetic_sum]
  rfl

def canonicalPhysicalGraphApproximation {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q):
    PhysicalGraphApproximation g:=Classical.choice (physical_graph_approx_exists g hg)

theorem physical_closed_shifted_exists {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)
    (α:ℝ)(hα:0≤α):∃ v:ℝ,Tendsto ((canonicalPhysicalGraphApproximation g hg).shifted α) atTop (𝓝 v):=
  cauchySeq_tendsto_of_complete (physical_approx_shifted_cauchy (canonicalPhysicalGraphApproximation g hg) hg.2 α hα)

def physicalClosedShiftedForm {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)(α:ℝ)(hα:0≤α):ℝ:=
  Classical.choose (physical_closed_shifted_exists g hg α hα)

def physicalClosedOriginalForm {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)(α:ℝ)(hα:0≤α):ℝ:=
  physicalClosedShiftedForm g hg α hα-(actualInteractionMassBound α (1/2) (Fintype.card ι)+1)*physicalFockGraphMass g

theorem physical_closed_shifted_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(hg:g∈physicalFockFormDomain ι q)
    (A:PhysicalGraphApproximation g)(α:ℝ)(hα:0≤α):
    Tendsto (A.shifted α) atTop (𝓝 (physicalClosedShiftedForm g hg α hα)) := by
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete (physical_approx_shifted_cauchy A hg.2 α hα)
  have hcanonical:Tendsto ((canonicalPhysicalGraphApproximation g hg).shifted α) atTop (𝓝 (physicalClosedShiftedForm g hg α hα)):=
    Classical.choose_spec (physical_closed_shifted_exists g hg α hα)
  rw [←physical_approx_shifted_same_limit A (canonicalPhysicalGraphApproximation g hg) hg.2 α _ _ hα hv hcanonical]
  exact hv

theorem physical_closed_original_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(hg:g∈physicalFockFormDomain ι q)
    (A:PhysicalGraphApproximation g)(α:ℝ)(hα:0≤α):
    Tendsto (fun m=>integratedOriginalForm (A.cutoff m) (sectorTestValues (truncatePhysicalSectorTest (A.cutoff m) (A.tests m))) α)
      atTop (𝓝 (physicalClosedOriginalForm g hg α hα)) := by
  have h:=physical_closed_shifted_tendsto hg A α hα
  have hM:=physical_approx_mass_tendsto A hg.2
  have hE:=h.sub ((tendsto_const_nhds (x:=actualInteractionMassBound α (1/2) (Fintype.card ι)+1)).mul hM)
  unfold physicalClosedOriginalForm
  apply hE.congr
  intro m
  unfold PhysicalGraphApproximation.shifted PhysicalGraphApproximation.graph truncatedShiftedForm shiftedTestForm shiftedCorePhysicalForm
  rw [graph_mass_trunc_exact]
  ring

theorem actual_complex_neutral_frohlich_full_graph_domain {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n:ℕ,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*physicalFockGraphKinetic g-
      fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*physicalFockGraphMass g
      ≤ physicalClosedOriginalForm g hg α hα.le := by
  let A:=canonicalPhysicalGraphApproximation g hg
  have hT:=physical_approx_kinetic_tendsto A hg.2
  have hM:=physical_approx_mass_tendsto A hg.2
  have hH:=physical_closed_original_tendsto hg A α hα.le
  apply le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x:=(1/2:ℝ))).mul hT).sub ((tendsto_const_nhds (x:=fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ))).mul hM)) hH
  apply Eventually.of_forall
  intro m
  change _*physicalFockGraphKinetic (physicalFockTruncatedGraph (A.cutoff m) (A.tests m))-
    _*physicalFockGraphMass (physicalFockTruncatedGraph (A.cutoff m) (A.tests m))≤_
  rw [graph_kinetic_trunc_exact,graph_mass_trunc_exact]
  exact actual_complex_neutral_frohlich_all_particle_core (A.cutoff m) (sectorTestValues (truncatePhysicalSectorTest (A.cutoff m) (A.tests m)))
    (fun n _=>(truncatePhysicalSectorTest (A.cutoff m) (A.tests m) n).smooth)
    (fun n _=>(truncatePhysicalSectorTest (A.cutoff m) (A.tests m) n).compact)
    (fun n _=>(truncatePhysicalSectorTest (A.cutoff m) (A.tests m) n).fermionic)
    (fun n _=>(truncatePhysicalSectorTest (A.cutoff m) (A.tests m) n).bosonic)
    hN KL α hKL hq hα (fun n _=>hLT n)

end NeutralFrohlichFock
