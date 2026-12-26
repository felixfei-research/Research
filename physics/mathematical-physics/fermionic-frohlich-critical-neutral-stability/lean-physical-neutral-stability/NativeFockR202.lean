import NativeFockR200
import NativeFockR201
noncomputable section
set_option maxHeartbeats 2800000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def physicalInverseMomentumGraph {q n:ℕ}(g:PhysicalSectorGraph ι q n):PhysicalSectorGraph ι q n:=
  physicalGraphUnitary (physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)).symm g

theorem physical_momentum_inverse_graph {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalMomentumGraph (physicalInverseMomentumGraph g)=g:=by
  apply Prod.ext
  · exact LinearIsometryEquiv.apply_symm_apply _ _
  · funext j
    exact LinearIsometryEquiv.apply_symm_apply _ _

theorem physical_inverse_momentum_graph {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalInverseMomentumGraph (physicalMomentumGraph g)=g:=by
  apply Prod.ext
  · exact LinearIsometryEquiv.symm_apply_apply _ _
  · funext j
    exact LinearIsometryEquiv.symm_apply_apply _ _

theorem physical_momentum_graph_sub {q n:ℕ}(g h:PhysicalSectorGraph ι q n):
    physicalMomentumGraph (g-h)=physicalMomentumGraph g-physicalMomentumGraph h:=by
  apply Prod.ext
  · exact map_sub _ _ _
  · funext j
    exact map_sub _ _ _

theorem physical_inverse_momentum_fock_domain {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q):
    (fun n=>physicalInverseMomentumGraph (g n))∈physicalFockFormDomain ι q:=by
  apply (physical_momentum_fock_domain_iff (fun n=>physicalInverseMomentumGraph (g n))).mp
  simpa only [physical_momentum_inverse_graph] using hg

/-- A finite-particle C∞ momentum-core approximation with the error bounded
directly in the true momentum weak electronic H¹ and number graph norm.
The test wavefunctions are the actual Fourier transforms of compact
position tests, not arbitrary abstract graph approximants. -/
structure PhysicalMomentumCoreApproximation {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n) where
  cutoff:ℕ→ℕ
  tests:∀m n:ℕ,PhysicalSectorTest ι q n
  smooth:∀m n,ContDiff ℝ SmoothOrder (tests m n).value
  error_le:∀m,physicalFockFormNormSq (fun n=>physicalMomentumGraph (physicalFockTruncatedGraph (cutoff m) (tests m) n)-g n)≤physicalApproxTolerance m

def PhysicalMomentumCoreApproximation.position {q:ℕ}{g:∀n,PhysicalSectorGraph ι q n}
    (A:PhysicalMomentumCoreApproximation g):PhysicalGraphApproximation (fun n=>physicalInverseMomentumGraph (g n)) where
  cutoff:=A.cutoff
  tests:=A.tests
  error_le:=by
    intro m
    have h:=A.error_le m
    have he(n:ℕ):physicalMomentumGraph (physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n)-g n=
        physicalMomentumGraph (physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n-physicalInverseMomentumGraph (g n)):=by
      rw [physical_momentum_graph_sub,physical_momentum_inverse_graph]
    simp_rw [he] at h
    unfold physicalFockFormNormSq at *
    simpa only [physical_momentum_graph_normSq] using h

theorem physical_momentum_core_approx_exists {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q):Nonempty (PhysicalMomentumCoreApproximation g):=by
  obtain ⟨A,hA⟩:=physical_graph_Cinf_approx_exists _ (physical_inverse_momentum_fock_domain g hg)
  refine ⟨⟨A.cutoff,A.tests,hA,?_⟩⟩
  intro m
  have h:=A.error_le m
  have he(n:ℕ):physicalMomentumGraph (physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n)-g n=
      physicalMomentumGraph (physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n-physicalInverseMomentumGraph (g n)):=by
    rw [physical_momentum_graph_sub,physical_momentum_inverse_graph]
  simp_rw [he]
  unfold physicalFockFormNormSq at *
  simpa only [physical_momentum_graph_normSq] using h

def PhysicalMomentumCoreApproximation.energy {q:ℕ}{g:∀n,PhysicalSectorGraph ι q n}
    (A:PhysicalMomentumCoreApproximation g)(α:ℝ)(m:ℕ):ℝ:=
  physicalMomentumFiniteForm (A.cutoff m)
    (fun n=>physicalMomentumGraph (physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n)) α

theorem physical_momentum_core_approx_tendsto {q:ℕ}{g:∀n,PhysicalSectorGraph ι q n}
    (hg:g∈physicalFockFormDomain ι q)(A:PhysicalMomentumCoreApproximation g)(α:ℝ)(hα:0≤α):
    Tendsto (A.energy α) atTop (𝓝 (physicalClosedOriginalForm (fun n=>physicalInverseMomentumGraph (g n))
      (physical_inverse_momentum_fock_domain g hg) α hα)):=by
  have H:=physical_closed_original_tendsto (physical_inverse_momentum_fock_domain g hg) A.position α hα
  apply H.congr
  intro m
  unfold PhysicalMomentumCoreApproximation.energy
  have HH:=physical_test_momentum_finite_form_exact (A.cutoff m) (truncatePhysicalSectorTest (A.cutoff m) (A.tests m))
    (physical_truncate_Cinf _ _ (A.smooth m)) α
  simp_rw [truncate_physical_sector_graph] at HH
  exact HH

def canonicalPhysicalMomentumCoreApproximation {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q):
    PhysicalMomentumCoreApproximation g:=Classical.choice (physical_momentum_core_approx_exists g hg)

theorem physical_closed_momentum_exists {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)
    (α:ℝ)(hα:0≤α):∃v:ℝ,Tendsto ((canonicalPhysicalMomentumCoreApproximation g hg).energy α) atTop (𝓝 v):=
  ⟨_,physical_momentum_core_approx_tendsto hg (canonicalPhysicalMomentumCoreApproximation g hg) α hα⟩

/-- Genuine closure of the explicit UV-free physical momentum finite core
form by graph-limit: no interaction term is defined by an assumed position
identity, and arbitrary approximating C∞ Fourier core sequences agree. -/
def physicalClosedMomentumForm {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)
    (α:ℝ)(hα:0≤α):ℝ:=Classical.choose (physical_closed_momentum_exists g hg α hα)

theorem physical_closed_momentum_exact {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q)
    (α:ℝ)(hα:0≤α):
    physicalClosedMomentumForm g hg α hα=physicalClosedOriginalForm (fun n=>physicalInverseMomentumGraph (g n))
      (physical_inverse_momentum_fock_domain g hg) α hα:=by
  exact tendsto_nhds_unique (Classical.choose_spec (physical_closed_momentum_exists g hg α hα))
    (physical_momentum_core_approx_tendsto hg (canonicalPhysicalMomentumCoreApproximation g hg) α hα)

theorem physical_closed_momentum_tendsto {q:ℕ}{g:∀n,PhysicalSectorGraph ι q n}(hg:g∈physicalFockFormDomain ι q)
    (A:PhysicalMomentumCoreApproximation g)(α:ℝ)(hα:0≤α):
    Tendsto (A.energy α) atTop (𝓝 (physicalClosedMomentumForm g hg α hα)):=by
  rw [physical_closed_momentum_exact]
  exact physical_momentum_core_approx_tendsto hg A α hα

end NeutralFrohlichFock
