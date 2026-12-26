import NativeFockR151
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _


theorem sector_graph_Norm_difference_Young {q n:ℕ}(g h:PhysicalSectorGraph ι q n)(δ:ℝ)(hδ:0<δ):
    |physicalSectorGraphNormSq g-physicalSectorGraphNormSq h|≤
      δ*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h)+(1/(2*δ))*physicalSectorGraphNormSq (g-h) := by
  let W:ℝ:=n+1
  have hW:0≤W:=by unfold W;positivity
  have h1:=mul_le_mul_of_nonneg_left (quadratic_norm_difference_Young g.1 h.1 δ hδ) hW
  rw [←abs_of_nonneg hW,←abs_mul] at h1
  rw [abs_of_nonneg hW] at h1
  let A:ι×Fin 3→ℝ:=fun j=>‖g.2 j‖^2-‖h.2 j‖^2
  have h2:=Finset.abs_sum_le_sum_abs A Finset.univ
  have h3: (∑ j:ι×Fin 3,|A j|)≤∑ j:ι×Fin 3,(δ*(‖g.2 j‖^2+‖h.2 j‖^2)+(1/(2*δ))*‖(g-h).2 j‖^2):=
    Finset.sum_le_sum (fun j _=>quadratic_norm_difference_Young (g.2 j) (h.2 j) δ hδ)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at h3
  have h4:=h2.trans h3
  have hE:physicalSectorGraphNormSq g-physicalSectorGraphNormSq h=
      W*(‖g.1‖^2-‖h.1‖^2)+(∑ j:ι×Fin 3,A j):=by
    unfold physicalSectorGraphNormSq A W
    rw [Finset.sum_sub_distrib]
    ring
  rw [hE]
  apply (abs_add_le _ _).trans
  apply (add_le_add h1 h4).trans
  unfold physicalSectorGraphNormSq
  change W*(δ*(‖g.1‖^2+‖h.1‖^2)+(1/(2*δ))*‖(g-h).1‖^2)+_≤_
  unfold W
  ring_nf
  exact le_rfl

theorem physical_approx_full_norm_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}
    (A:PhysicalGraphApproximation g)(hg:Summable (fun n=>physicalSectorGraphNormSq (g n))):
    Tendsto (fun m=>physicalFockFormNormSq (A.graph m)) atTop (𝓝 (physicalFockFormNormSq g)):=
  physical_approx_observable_tendsto A hg (fun _=>physicalSectorGraphNormSq)
    (fun _ g=>⟨physical_sector_graph_normSq_nonneg g,le_rfl⟩) (fun _=>sector_graph_Norm_difference_Young)

theorem physical_closed_shifted_norm_equivalence {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(α:ℝ)(hα:0≤α):
    (1/2:ℝ)*physicalFockFormNormSq g≤physicalClosedShiftedForm g hg α hα ∧
    physicalClosedShiftedForm g hg α hα≤physicalFormBoundConstant ι α*physicalFockFormNormSq g := by
  let A:=canonicalPhysicalGraphApproximation g hg
  have hn:=physical_approx_full_norm_tendsto A hg.2
  have hQ:=physical_closed_shifted_tendsto hg A α hα
  constructor
  · apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=(1/2:ℝ))).mul hn) hQ
    exact Eventually.of_forall (fun m=>(truncated_shifted_form_bounds (A.cutoff m) (A.tests m) α hα).1)
  · apply le_of_tendsto_of_tendsto hQ ((tendsto_const_nhds (x:=physicalFormBoundConstant ι α)).mul hn)
    exact Eventually.of_forall (fun m=>(truncated_shifted_form_bounds (A.cutoff m) (A.tests m) α hα).2)

def constantPhysicalCoreApprox {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    PhysicalGraphApproximation (physicalFockTruncatedGraph K F):={
  cutoff:=fun _=>K
  tests:=fun _=>F
  error_le:=by
    intro m
    simp only [sub_self]
    unfold physicalFockFormNormSq
    simp_rw [physical_sector_graph_zero_normSq]
    simp only [tsum_zero]
    exact (physical_approx_tolerance_pos m).le}

theorem physical_closed_shifted_agrees_core {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    physicalClosedShiftedForm (physicalFockTruncatedGraph K F) (physical_truncated_graph_in_domain K F) α hα=
      truncatedShiftedForm K F α := by
  have h:=physical_closed_shifted_tendsto (physical_truncated_graph_in_domain K F) (constantPhysicalCoreApprox K F) α hα
  exact tendsto_nhds_unique h (show Tendsto ((constantPhysicalCoreApprox K F).shifted α) atTop (𝓝 (truncatedShiftedForm K F α)) from tendsto_const_nhds)

theorem physical_closed_original_agrees_core {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    physicalClosedOriginalForm (physicalFockTruncatedGraph K F) (physical_truncated_graph_in_domain K F) α hα=
      integratedOriginalForm K (sectorTestValues (truncatePhysicalSectorTest K F)) α := by
  unfold physicalClosedOriginalForm
  rw [physical_closed_shifted_agrees_core,graph_mass_trunc_exact]
  unfold truncatedShiftedForm shiftedTestForm shiftedCorePhysicalForm
  ring_nf <;> rfl

theorem actual_neutral_frohlich_normalized_full_graph_domain {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q)(hN:0<Fintype.card ι)(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n:ℕ,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL)
    (hNorm:physicalFockGraphMass g=1):
    (1/2:ℝ)*physicalFockGraphKinetic g-fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)
      ≤ physicalClosedOriginalForm g hg α hα.le := by
  simpa only [hNorm,mul_one] using actual_complex_neutral_frohlich_full_graph_domain g hg hN KL α hKL hq hα hLT

end NeutralFrohlichFock
