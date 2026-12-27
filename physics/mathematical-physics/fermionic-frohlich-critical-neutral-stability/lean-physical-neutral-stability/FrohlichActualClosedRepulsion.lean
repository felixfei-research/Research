import FrohlichActualThermalMain
/-! The literal ordered Coulomb repulsion has a continuous nonnegative
quadratic extension on the actual free Fock graph. It is isolated from
the already constructed physical closed forms at couplings 0, 1, 4,
whose common carrier and finite-core equality are proved. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]{q:ℕ}

def actualFreeMassQ (x:ActualFreeFockGraph ι q):ℝ:=‖actualFreeFockEmbedding (ι:=ι) (q:=q) x‖^2

theorem actual_free_mass_Q_eq (x:ActualFreeFockGraph ι q):
    actualFreeMassQ x=physicalFockGraphMass (actualFreeFockRead x):=actual_free_fock_wave_normSq x

theorem actual_free_mass_Q_bound (x:ActualFreeFockGraph ι q):
    0≤actualFreeMassQ x∧actualFreeMassQ x≤‖x‖^2:=
  ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (actual_free_fock_wave_bound x) 2⟩

theorem actual_free_mass_Q_continuous:Continuous (actualFreeMassQ (ι:=ι) (q:=q)):=
  (actualFreeFockEmbedding (ι:=ι) (q:=q)).continuous.norm.pow 2

def actualOriginalFockQ (α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):ℝ:=
  actualShiftedFockQ α hα x-actualFrohlichShift ι α*actualFreeMassQ x

theorem actual_original_fock_Q_eq (α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):
    actualOriginalFockQ α hα x=physicalClosedOriginalForm (actualFreeFockRead x) (actual_free_fock_read_domain x) α hα:=by
  unfold actualOriginalFockQ actualShiftedFockQ physicalClosedOriginalForm actualFrohlichShift
  rw [actual_free_mass_Q_eq]

theorem actual_original_fock_Q_core (α:ℝ)(hα:0≤α)(K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    actualOriginalFockQ α hα (actualFreeFockTrunc K F)=
      actualCoreKinetic K F+actualCoreNumber K F+Real.sqrt α*actualFiniteField K F+α*actualCoreRepulsion K F:=by
  rw [actual_original_fock_Q_eq]
  have H:=actual_free_fock_trunc_read K F
  unfold physicalClosedOriginalForm
  rw [physical_closed_shifted_congr H _ (physical_truncated_graph_in_domain K F) α hα,H]
  exact actual_closed_core_energy_exact K F α hα

theorem actual_original_fock_Q_continuous (α:ℝ)(hα:0≤α):
    Continuous (actualOriginalFockQ (ι:=ι) (q:=q) α hα):=
  (actual_shifted_fock_Q_continuous (ι:=ι) (q:=q) α hα).sub (continuous_const.mul (actual_free_mass_Q_continuous (ι:=ι) (q:=q)))

/-- The unique continuous extension of the original Coulomb expectation.
The coefficients 0,1,4 eliminate the free and square-root field terms
on the same actual graph; this is not a difference of arbitrary domains. -/
def actualClosedRepulsionQ (x:ActualFreeFockGraph ι q):ℝ:=
  (actualOriginalFockQ 4 (by norm_num) x-2*actualOriginalFockQ 1 (by norm_num) x+
    actualOriginalFockQ 0 (by norm_num) x)/2

theorem actual_closed_repulsion_core (K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    actualClosedRepulsionQ (actualFreeFockTrunc K F)=actualCoreRepulsion K F:=by
  unfold actualClosedRepulsionQ
  simp_rw [actual_original_fock_Q_core,Real.sqrt_zero,Real.sqrt_one,show Real.sqrt (4:ℝ)=2 by norm_num]
  ring

theorem actual_closed_repulsion_continuous:Continuous (actualClosedRepulsionQ (ι:=ι) (q:=q)):=
  (((actual_original_fock_Q_continuous (ι:=ι) (q:=q) 4 (by norm_num)).sub
    (continuous_const.mul (actual_original_fock_Q_continuous (ι:=ι) (q:=q) 1 (by norm_num)))).add
    (actual_original_fock_Q_continuous (ι:=ι) (q:=q) 0 (by norm_num))).div_const 2

theorem actual_core_repulsion_nonneg (K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    0≤actualCoreRepulsion K F:=Finset.sum_nonneg (fun n _=>integral_nonneg (fun p=>
      mul_nonneg (repulsion_weight_nonneg p.1) (sq_nonneg _)))

theorem actual_closed_repulsion_nonneg (x:ActualFreeFockGraph ι q):
    0≤actualClosedRepulsionQ x:=by
  let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
  let X:=fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)
  have hX:Tendsto X atTop (𝓝 x):=actual_free_fock_trunc_approx_tendsto x A
  have hQ:Continuous (actualClosedRepulsionQ (ι:=ι) (q:=q)):=actual_closed_repulsion_continuous
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hQ.tendsto x).comp hX)
  apply Eventually.of_forall
  intro m
  change 0≤actualClosedRepulsionQ (actualFreeFockTrunc (A.cutoff m) (A.tests m))
  rw [actual_closed_repulsion_core]
  exact actual_core_repulsion_nonneg _ _

/-- Any continuous candidate on the actual graph agreeing with the
literal finite-core potential expectation is the same closed form. -/
theorem actual_closed_repulsion_unique (R:ActualFreeFockGraph ι q→ℝ)(hR:Continuous R)
    (hcore:∀K F,R (actualFreeFockTrunc K F)=actualCoreRepulsion K F):
    R=actualClosedRepulsionQ:=by
  funext x
  let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
  let X:=fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)
  have hX:Tendsto X atTop (𝓝 x):=actual_free_fock_trunc_approx_tendsto x A
  have hQ:Continuous (actualClosedRepulsionQ (ι:=ι) (q:=q)):=actual_closed_repulsion_continuous
  apply tendsto_nhds_unique ((hR.tendsto x).comp hX)
  apply ((hQ.tendsto x).comp hX).congr
  intro m
  change actualClosedRepulsionQ (actualFreeFockTrunc (A.cutoff m) (A.tests m))=
    R (actualFreeFockTrunc (A.cutoff m) (A.tests m))
  rw [actual_closed_repulsion_core,hcore]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_closed_repulsion_core
#print axioms NeutralFrohlichFock.actual_closed_repulsion_nonneg
#print axioms NeutralFrohlichFock.actual_closed_repulsion_unique
