import FrohlichActualRepulsionQuadratic
/-! The actual UV-free physical form at U≥2α on the same complete
free Fock graph, with the original neutral shift retained. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]{q:ℕ}

def actualSuperneutralShiftedQ (U α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):ℝ:=
  actualShiftedFockQ α hα x+(U/2-α)*actualClosedRepulsionQ x

def actualSuperneutralOriginalQ (U α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):ℝ:=
  actualSuperneutralShiftedQ U α hα x-actualFrohlichShift ι α*actualFreeMassQ x

def actualSuperneutralBoundConstant (ι:Type*)[Fintype ι](U α:ℝ):ℝ:=
  physicalFormBoundConstant ι α+(U/2-α)*actualRepulsionBoundConstant ι

theorem actual_superneutral_bound_constant_pos (U α:ℝ)(hα:0≤α)(hU:2*α≤U):
    0<actualSuperneutralBoundConstant ι U α:=by
  unfold actualSuperneutralBoundConstant
  exact add_pos_of_pos_of_nonneg (physical_form_bound_constant_pos ι α hα)
    (mul_nonneg (by linarith) (actual_repulsion_bound_constant_nonneg (ι:=ι)))

theorem actual_superneutral_shifted_Q_bounds (U α:ℝ)(hα:0≤α)(hU:2*α≤U)(x:ActualFreeFockGraph ι q):
    (1/2:ℝ)*‖x‖^2≤actualSuperneutralShiftedQ U α hα x∧
    actualSuperneutralShiftedQ U α hα x≤actualSuperneutralBoundConstant ι U α*‖x‖^2:=by
  have hNeutral:=actual_shifted_fock_Q_bounds α hα x
  have hC:0≤U/2-α:=by linarith
  have hR:=actual_closed_repulsion_bound x
  have hR0:=actual_closed_repulsion_nonneg x
  unfold actualSuperneutralShiftedQ actualSuperneutralBoundConstant
  constructor
  · linarith only [hNeutral.1,mul_nonneg hC hR0]
  · linarith only [hNeutral.2,mul_le_mul_of_nonneg_left hR hC]

theorem actual_superneutral_shifted_Q_continuous (U α:ℝ)(hα:0≤α):
    Continuous (actualSuperneutralShiftedQ (ι:=ι) (q:=q) U α hα):=
  (actual_shifted_fock_Q_continuous (ι:=ι) (q:=q) α hα).add
    (continuous_const.mul (actual_closed_repulsion_continuous (ι:=ι) (q:=q)))

theorem actual_superneutral_original_Q_core (U α:ℝ)(hα:0≤α)(K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    actualSuperneutralOriginalQ U α hα (actualFreeFockTrunc K F)=
      actualCoreKinetic K F+actualCoreNumber K F+Real.sqrt α*actualFiniteField K F+
        (U/2)*actualCoreRepulsion K F:=by
  unfold actualSuperneutralOriginalQ actualSuperneutralShiftedQ
  rw [actual_closed_repulsion_core]
  have H:=actual_original_fock_Q_core α hα K F
  unfold actualOriginalFockQ at H
  linarith only [H]

theorem actual_superneutral_original_Q_neutral (α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):
    actualSuperneutralOriginalQ (2*α) α hα x=actualOriginalFockQ α hα x:=by
  unfold actualSuperneutralOriginalQ actualSuperneutralShiftedQ actualOriginalFockQ
  ring

theorem actual_superneutral_original_Q_monotone (U α:ℝ)(hα:0≤α)(hU:2*α≤U)(x:ActualFreeFockGraph ι q):
    actualOriginalFockQ α hα x≤actualSuperneutralOriginalQ U α hα x:=by
  unfold actualOriginalFockQ actualSuperneutralOriginalQ actualSuperneutralShiftedQ
  have H:=mul_nonneg (show 0≤U/2-α by linarith) (actual_closed_repulsion_nonneg x)
  linarith

theorem actual_superneutral_Q_zero (U α:ℝ)(hα:0≤α):
    actualSuperneutralShiftedQ U α hα (0:ActualFreeFockGraph ι q)=0:=by
  unfold actualSuperneutralShiftedQ
  rw [actual_shifted_fock_Q_zero,actual_closed_repulsion_Q_zero,mul_zero,add_zero]

theorem actual_superneutral_Q_parallelogram (U α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q):
    actualSuperneutralShiftedQ U α hα (x+y)+actualSuperneutralShiftedQ U α hα (x-y)=
      2*(actualSuperneutralShiftedQ U α hα x+actualSuperneutralShiftedQ U α hα y):=by
  unfold actualSuperneutralShiftedQ
  have H:=actual_shifted_Q_parallelogram α hα x y
  have hR:=congrArg (fun r=>(U/2-α)*r) (actual_closed_repulsion_Q_parallelogram x y)
  linarith only [H,hR]

theorem actual_superneutral_Q_interpolate (U α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q)(t:ℝ):
    actualSuperneutralShiftedQ U α hα (x+(t:ℂ)•y)=quadInterpolate
      (actualSuperneutralShiftedQ U α hα x) (actualSuperneutralShiftedQ U α hα y)
      (actualSuperneutralShiftedQ U α hα (x+y)) (actualSuperneutralShiftedQ U α hα (x-y)) t:=by
  unfold actualSuperneutralShiftedQ
  simp only [actual_shifted_fock_int α hα x y t,actual_closed_repulsion_Q_interpolate x y t]
  unfold quadInterpolate
  ring

theorem actual_superneutral_Q_phase (U α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):
    actualSuperneutralShiftedQ U α hα (Complex.I•x)=actualSuperneutralShiftedQ U α hα x:=by
  unfold actualSuperneutralShiftedQ
  simp only [actual_shifted_Q_phase α hα x,actual_closed_repulsion_Q_phase x]

theorem actual_superneutral_original_stability (U α:ℝ)(hα:0<α)(hU:2*α≤U)(hq:0<q)
    (x:ActualFreeFockGraph ι q):
    (1/2:ℝ)*physicalFockGraphKinetic (actualFreeFockRead x)-
      fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ)*
        physicalFockGraphMass (actualFreeFockRead x)≤actualSuperneutralOriginalQ U α hα.le x:=by
  apply le_trans _ (actual_superneutral_original_Q_monotone U α hα.le hU x)
  rw [actual_original_fock_Q_eq]
  exact actual_complex_neutral_frohlich_full_graph_domain _ (actual_free_fock_read_domain x) Fintype.card_pos
    actualOrdinarySpinLTConstant α actual_ordinary_spin_LT_constant_pos hq hα (fun n σ=>actual_ordinary_mixed_spin_LT hq)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_original_Q_core
#print axioms NeutralFrohlichFock.actual_superneutral_shifted_Q_bounds
#print axioms NeutralFrohlichFock.actual_superneutral_original_stability
