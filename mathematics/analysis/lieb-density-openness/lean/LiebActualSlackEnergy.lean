import LiebActualRootEnergyContinuity

/-! The manuscript E is the actual H¹ difference norm plus the L²
norm of the density-node-safe weighted loss gradient, with finite
sum of all true Cartesian jets. -/
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualRootH1DiffSquare (r t : ActualPhysicalRootApprox d) :=
  (∫ x,(t.f x-r.f x)^2)+∑ j:J,∫ x,(t.df j x-r.df j x)^2
def actualRootLossJet (r t : ActualPhysicalRootApprox d) (j:J) (x:E) :=
  slackLoss (r.f x) (t.f x)*r.df j x
def actualRootLossSquare (r t : ActualPhysicalRootApprox d) :=
  ∑ j:J,∫ x,(actualRootLossJet r t j x)^2
def actualRootSlackE (r t : ActualPhysicalRootApprox d) :=
  Real.sqrt (actualRootH1DiffSquare r t)+Real.sqrt (actualRootLossSquare r t)

theorem actual_root_loss_jet_mem (r t : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x) (j:J) :
    MemLp (actualRootLossJet r t j) 2 := by
  have h : Measurable (fun x=>slackLoss (r.f x) (t.f x)) :=
    (((r.fMeasure.sub t.fMeasure).max measurable_const).div r.fMeasure).ite
      (measurableSet_lt measurable_const r.fMeasure) measurable_const
  exact actual_fixed_real_multiplier_memLp volume _ _ h.aestronglyMeasurable (r.dfMem j) 1
    (fun x=>by rw [Real.norm_of_nonneg (actual_slack_loss_bounds _ _ (hr x) (ht x)).1]; exact (actual_slack_loss_bounds _ _ (hr x) (ht x)).2)

theorem actual_root_slack_E_bounds (r t : ActualPhysicalRootApprox d) :
    0≤actualRootH1DiffSquare r t ∧ 0≤actualRootLossSquare r t ∧ 0≤actualRootSlackE r t ∧
    Real.sqrt (∫ x,(t.f x-r.f x)^2)≤actualRootSlackE r t ∧
    ∀ j,Real.sqrt (∫ x,(t.df j x-r.df j x)^2)≤actualRootSlackE r t ∧
      Real.sqrt (∫ x,(actualRootLossJet r t j x)^2)≤actualRootSlackE r t := by
  have h1 : 0≤actualRootH1DiffSquare r t := add_nonneg (integral_nonneg fun _=>sq_nonneg _)
    (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _)
  have h2 : 0≤actualRootLossSquare r t := Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  refine ⟨h1,h2,add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_,?_⟩
  · unfold actualRootSlackE
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · intro j
    have hJ : (∫ x,(t.df j x-r.df j x)^2)≤∑ k:J,∫ x,(t.df k x-r.df k x)^2 :=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun k:J=>∫ x:E,(t.df k x-r.df k x)^2 ∂volume) (fun _ _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ j)
    have hLoss : (∫ x,(actualRootLossJet r t j x)^2)≤actualRootLossSquare r t :=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun k:J=>∫ x:E,(actualRootLossJet r t k x)^2 ∂volume) (fun _ _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ j)
    unfold actualRootSlackE
    exact ⟨(Real.sqrt_le_sqrt (hJ.trans (le_add_of_nonneg_left (integral_nonneg fun x=>sq_nonneg (t.f x-r.f x))))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)),
      (Real.sqrt_le_sqrt hLoss).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩

theorem actual_root_slack_E_eq_zero (r t : ActualPhysicalRootApprox d)
    (hEq : r.f=ᵐ[volume] t.f) : actualRootSlackE r t=0 := by
  have he : (∫ x,(t.f x-r.f x)^2)=0 := integral_eq_zero_of_ae (hEq.mono fun x hx=>by simp [hx])
  have hj (j:J) : (∫ x,(t.df j x-r.df j x)^2)=0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [hEq,actual_root_equality_jet_locality r t j] with x hx hy
      simp [hy hx])
  have hL (j:J) : (∫ x,(actualRootLossJet r t j x)^2)=0 := integral_eq_zero_of_ae (by
    filter_upwards [hEq] with x hx
    simp [actualRootLossJet,slackLoss,hx,sub_self])
  simp [actualRootSlackE,actualRootH1DiffSquare,actualRootLossSquare,he,hj,hL]

theorem actual_root_slack_E_zero_implies_eq (r t : ActualPhysicalRootApprox d) (hE : actualRootSlackE r t=0) :
    r.f=ᵐ[volume] t.f := by
  have h := (actual_root_slack_E_bounds r t).2.2.2.1
  rw [hE] at h
  have hI : (∫ x,(t.f x-r.f x)^2)=0 := by
    have hs : Real.sqrt (∫ x,(t.f x-r.f x)^2)=0 := le_antisymm h (Real.sqrt_nonneg _)
    have hq := Real.sq_sqrt (show 0≤(∫ x:E,(t.f x-r.f x)^2 ∂volume) from integral_nonneg fun x=>sq_nonneg _)
    rw [hs] at hq
    linarith
  have hD := t.fMem.sub r.fMem
  have hZ := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x=>sq_nonneg (t.f x-r.f x))
    ((memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD)).mp hI
  filter_upwards [hZ] with x hx
  exact (sub_eq_zero.mp (pow_eq_zero hx)).symm

#print axioms actual_root_loss_jet_mem
#print axioms actual_root_slack_E_bounds
#print axioms actual_root_slack_E_eq_zero
#print axioms actual_root_slack_E_zero_implies_eq
end LiebFiniteSpinSewing
