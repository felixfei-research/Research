import LiebActualBoundedRootDCT
import LiebActualRegularizedBRootGraph

/-! Construct the original b of Lemma 4 as the actual scalar Dirichlet
root graph of the two nonnegative input roots, removing regularization
strongly in value and every Cartesian derivative. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualBGraphJet (δ : ℝ) (r s : ActualPhysicalRootApprox d) (j : J) (x : X) :=
  actualBRCoeff δ (r.f x) (s.f x)*r.df j x+actualBSCoeff δ (r.f x) (s.f x)*s.df j x

theorem actual_slack_B_root_Dirichlet_graph (Ω : Set X) (r s : ActualPhysicalRootApprox d)
    (hr : ActualRootDirichletSupported Ω r) (hs : ActualRootDirichletSupported Ω s)
    (hr0 : ∀ x,0≤r.f x) (hs0 : ∀ x,0≤s.f x)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ B : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω B ∧
      B.f=(fun x=>slackB δ (r.f x) (s.f x)) ∧ B.df=actualBGraphJet δ r s := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have hε n : 0<ε n := by unfold ε; positivity
  have hEL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose B hB hBf hBg using fun n=>actual_regularized_B_root_graph Ω r s hr hs δ (ε n) hδ hδ1 (hε n)
  let b x := slackB δ (r.f x) (s.f x)
  let R n x := actualRegularizedBRJet δ (ε n) (r.f x) (s.f x)
  let S n x := actualRegularizedBSJet δ (ε n) (r.f x) (s.f x)
  let R0 x := actualBRCoeff δ (r.f x) (s.f x)
  let S0 x := actualBSCoeff δ (r.f x) (s.f x)
  have hPoint x := actual_regularized_B_pointwise_limits δ hδ hδ1 ε hε hEL (r.f x) (s.f x) (hr0 x) (hs0 x)
  have hbm : Measurable b := actual_slack_b_measurable δ r.f s.f r.fMeasure s.fMeasure
  have hbMem : MemLp b 2 := by
    apply s.fMem.of_le_mul hbm.aestronglyMeasurable (c:=1)
    filter_upwards [] with x
    have h := (actual_slack_partition_bounds δ (r.f x) (s.f x) hδ.le hδ1 (hr0 x) (hs0 x)).2.2.2.2.2.2.2.1
    change ‖b x‖≤1*‖s.f x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (show 0≤b x from Real.sqrt_nonneg _),abs_of_nonneg (hs0 x)]
    exact h
  have hBstrong : Tendsto (fun n=>∫ x,((B n).f x-b x)^2) atTop (𝓝 0) := by
    apply actual_nonnegative_bounded_root_DCT volume (fun n=>(B n).f) b s.f
      (fun n=>(B n).fMem.aestronglyMeasurable) hbm.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq s.fMem.aestronglyMeasurable).mp s.fMem)
    · intro n x
      rw [hBf n]
      have h := actual_regularized_B_rad_bounds δ (ε n) (r.f x) (s.f x) hδ hδ1 (hε n)
      exact ⟨h.2.2.2.1,by simpa only [abs_of_nonneg (hs0 x)] using h.2.2.2.2⟩
    · intro x
      exact ⟨Real.sqrt_nonneg _,(actual_slack_partition_bounds δ (r.f x) (s.f x) hδ.le hδ1 (hr0 x) (hs0 x)).2.2.2.2.2.2.2.1⟩
    · intro x
      simp only [hBf]
      exact (hPoint x).1
  obtain ⟨C,hC,hCoeff⟩ := actual_regularized_B_coefficient_bound δ hδ hδ1
  have hRM n : Measurable (R n) := by
    change Measurable ((fun p : ℝ×ℝ=>actualRegularizedBRJet δ (ε n) p.1 p.2) ∘ fun x=>(r.f x,s.f x))
    exact (actual_regularized_B_coefficients_continuous δ (ε n) hδ hδ1 (hε n)).1.measurable.comp (r.fMeasure.prodMk s.fMeasure)
  have hSM n : Measurable (S n) := by
    change Measurable ((fun p : ℝ×ℝ=>actualRegularizedBSJet δ (ε n) p.1 p.2) ∘ fun x=>(r.f x,s.f x))
    exact (actual_regularized_B_coefficients_continuous δ (ε n) hδ hδ1 (hε n)).2.measurable.comp (r.fMeasure.prodMk s.fMeasure)
  have hR0M : Measurable R0 := by
    unfold R0 actualBRCoeff
    exact (((measurable_const.mul r.fMeasure).neg).div hbm).ite (measurableSet_lt r.fMeasure s.fMeasure) measurable_const
  have hS0M : Measurable S0 := by
    unfold S0 actualBSCoeff
    exact (s.fMeasure.div hbm).ite (measurableSet_lt r.fMeasure s.fMeasure)
      (measurable_const.ite (measurableSet_lt measurable_const s.fMeasure) measurable_const)
  have hR0B x : |R0 x|≤C := le_of_tendsto ((hPoint x).2.1.abs)
    (Eventually.of_forall fun n=>(hCoeff (ε n) (r.f x) (s.f x) (hε n)).1)
  have hS0B x : |S0 x|≤C := le_of_tendsto ((hPoint x).2.2.abs)
    (Eventually.of_forall fun n=>(hCoeff (ε n) (r.f x) (s.f x) (hε n)).2)
  have hbJet (n : ℕ) (j : J) (x : X) :
      (B n).df j x=R n x*r.df j x+S n x*s.df j x := by
    rw [hBg n]; rfl
  exact actual_generic_root_coefficient_limit Ω r s B hB b hbm hbMem R S R0 S0 hRM hSM hR0M hS0M
    C hC (fun n x=>(hCoeff (ε n) (r.f x) (s.f x) (hε n)).1)
    (fun n x=>(hCoeff (ε n) (r.f x) (s.f x) (hε n)).2) hR0B hS0B
    (fun x=>(hPoint x).2.1) (fun x=>(hPoint x).2.2) hbJet hBstrong
#print axioms actual_slack_B_root_Dirichlet_graph
end LiebFiniteSpinSewing
