import LiebActualSlackWeightedEnergyBounds

/-! Both true Cartesian weighted numerator fields vanish in L² at
diagonal data using the actual root energy and the chosen small slack,
not any uniform positive lower bound on the slack. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualRootSlackDelta (r t : ActualPhysicalRootApprox d) := min (1/2:ℝ) (Real.sqrt (actualRootSlackE r t))
def actualRootSlackRadius (r t : ActualPhysicalRootApprox d) := Real.sqrt (Real.sqrt (actualRootSlackE r t))

theorem actual_root_slack_diagonal_scalars (r t : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,((t n).f x-r0.f x)^2) atTop (𝓝 0))
    (hRJ : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTJ : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hE : ∀ n,¬((r n).f=ᵐ[volume] (t n).f)) :
    (∀ n,0<actualRootSlackE (r n) (t n)) ∧
    Tendsto (fun n=>actualRootSlackE (r n) (t n)) atTop (𝓝 0) := by
  refine ⟨fun n=>lt_of_le_of_ne (actual_root_slack_E_bounds (r n) (t n)).2.2.1
    (Ne.symm (fun h=>hE n (actual_root_slack_E_zero_implies_eq _ _ h))),?_⟩
  have h := actual_root_slack_E_joint_continuity r t r0 r0 hr ht hr0 hr0 hR hT hRJ hTJ
  rwa [actual_root_slack_E_eq_zero r0 r0 (Filter.EventuallyEq.rfl)] at h

theorem actual_root_slack_diagonal_numerator_vanish (r t : ℕ→ActualPhysicalRootApprox d)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hE : ∀ n,0<actualRootSlackE (r n) (t n))
    (hlim : Tendsto (fun n=>actualRootSlackE (r n) (t n)) atTop (𝓝 0)) (j:J) :
    Tendsto (fun n=>∫ x,(actualWeightedThetaJet (actualRootSlackDelta (r n) (t n)) (r n) (t n) j x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x,(actualWeightedHJet (actualRootSlackDelta (r n) (t n)) (r n) (t n) j x)^2) atTop (𝓝 0) := by
  let D n := actualRootSlackDelta (r n) (t n)
  let En n := actualRootSlackE (r n) (t n)
  have hS := actual_slack_scale_rates En hE hlim
  have hd n : 0<D n ∧ D n≤1 := ⟨(hS.1 n).1,(hS.1 n).2.1.trans (by norm_num)⟩
  have hTh n := (actual_weighted_theta_h_vector_energy (D n) (r n) (t n) (hd n).1 (hd n).2 (hr n) (ht n)).1
  have hH n := (actual_weighted_theta_h_vector_energy (D n) (r n) (t n) (hd n).1 (hd n).2 (hr n) (ht n)).2
  have hBound (f : J→ℝ) (hf : ∀ k,0≤f k) : Real.sqrt (f j)≤Real.sqrt (∑ k,f k) :=
    Real.sqrt_le_sqrt (Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun k _=>hf k) (Finset.mem_univ j))
  have hB1 n : (∫ x:E,(actualWeightedThetaJet (D n) (r n) (t n) j x)^2 ∂volume)≤(En n)^2 := by
    have h := (hBound (fun k=>∫ x:E,(actualWeightedThetaJet (D n) (r n) (t n) k x)^2 ∂volume)
      (fun k=>integral_nonneg fun x=>sq_nonneg _)).trans (hTh n)
    exact (Real.sqrt_le_iff.mp h).2
  have hB2 n : (∫ x:E,(actualWeightedHJet (D n) (r n) (t n) j x)^2 ∂volume)≤(En n/D n)^2 := by
    have h := (hBound (fun k=>∫ x:E,(actualWeightedHJet (D n) (r n) (t n) k x)^2 ∂volume)
      (fun k=>integral_nonneg fun x=>sq_nonneg _)).trans (hH n)
    exact (Real.sqrt_le_iff.mp h).2
  refine ⟨squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hB1 ?_,
    squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hB2 ?_⟩
  · simpa only [zero_pow (by decide : (2:ℕ)≠0)] using hlim.pow 2
  · simpa only [zero_pow (by decide : (2:ℕ)≠0)] using hS.2.2.2.1.pow 2

#print axioms actual_root_slack_diagonal_scalars
#print axioms actual_root_slack_diagonal_numerator_vanish
end LiebFiniteSpinSewing
