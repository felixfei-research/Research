import RKLocalODERegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open Filter Set Metric
open scoped Topology
namespace RKFullPaper
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_local_extend (f : E → F) (x : E) (m : ℕ) (hf : ContDiffAt ℝ m f x) :
    ∃ g : E → F, ContDiff ℝ m g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := m) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let g : E → F := fun z => b z • f z
  refine ⟨g, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball x r
    · have hAt := (hfs.mono hball z hz).contDiffAt (isOpen_ball.mem_nhds hz)
      exact b.contDiffAt.smul hAt
    · have hOutside : z ∈ (closedBall x (r/2))ᶜ := by
        rw [mem_compl_iff,mem_closedBall]
        exact not_le_of_gt ((show r/2<r by linarith).trans_le (not_lt.mp (by simpa [mem_ball] using hz)))
      have hzero : g =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hOutside] with w hw
        have hbz : b w = 0 := b.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [mem_compl_iff,mem_closedBall] using hw)))
        simp [g,hbz]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    simp [g,hz]

end RKFullPaper
#print axioms RKFullPaper.smooth_local_extend
