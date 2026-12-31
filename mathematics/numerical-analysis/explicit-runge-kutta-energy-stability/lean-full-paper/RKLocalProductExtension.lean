import RKLocalSmoothExtension
open Filter Set Metric
open scoped Topology
namespace RKFullPaper
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_local_extend_product (f : ℝ × E → F) (t : ℝ) (x : E) (m : ℕ)
    (hf : ContDiffAt ℝ m f (t,x)) :
    ∃ g : ℝ × E → F, ContDiff ℝ m g ∧ g =ᶠ[𝓝 (t,x)] f := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := m) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let bt : ContDiffBump t := ⟨r/4,r/2,by positivity,by linarith⟩
  let bx : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let g : ℝ × E → F := fun z => (bt z.1 * bx z.2) • f z
  have hb : ContDiff ℝ m (fun z : ℝ × E => bt z.1 * bx z.2) :=
    (bt.contDiff.comp contDiff_fst).mul (bx.contDiff.comp contDiff_snd)
  refine ⟨g, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (t,x) r
    · exact hb.contDiffAt.smul ((hfs.mono hball z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    · have hOut : r ≤ max (dist z.1 t) (dist z.2 x) := by
        change r ≤ dist z (t,x)
        exact not_lt.mp (by simpa only [mem_ball] using hz)
      have hzero : g =ᶠ[𝓝 z] (fun _ => 0) := by
        rcases le_max_iff.mp hOut with h1 | h2
        · have hd : z.1 ∈ (closedBall t (r/2))ᶜ := by
            exact not_le_of_gt ((show r/2<r by linarith).trans_le h1)
          filter_upwards [continuous_fst.continuousAt (isClosed_closedBall.isOpen_compl.mem_nhds hd)] with w hw
          have hbz : bt w.1=0 := bt.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [mem_compl_iff,mem_closedBall] using hw)))
          simp [g,hbz]
        · have hd : z.2 ∈ (closedBall x (r/2))ᶜ := by
            exact not_le_of_gt ((show r/2<r by linarith).trans_le h2)
          filter_upwards [continuous_snd.continuousAt (isClosed_closedBall.isOpen_compl.mem_nhds hd)] with w hw
          have hbz : bx w.2=0 := bx.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [mem_compl_iff,mem_closedBall] using hw)))
          simp [g,hbz]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [continuous_fst.continuousAt bt.eventuallyEq_one, continuous_snd.continuousAt bx.eventuallyEq_one] with z hz1 hz2
    change bt z.1=1 at hz1
    change bx z.2=1 at hz2
    simp [g,hz1,hz2]

end RKFullPaper
#print axioms RKFullPaper.smooth_local_extend_product
