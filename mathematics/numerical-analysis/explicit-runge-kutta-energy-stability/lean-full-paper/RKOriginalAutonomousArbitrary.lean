import RKOriginalCertificateBridge
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace ContDiff
namespace RKFullPaper
open RKUniform
noncomputable section

theorem arbitrary_auto_reduced_original {n} (A : Tableau n) (hr : RowSum A)
    (ho : SmoothClassicalOrder A 2) (h L : ℝ) (hh : 0<h) (hL : 0<L) :
    ∃ (m : ℕ) (_ : m≤n) (B : Tableau m), ReducedKeys B ∧ RowSum B ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E), step B t h u f=step A t h u f) ∧
      (FixedAuto A h L ↔ CertificateExists B (h*L)) ∧
      (¬ CertificateExists B (h*L) →
      let H := EuclideanSpace ℝ (Option (Fin m))
      ∃ f : RKClockHistory.ClockHilbert H → RKClockHistory.ClockHilbert H,
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
        (∀ z w, ‖f z-f w‖≤L*‖z-w‖) ∧ ∃ u, ‖u‖<‖step A 0 h u (fun _ z=>f z)‖) := by
  obtain ⟨m,hm,C,hC,hCrow,hStep⟩ := RKClockHistory.exists_reduced_row_sums_same_step (clockTableau A) hr
  let B := fromclockTableau C
  have hs (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E) :
      step B t h u f=step A t h u f := by
    rw [←clock_step_eq B,←clock_step_eq A]
    simpa [B] using hStep E t h u f
  have hBo : SmoothClassicalOrder B 2 := by
    intro E _ _ _ f y t hf hy
    obtain ⟨C,δ,hC,hδ,hb⟩ := ho E f y t hf hy
    exact ⟨C,δ,hC,hδ,fun z hz hzd=>by rw [hs]; exact hb z hz hzd⟩
  have hBred : ReducedKeys B := hC
  have hBrow : RowSum B := hCrow
  have hfail := compact_smooth_autonomous_failure_reduced B hBrow hBred hBo h L hh hL
  refine ⟨m,hm,B,hBred,hBrow,hs,?_,?_⟩
  · constructor
    · intro hAuto
      by_contra hn
      obtain ⟨f,hc,hcomp,hsem,hlip,u,hg⟩ := hfail hn
      rw [hs] at hg
      exact not_lt_of_ge (hAuto _ u f hsem hlip) hg
    · intro hc E _ _ _ u f hsem hlip
      rw [←hs]
      exact ((exact_uniform_criterion_for_reduced B hBred (h*L) (mul_pos hh hL)).mpr hc) E 0 h L u
        (fun _ x=>f x) hh.le hL.le le_rfl (fun _=>hsem) (fun _=>hlip)
  · intro hn
    obtain ⟨f,hc,hcomp,hsem,hlip,u,hg⟩ := hfail hn
    exact ⟨f,hc,hcomp,hsem,hlip,u,by rw [←hs]; exact hg⟩

end
end RKFullPaper
#print axioms RKFullPaper.arbitrary_auto_reduced_original
