import SemidiskGeneralRadialLap
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def besselTestProfile (k:ℝ) (η:ℝ→ℝ) (r:ℝ):ℝ:=profile k r*η r

def besselRadialTest (k:ℝ) (η:ℝ→ℝ):Point→ℝ:=radialY (besselTestProfile k η)

theorem besselTestProfile_smooth (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η)
    (h0:∀ᶠ r in 𝓝 (0:ℝ),η r=0):ContDiff ℝ ∞ (besselTestProfile k η) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr:r=0
  · subst r
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h0] with t ht
    simp [besselTestProfile,ht]
  · exact (((j1_smooth.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id)).div contDiffAt_id hr).mul hη.contDiffAt)

theorem besselRadialTest_smooth (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {R:ℝ}
    (hs:tsupport η⊆Ioo 0 R):ContDiff ℝ ∞ (besselRadialTest k η) := by
  have h0:∀ᶠ r in 𝓝 (0:ℝ),η r=0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun H=>(lt_irrefl 0) (hs H).1)
  exact radialY_smooth (besselTestProfile_smooth k hη h0) (h0.mono (fun r hr=>by simp [besselTestProfile,hr]))

theorem besselRadialTest_compact (k:ℝ) {η:ℝ→ℝ} {R:ℝ}
    (hs:tsupport η⊆Ioo 0 R):HasCompactSupport (besselRadialTest k η) := by
  have hR:Continuous radius:=by unfold radius;fun_prop
  have hK:IsCompact {p:Point|radius p≤R}:=by
    have hC:IsClosed {p:Point|radius p≤R}:=isClosed_le hR continuous_const
    apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-|R|) |R| ×ˢ Icc (-|R|) |R|)).of_isClosed_subset hC
    intro p hp
    have hrad:radius p≥0:=radius_nonneg p
    have h2:radius p^2=p.1^2+p.2^2:=Real.sq_sqrt (by positivity)
    have h1:|p.1|≤radius p:=by
      apply (sq_le_sq₀ (abs_nonneg _) hrad).mp
      rw [sq_abs,h2];nlinarith
    have h3:|p.2|≤radius p:=by
      apply (sq_le_sq₀ (abs_nonneg _) hrad).mp
      rw [sq_abs,h2];nlinarith
    exact ⟨abs_le.mp (h1.trans (hp.trans (le_abs_self R))),abs_le.mp (h3.trans (hp.trans (le_abs_self R)))⟩
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  have hη:η (radius p)≠0:=by
    intro h
    exact hp (by simp [besselRadialTest,radialY,besselTestProfile,h])
  exact (hs (subset_tsupport η hη)).2.le

theorem besselRadialTest_nonneg (k:ℝ) {η:ℝ→ℝ} {R:ℝ}
    (hη:∀ r,0≤η r) (hs:tsupport η⊆Ioo 0 R)
    (hJ:∀ r∈Ioo 0 R,0≤scaledJ k r) {p:Point} (hp:0≤p.2):
    0≤besselRadialTest k η p := by
  by_cases H:η (radius p)=0
  · simp [besselRadialTest,radialY,besselTestProfile,H]
  · have hR:=hs (subset_tsupport η H)
    exact mul_nonneg hp (mul_nonneg (div_nonneg (hJ _ hR) hR.1.le) (hη _))

#print axioms besselTestProfile_smooth
#print axioms besselRadialTest_smooth
#print axioms besselRadialTest_compact
#print axioms besselRadialTest_nonneg
end SemidiskPhysical
