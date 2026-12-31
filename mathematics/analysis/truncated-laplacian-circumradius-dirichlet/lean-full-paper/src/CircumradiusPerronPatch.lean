import CircumradiusPerronSmooth

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def physicalPerronPatch (u ψ : E→ℝ) (x : E) (r : ℝ) (y : E) : ℝ := by
  classical
  exact if y∈ball x r then min (u y) (ψ y) else u y

set_option maxHeartbeats 1700000 in
theorem physicalPerron_patch_member (D : Set E) (μ b : ℝ) (u ψ : E→ℝ)
    (hu : u∈physicalPerronFamily D μ b) (x : E) (r : ℝ) (hr : 0<r)
    (hball : ball x r⊆D) (hSmooth : ∀ y∈ball x r,ContDiffAt ℝ 2 ψ y)
    (hBound : ∀ y∈ball x r,b≤ψ y)
    (hRay : ∀ y∈ball x r,largestHessianRayleighValue ψ y+μ*ψ y≤0)
    (hCollar : ∀ y∈ball x r,r/2<dist y x → u y≤ψ y) :
    physicalPerronPatch u ψ x r∈physicalPerronFamily D μ b := by
  classical
  let w := physicalPerronPatch u ψ x r
  have heIn (y : E) (hy : y∈ball x r) :
      w =ᶠ[𝓝 y] (fun z=>min (u z) (ψ z)) :=
    (show ∀ᶠ z in 𝓝 y,z∈ball x r from isOpen_ball.mem_nhds hy).mono fun z hz=>by simp [w,physicalPerronPatch,hz]
  have heOut (y : E) (hy : y∉ball x r) : w =ᶠ[𝓝 y] u := by
    have hdist : r≤dist y x := le_of_not_gt hy
    have hnear : ∀ᶠ z in 𝓝 y,r/2<dist z x :=
      continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt (by linarith)
    filter_upwards [hnear] with z hz
    by_cases hzB : z∈ball x r
    · simp [w,physicalPerronPatch,hzB,min_eq_left (hCollar z hzB hz)]
    · simp [w,physicalPerronPatch,hzB]
  refine ⟨?_,?_,?_⟩
  · intro y hy
    by_cases hyB : y∈ball x r
    · have huC := hu.1 y hy
      have hψC := (hSmooth y hyB).continuousAt.continuousWithinAt (s:=closure D)
      have hEq : (fun z=>min (u z) (ψ z))=(fun z=>(u z+ψ z-|u z-ψ z|)/2) := by
        funext z
        rcases le_total (u z) (ψ z) with h|h
        · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
        · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
      have hmin : ContinuousWithinAt (fun z=>min (u z) (ψ z)) (closure D) y := by
        rw [hEq]
        exact ((huC.add hψC).sub (huC.sub hψC).abs).div_const 2
      exact hmin.congr_of_eventuallyEq ((heIn y hyB).filter_mono nhdsWithin_le_nhds)
        (heIn y hyB).self_of_nhds
    · exact (hu.1 y hy).congr_of_eventuallyEq ((heOut y hyB).filter_mono nhdsWithin_le_nhds)
        (heOut y hyB).self_of_nhds
  · intro y
    by_cases hyB : y∈ball x r
    · change w y∈Icc b 1
      rw [show w y=min (u y) (ψ y) from (heIn y hyB).self_of_nhds]
      exact ⟨le_min ((hu.2.1 y).1) (hBound y hyB),(min_le_left _ _).trans (hu.2.1 y).2⟩
    · change w y∈Icc b 1
      rw [(heOut y hyB).self_of_nhds]
      exact hu.2.1 y
  · intro y hy φ hφ hT e he
    change _+μ*w y≤0
    by_cases hyB : y∈ball x r
    · have hE := heIn y hyB
      by_cases h : u y≤ψ y
      · have hEq : w y=u y := hE.self_of_nhds.trans (min_eq_left h)
        rw [hEq]
        exact hu.2.2 y hy φ hφ ⟨hT.1.trans hEq,
          (hT.2.and hE).mono fun z hz=>by exact hz.1.trans (hz.2.le.trans (min_le_left _ _))⟩ e he
      · have hEq : w y=ψ y := hE.self_of_nhds.trans (min_eq_right (le_of_not_ge h))
        rw [hEq]
        exact smooth_rayleigh_implies_lower_test ψ φ y e μ (hSmooth y hyB) hφ he
          ⟨hT.1.trans hEq,(hT.2.and hE).mono fun z hz=>by
            exact hz.1.trans (hz.2.le.trans (min_le_right _ _))⟩ (hRay y hyB)
    · have hE := heOut y hyB
      rw [hE.self_of_nhds]
      exact hu.2.2 y hy φ hφ ⟨hT.1.trans hE.self_of_nhds,
        (hT.2.and hE).mono fun z hz=>hz.1.trans hz.2.le⟩ e he

#print axioms physicalPerron_patch_member
end
end Circumradius
