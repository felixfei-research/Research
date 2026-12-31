import SemidiskIntervalBumpLimit
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem smooth_weak_nonneg {W:ℝ→ℝ} (hW:LocallyIntegrable W volume) {R:ℝ} (hR:0<R)
    (near:∀ ε>0,∃ δ>0,δ<R ∧ ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) δ),|W r|≤ε)
    (weak:∀ η:ℝ→ℝ,ContDiff ℝ ∞ η→(∀ r,0≤η r)→tsupport η⊆Ioo 0 R→(∫ r,W r*deriv η r)≤0):
    ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) R),0≤W r:=by
  apply ae_nonneg_of_positive_interval_integrals W hW R
  intro c d hc hcd hd
  by_contra H
  let ε:=-(∫x in c..d,W x)/(2*(d-c))
  have hε:0<ε:=div_pos (neg_pos.mpr (lt_of_not_ge H)) (by linarith)
  obtain ⟨δ,hδ,hδR,hnear⟩:=near ε hε
  let s:=min δ c/4
  have hs:0<s:=by dsimp [s];positivity
  have hSδ:3*s<δ:=by dsimp [s];linarith [min_le_left δ c]
  have hSc:3*s<c:=by dsimp [s];linarith [min_le_right δ c]
  let Lb:ContDiffBump (2*s):=⟨s/4,s/2,by positivity,by linarith⟩
  let L:=Lb.normed volume
  have hL:ContDiff ℝ ∞ L:=Lb.contDiff_normed
  have hLc:HasCompactSupport L:=Lb.hasCompactSupport_normed
  have hLp:∀ x,0≤L x:=Lb.nonneg_normed
  have hLn:(∫x,L x)=1:=Lb.integral_normed
  have hLs:tsupport L⊆Ioo s (3*s):=by
    have H:tsupport L⊆closedBall (2*s) (s/2):=by
      apply closure_minimal _ isClosed_closedBall
      rw [show Function.support L=ball (2*s) (s/2) from Lb.support_normed_eq]
      exact ball_subset_closedBall
    intro x hx
    have hh:=H hx
    rw [mem_closedBall,Real.dist_eq,abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hLlower:-ε≤∫x,W x*L x:=by
    have hWL:=locallyIntegrable_compact_mul hW hL.continuous hLc
    have hLI:=hL.continuous.integrable_of_hasCompactSupport (μ:=volume) hLc
    have hN:=hnear.filter_mono (ae_mono (Measure.restrict_mono (show Ioo s (3*s)⊆Ioo 0 δ from fun x hx=>⟨hs.trans hx.1,hx.2.trans hSδ⟩) le_rfl))
    rw [ae_restrict_iff' measurableSet_Ioo] at hN
    have H:=integral_mono_ae (hLI.const_mul (-ε)) hWL (by
      filter_upwards [hN] with x hx
      by_cases ht:x∈Ioo s (3*s)
      · exact mul_le_mul_of_nonneg_right (abs_le.mp (hx ht)).1 (hLp x)
      · have h0:L x=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>ht (hLs h)) |>.self_of_nhds
        rw [h0,mul_zero,mul_zero])
    rwa [integral_const_mul,hLn,mul_one] at H
  let c':=(3*s+c)/2
  let d':=(d+R)/2
  have hc':3*s<c':=by dsimp [c'];linarith
  have hcc':c'<c:=by dsimp [c'];linarith
  have hdd':d<d':=by dsimp [d'];linarith
  have hd'R:d'<R:=by dsimp [d'];linarith
  have hComp(n:ℕ): -ε*(∫x,intervalBump c d hcd n x)≤∫ x,W x*intervalBump c d hcd n x:=by
    let Br:=intervalBump c d hcd n
    let B:=Br.normed volume
    have hBs:tsupport B⊆Ioo c' d':=by
      have H:tsupport B⊆closedBall ((c+d)/2) ((d-c)/2):=by
        apply closure_minimal _ isClosed_closedBall
        rw [show Function.support B=ball ((c+d)/2) ((d-c)/2) from Br.support_normed_eq]
        exact ball_subset_closedBall
      intro x hx
      have hh:=H hx
      rw [mem_closedBall,Real.dist_eq,abs_le] at hh
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have H:=smooth_two_bump_comparison hW weak hL Br.contDiff_normed hLp Br.nonneg_normed hLn Br.integral_normed
      hs (by linarith : s<3*s) hc'.le (hcc'.trans (hcd.trans hdd')) hd'R hLs hBs
    have H':-ε≤∫ x,W x*B x:=hLlower.trans H
    simp only [B,ContDiffBump.normed_def,←mul_div_assoc,integral_div] at H'
    exact (le_div_iff₀ Br.integral_pos).mp H'
  have hWI:=intervalBump_integral_limit hW hcd
  have hBI:=intervalBump_integral_limit (W:=fun _:ℝ=>1) (locallyIntegrable_const 1) hcd
  simp only [one_mul] at hBI
  have Hlim:=le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hBI) hWI (Eventually.of_forall hComp)
  rw [setIntegral_const,smul_eq_mul] at Hlim
  change -ε*((volume (Ioo c d)).toReal*1)≤_ at Hlim
  rw [Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le),mul_one,
    restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le hcd.le] at Hlim
  have hEq:-ε*(d-c)= (∫x in c..d,W x)/2:=by dsimp [ε];field_simp [sub_ne_zero.mpr hcd.ne']
  rw [hEq] at Hlim
  linarith

#print axioms smooth_weak_nonneg
end SemidiskPhysical
