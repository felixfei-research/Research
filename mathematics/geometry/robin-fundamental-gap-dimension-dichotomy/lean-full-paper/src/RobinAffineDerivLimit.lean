import RobinAffineRoofLimit
import RobinClampedModeTrial
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace RobinFull
set_option maxHeartbeats 1200000
theorem affine_convex_deriv_limit (f:ℕ→ℝ→ℝ) {l x r a b:ℝ} (hl:l<x) (hr:x<r)
    (hC:∀ᶠ n in atTop,ConvexOn ℝ (Icc l r) (f n))
    (hD:∀ᶠ n in atTop,DifferentiableAt ℝ (f n) x)
    (hL:Tendsto (fun n=>f n l) atTop (𝓝 (a*l+b)))
    (hX:Tendsto (fun n=>f n x) atTop (𝓝 (a*x+b)))
    (hR:Tendsto (fun n=>f n r) atTop (𝓝 (a*r+b))) :
    Tendsto (fun n=>deriv (f n) x) atTop (𝓝 a) := by
  have h1:Tendsto (fun n=>slope (f n) l x) atTop (𝓝 a):=by
    have H:=(hX.sub hL).div_const (x-l)
    convert H using 1
    · funext n;rw [slope_def_field]
    · congr 1;field_simp [sub_ne_zero.mpr hl.ne'];ring
  have h2:Tendsto (fun n=>slope (f n) x r) atTop (𝓝 a):=by
    have H:=(hR.sub hX).div_const (r-x)
    convert H using 1
    · funext n;rw [slope_def_field]
    · congr 1;field_simp [sub_ne_zero.mpr hr.ne'];ring
  have hM: x∈Icc l r:=⟨hl.le,hr.le⟩
  have hL':l∈Icc l r:=⟨le_rfl,hl.le.trans hr.le⟩
  have hR':r∈Icc l r:=⟨hl.le.trans hr.le,le_rfl⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (hC.mp (hD.mono fun n hd hc=>hc.slope_le_deriv hL' hM hl hd))
    (hC.mp (hD.mono fun n hd hc=>hc.deriv_le_slope hM hR' hr hd))
theorem interval_lip_ae_derivative {f:ℝ→ℝ} {l r:ℝ} {C:NNReal} (h:l<r)
    (hL:LipschitzOnWith C f (Icc l r)) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l r→DifferentiableAt ℝ f x := by
  let g:=f∘modeClamp l r
  have hG:LipschitzWith (C*1) g:=by
    rw [←lipschitzOnWith_univ]
    exact hL.comp ((mode_clamp_lip l r).lipschitzOnWith (s:=univ)) (fun x _=>mode_clamp_mem h.le x)
  filter_upwards [hG.ae_differentiableAt] with x hx hX
  apply hx.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hX.1 hX.2] with t ht
  exact congrArg f (mode_clamp_eq (Ioo_subset_Icc_self ht)).symm
#print axioms affine_convex_deriv_limit
#print axioms interval_lip_ae_derivative
end RobinFull
