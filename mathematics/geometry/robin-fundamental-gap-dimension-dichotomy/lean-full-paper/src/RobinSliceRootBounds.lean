import RobinSliceMuConvex
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
theorem even_root_monotone_pos : MonotoneOn evenRoot (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨hR,hX⟩:=evenRoot_pos_spec hx
  obtain ⟨hS,hY⟩:=evenRoot_pos_spec hy
  by_contra hn
  have H:=evenCurve_strictMono ⟨hS.1.le,hS.2⟩ ⟨hR.1.le,hR.2⟩ (lt_of_not_ge hn)
  linarith
theorem even_root_sq_upper {η : ℝ} (hη : 0<η) : (evenRoot η)^2≤η := by
  obtain ⟨hr,hE⟩:=evenRoot_pos_spec hη
  let r:=evenRoot η
  change r∈Ioo 0 (π/2) at hr
  have hcos:=cos_pos_of_mem_Ioo (show r∈Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩)
  have hT : r≤tan r := by
    have H : MonotoneOn (fun t : ℝ=>tan t-t) (Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht
        have hC : cos t≠0 := (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans_lt hr.2⟩).ne'
        exact ((continuousAt_tan.mpr hC).sub continuousAt_id).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hC : cos t≠0 := (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans hr.2⟩).ne'
        exact ((hasDerivAt_tan hC).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hC : cos t≠0 := (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans hr.2⟩).ne'
        have H := ((hasDerivAt_tan hC).sub (hasDerivAt_id t)).deriv
        change deriv (fun t=>tan t-t) t=_ at H
        rw [H]
        have h1 : (cos t)^2≤1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (cos t)) (abs_cos_le_one t) 2
        exact sub_nonneg.mpr ((one_le_div (sq_pos_of_ne_zero hC)).mpr h1)
    have HH:=H ⟨le_rfl,hr.1.le⟩ ⟨hr.1.le,le_rfl⟩ hr.1.le
    simpa [tan_zero,sub_zero] using HH
  have H:=mul_le_mul_of_nonneg_left hT hr.1.le
  unfold evenCurve at hE
  change r*tan r=η at hE
  nlinarith
theorem even_root_sq_two_sided {η : ℝ} (hη : 0<η) :
    min η 1/4≤(evenRoot η)^2 ∧ (evenRoot η)^2≤η := by
  refine ⟨?_,even_root_sq_upper hη⟩
  by_cases h : η≤1/2
  · have H:=even_root_square_ge_eta_sub_sq hη
    have H2:=mul_nonneg hη.le (show 0≤1/2-η by linarith)
    exact (div_le_div_of_nonneg_right (min_le_left η 1) (by norm_num : 0≤(4:ℝ))).trans (by nlinarith)
  · have hM:=even_root_monotone_pos (show (1/2:ℝ)∈Ioi 0 by norm_num) (show η∈Ioi 0 from hη) (by linarith)
    have hP : 0≤evenRoot (1/2):=(evenRoot_pos_spec (by norm_num : 0<(1/2:ℝ))).1.1.le
    have H:=pow_le_pow_left₀ hP hM 2
    have H2:=even_root_square_ge_eta_sub_sq (by norm_num : 0<(1/2:ℝ))
    have H3 : min η 1≤1 := min_le_right _ _
    linarith
theorem slice_mu_threshold_bounds {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    min (w*β/2) 1/w^2≤sliceUnitMu β w ∧ sliceUnitMu β w≤π^2/w^2 := by
  have hη : 0<w*β/2:=by positivity
  have H:=(even_root_sq_two_sided hη).1
  have H2:=(evenRoot_pos_spec hη).1
  unfold sliceUnitMu
  rw [div_pow]
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0<w/2))).mpr
    have he : (min (w*β/2) 1/w^2)*(w/2)^2=min (w*β/2) 1/4:=by field_simp [hw.ne'];ring
    rwa [he]
  · have hE : π^2/w^2=(π/2)^2/(w/2)^2:=by field_simp [hw.ne']
    rw [hE]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ H2.1.le H2.2.le 2) (sq_nonneg _)
#print axioms even_root_monotone_pos
#print axioms even_root_sq_upper
#print axioms even_root_sq_two_sided
#print axioms slice_mu_threshold_bounds
end RobinFull
