import SemidiskGlobalGreenTest
import SemidiskZeroLevelGradient
import SemidiskPositiveCutoff
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem positiveProbe_test {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u)
    (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (hp:∀ z,0≤φ z)
    {δ:ℝ} (hδ:0<δ) :
    (∫ z,positiveProbe δ (mass Ω u z)*⟪actualGradient φ z,grad Ω u z⟫_ℝ)≤
      firstLambda Ω*(∫ z,positiveProbe δ (mass Ω u z)*(φ z*mass Ω u z)) := by
  obtain ⟨a,ha,hag⟩:=graph_comp u (positiveProbe δ) (positiveProbe_contDiff hδ)
    (positiveProbe_zero _) δ⁻¹ (inv_nonneg.mpr hδ.le)
    (fun t=>by rw [(positiveProbe_deriv hδ t).deriv]; exact positiveProbe_deriv_le hδ t)
    (positiveProbe_lip hδ)
  obtain ⟨C,hC,hB,hG⟩:=compact_test_bounds hφ hc
  obtain ⟨b,hbm,hbg⟩:=graph_mul a φ hφ C hC hB hG
  let m:=mass Ω u
  let g:=grad Ω u
  let F:Point→ℝ:=fun z=>positiveProbe δ (m z)*⟪actualGradient φ z,g z⟫_ℝ
  let P:Point→ℝ:=fun z=>φ z*positiveProbeDeriv δ (m z)*‖g z‖^2
  let B:Point→ℝ:=fun z=>positiveProbe δ (m z)*(φ z*m z)
  have H:=hu.2.2 b
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at H
  have hM:(∫ z,⟪mass Ω b z,m z⟫_ℝ)=∫ z,B z := by
    apply integral_congr_ae
    filter_upwards [ha,hbm] with z ha hb
    rw [hb,ha]
    change m z*(φ z*positiveProbe δ (m z))=_
    dsimp [B];ring
  have hG' : (∫ z,⟪grad Ω b z,g z⟫_ℝ)=∫ z,P z+F z := by
    apply integral_congr_ae
    filter_upwards [ha,hag,hbg] with z ha hg hb
    rw [hb,ha,hg,(positiveProbe_deriv hδ (m z)).deriv,inner_add_left,smul_smul,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    rfl
  have hFm:Integrable F := by
    have hfLp:MemLp (actualGradient φ) 2 (volume:Measure Point):=
      (endo_actual_gradient_cont (hφ.of_le (by simp))).memLp_of_hasCompactSupport (endo_actual_gradient_support hc)
    have hb0:Integrable (fun z=>‖actualGradient φ z‖*‖g z‖) :=
      hfLp.norm.integrable_mul (q:=2) (Lp.memLp g).norm
    apply hb0.mono'
    · exact ((positiveProbe_contDiff hδ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m)).mul
        ((endo_actual_gradient_cont (hφ.of_le (by simp))).aestronglyMeasurable.inner (Lp.aestronglyMeasurable g))
    · filter_upwards with z
      dsimp [F]
      rw [abs_mul,abs_of_nonneg (positiveProbe_bounds hδ (m z)).1]
      calc positiveProbe δ (m z)*‖⟪actualGradient φ z,g z⟫_ℝ‖≤‖⟪actualGradient φ z,g z⟫_ℝ‖ :=
             mul_le_of_le_one_left (norm_nonneg _) (positiveProbe_bounds hδ (m z)).2
           _≤‖actualGradient φ z‖*‖g z‖ := norm_inner_le_norm _ _
  have hPm:Integrable P := by
    have hG2:Integrable (fun z=>‖g z‖^2) := (Lp.memLp g).norm.integrable_sq
    apply (hG2.const_mul (C*δ⁻¹)).mono'
    · have hcont:Continuous (positiveProbeDeriv δ) := by unfold positiveProbeDeriv;exact Continuous.div (by fun_prop) (by fun_prop) (fun x=>pow_ne_zero _ (ne_of_gt (show 0<x^2+δ^2 by positivity)))
      exact (hφ.continuous.aestronglyMeasurable.mul (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m))).mul ((Lp.aestronglyMeasurable g).norm.pow 2)
    · filter_upwards with z
      dsimp [P]
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (‖g z‖))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hB z) (positiveProbe_deriv_le hδ (m z)) (abs_nonneg _) hC) (sq_nonneg _)
  have hPn:0≤∫ z,P z := integral_nonneg_of_ae (by
    filter_upwards [hu.2.1] with z hz
    dsimp [P]
    exact mul_nonneg (mul_nonneg (hp z) (positiveProbe_deriv_nonneg hδ hz)) (sq_nonneg _))
  rw [hM,hG',integral_add hPm hFm] at H
  change (∫ z,F z)≤firstLambda Ω*(∫ z,B z)
  linarith

theorem ground_global_subsolution {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u)
    (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (hp:∀ z,0≤φ z) :
    0≤∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z) := by
  let m:=mass Ω u
  let g:=grad Ω u
  let F:Point→ℝ:=fun z=>⟪actualGradient φ z,g z⟫_ℝ
  let B:Point→ℝ:=fun z=>φ z*m z
  have hGLp:MemLp (actualGradient φ) 2 (volume:Measure Point):=(endo_actual_gradient_cont (hφ.of_le (by simp))).memLp_of_hasCompactSupport (endo_actual_gradient_support hc)
  have hA:Integrable (fun z=>‖actualGradient φ z‖*‖g z‖) := hGLp.norm.integrable_mul (q:=2) (Lp.memLp g).norm
  have hφLp:MemLp φ 2 (volume:Measure Point):=hφ.continuous.memLp_of_hasCompactSupport hc
  have hB:Integrable (fun z=>|φ z| * |m z|) := (hφLp.norm.integrable_mul (q:=2) (Lp.memLp m).norm)
  have hF:Tendsto (fun n=>∫ z,positiveProbe (absDelta n) (m z)*F z) atTop (𝓝 (∫ z,F z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>‖actualGradient φ z‖*‖g z‖)
    · intro n
      exact ((positiveProbe_contDiff (absDelta_pos n)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m)).mul
        ((endo_actual_gradient_cont (hφ.of_le (by simp))).aestronglyMeasurable.inner (Lp.aestronglyMeasurable g))
    · exact hA
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (positiveProbe_bounds (absDelta_pos n) (m z)).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (positiveProbe_bounds (absDelta_pos n) (m z)).2).trans (norm_inner_le_norm _ _)
    · filter_upwards [grad_zero_on_level u] with z hz
      by_cases h0:m z=0
      · have hG:g z=0:=hz h0
        have hF0:F z=0:=by simp [F,hG]
        simp [hF0]
      · have HH:=positiveProbe_tendsto (m z)
        rw [if_neg h0] at HH
        simpa using HH.mul_const (F z)
  have hBlim:Tendsto (fun n=>∫ z,positiveProbe (absDelta n) (m z)*B z) atTop (𝓝 (∫ z,B z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>|φ z| * |m z|)
    · intro n
      exact ((positiveProbe_contDiff (absDelta_pos n)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m)).mul
        (hφ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable m))
    · exact hB
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (positiveProbe_bounds (absDelta_pos n) (m z)).1]
      dsimp [B]
      rw [abs_mul]
      exact mul_le_of_le_one_left (by positivity) (positiveProbe_bounds (absDelta_pos n) (m z)).2
    · filter_upwards with z
      by_cases h0:m z=0
      · simp [B,h0]
      · have HH:=positiveProbe_tendsto (m z)
        rw [if_neg h0] at HH
        simpa using HH.mul_const (B z)
  have hlim:=le_of_tendsto_of_tendsto' hF (hBlim.const_mul (firstLambda Ω)) (fun n=>positiveProbe_test u hu φ hφ hc hp (absDelta_pos n))
  rw [physical_green_test_full u φ hφ hc]
  have he:(∫ z,m z*φ z)=∫ z,B z:=by congr 1;funext z;dsimp [B];ring
  change 0≤firstLambda Ω*(∫ z,m z*φ z)-(∫ z,F z)
  rw [he]
  linarith

#print axioms positiveProbe_test
#print axioms ground_global_subsolution
end SemidiskPhysical
