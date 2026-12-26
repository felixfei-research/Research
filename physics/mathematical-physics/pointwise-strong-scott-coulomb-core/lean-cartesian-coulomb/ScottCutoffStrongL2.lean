import ScottDilatedCutoff

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

theorem bounded_weight_memLp (w:Space d→ℝ)(G:Space d→H)(hG:MemLp G 2 volume)
    (hw:AEStronglyMeasurable w volume){C:ℝ}(hC:0≤C)(hB:∀ x,‖w x‖≤C):
    MemLp (fun x=>w x • G x) 2 volume:=by
  apply (hG.norm.const_mul C).mono' (hw.smul hG.1)
  filter_upwards [] with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- Strong physical L² dominated convergence under uniformly bounded scalar
weights that eventually agree pointwise with the limiting scalar. -/
theorem bounded_weight_l2 (w:ℕ→Space d→ℝ)(G:Space d→H)(hG:MemLp G 2 volume)
    (hmem:∀ n,MemLp (fun x=>w n x • G x) 2 volume){C a:ℝ}(hC:0≤C)
    (hB:∀ n x,‖w n x‖≤C)(hEvt:∀ x,∀ᶠ n in atTop,w n x=a):
    Tendsto (fun n=>(hmem n).toLp _) atTop (𝓝 (a • hG.toLp G)):=by
  rw [←MemLp.toLp_const_smul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g:=fun n x=>‖w n x • G x-a • G x‖^2
  have hg(n:ℕ):AEStronglyMeasurable (g n) volume:=((hmem n).1.sub (hG.const_smul a).1).norm.pow 2
  have hbound(n:ℕ):∀ᵐ x ∂volume,‖g n x‖≤(C+‖a‖)^2*‖G x‖^2:=by
    filter_upwards [] with x
    change ‖‖w n x • G x-a • G x‖^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _),←sub_smul,norm_smul,mul_pow]
    have hh:‖w n x-a‖≤C+‖a‖:=(norm_sub_le _ _).trans (add_le_add_right (hB n x) _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _)
  have hpoint:∀ᵐ x ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [hEvt x] with n hn
    simp [g,hn]
  have hI:Integrable (fun x=>‖G x‖^2) volume:=(memLp_two_iff_integrable_sq_norm hG.1).mp hG
  have hD:=tendsto_integral_of_dominated_convergence _ hg (hI.const_mul ((C+‖a‖)^2)) hbound hpoint
  simp only [integral_zero] at hD
  have hSq:Tendsto (fun n=>‖(hmem n).toLp _-(hG.const_smul a).toLp _‖^2) atTop (𝓝 0):=by
    apply hD.congr
    intro n
    rw [←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hSq

def cutoffField (G:Space d→H)(n:ℕ):Space d→H:=fun x=>dilatedCutoff d n x • G x

theorem cutoff_field_smooth (G:Space d→H)(hC:ContDiff ℝ 2 G)(n:ℕ):ContDiff ℝ 2 (cutoffField G n):=
  (cutoff_smooth n).smul hC

theorem cutoff_field_support (G:Space d→H)(n:ℕ):HasCompactSupport (cutoffField G n):=
  (cutoff_support n).smul_right

theorem cutoff_field_memLp (G:Space d→H)(hG:MemLp G 2 volume)(n:ℕ):MemLp (cutoffField G n) 2 volume:=
  bounded_weight_memLp _ _ hG (cutoff_smooth n).continuous.aestronglyMeasurable zero_le_one
    (fun x=>by rw [Real.norm_of_nonneg (cutoff_nonnegative n x)];exact cutoff_le_one n x)

theorem cutoff_field_l2 (G:Space d→H)(hG:MemLp G 2 volume):
    Tendsto (fun n=>(cutoff_field_memLp G hG n).toLp _) atTop (𝓝 (hG.toLp G)):=by
  simpa only [one_smul] using bounded_weight_l2 (dilatedCutoff d) G hG
    (cutoff_field_memLp G hG) (C:=1) (a:=1) zero_le_one
    (fun n x=>by rw [Real.norm_of_nonneg (cutoff_nonnegative n x)];exact cutoff_le_one n x) cutoff_eventual_one

theorem cutoff_first_weight_l2 (G:Space d→H)(hG:MemLp G 2 volume)(e:Space d):
    ∃ (h:∀ n,MemLp (fun x=>realDir (dilatedCutoff d n) e x • G x) 2 volume),
      Tendsto (fun n=>(h n).toLp _) atTop (𝓝 (0:L)):=by
  obtain ⟨C,hC,hB⟩:=cutoff_first_uniform_bound e
  let h(n:ℕ):MemLp (fun x=>realDir (dilatedCutoff d n) e x • G x) 2 volume:=
    bounded_weight_memLp _ _ hG (realDir_contDiff _ (cutoff_smooth n) _).continuous.aestronglyMeasurable hC (hB n)
  exact ⟨h,by simpa only [zero_smul] using bounded_weight_l2 _ G hG h hC hB (a:=0) (fun x=>cutoff_first_eventual_zero x e)⟩

theorem cutoff_second_weight_l2 (G:Space d→H)(hG:MemLp G 2 volume)(e j:Space d):
    ∃ (h:∀ n,MemLp (fun x=>realDir (realDir (dilatedCutoff d n) j) e x • G x) 2 volume),
      Tendsto (fun n=>(h n).toLp _) atTop (𝓝 (0:L)):=by
  obtain ⟨C,hC,hB⟩:=cutoff_second_uniform_bound e j
  have hc(n:ℕ):Continuous (realDir (realDir (dilatedCutoff d n) j) e):=
    ((realDir_contDiff _ (cutoff_smooth n) _).continuous_fderiv (by norm_num)).clm_apply continuous_const
  let h(n:ℕ):MemLp (fun x=>realDir (realDir (dilatedCutoff d n) j) e x • G x) 2 volume:=
    bounded_weight_memLp _ _ hG (hc n).aestronglyMeasurable hC (hB n)
  exact ⟨h,by simpa only [zero_smul] using bounded_weight_l2 _ G hG h hC hB (a:=0) (fun x=>cutoff_second_eventual_zero x e j)⟩

end
end ScottKinetic
#print axioms ScottKinetic.bounded_weight_l2
#print axioms ScottKinetic.cutoff_field_l2
#print axioms ScottKinetic.cutoff_first_weight_l2
#print axioms ScottKinetic.cutoff_second_weight_l2
