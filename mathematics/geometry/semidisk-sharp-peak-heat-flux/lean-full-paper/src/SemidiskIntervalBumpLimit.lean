import SemidiskTwoBumpComparison
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def intervalBump (c d:ℝ) (h:c<d) (n:ℕ):ContDiffBump ((c+d)/2) where
  rIn:=(d-c)/2*(1-1/((n:ℝ)+2))
  rOut:=(d-c)/2
  rIn_pos:=by
    have hInv:1/((n:ℝ)+2)<1:=by
      apply (div_lt_iff₀ (by positivity :0<(n:ℝ)+2)).2
      have H : 0≤(n:ℝ):=by positivity
      linarith
    exact mul_pos (by linarith) (sub_pos.mpr hInv)
  rIn_lt_rOut:=by
    apply mul_lt_of_lt_one_right (by linarith)
    linarith [show 0<1/((n:ℝ)+2) by positivity]

theorem intervalBump_tsupport {c d:ℝ} (h:c<d) (n:ℕ):
    tsupport (intervalBump c d h n:ℝ→ℝ)=Icc c d := by
  rw [ContDiffBump.tsupport_eq]
  ext x
  rw [mem_closedBall,Real.dist_eq,abs_le,mem_Icc]
  change (-( (d-c)/2)≤x-(c+d)/2 ∧ x-(c+d)/2≤(d-c)/2)↔_
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]

theorem intervalBump_pointwise {c d:ℝ} (h:c<d) (x:ℝ):
    Tendsto (fun n=>(intervalBump c d h n:ℝ→ℝ) x) atTop
      (𝓝 ((Ioo c d).indicator (fun _=>1) x)) := by
  by_cases hx:x∈Ioo c d
  · rw [indicator_of_mem hx]
    have hX:dist x ((c+d)/2)<(d-c)/2:=by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hLim:Tendsto (fun n:ℕ=>(intervalBump c d h n).rIn) atTop (𝓝 ((d-c)/2)):=by
      have H:Tendsto (fun n:ℕ=>((n:ℝ)+2)⁻¹) atTop (𝓝 0):=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have H1:Tendsto (fun n:ℕ=>1-((n:ℝ)+2)⁻¹) atTop (𝓝 (1:ℝ)):=by simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub H
      simpa [intervalBump,one_div] using (tendsto_const_nhds (x:=(d-c)/2)).mul H1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLim.eventually (Ioi_mem_nhds hX)] with n hn
    exact (intervalBump c d h n).one_of_mem_closedBall (mem_closedBall.mpr hn.le) |>.symm
  · rw [indicator_of_notMem hx]
    have hX:(d-c)/2≤dist x ((c+d)/2):=by
      apply le_of_not_gt
      intro H
      rw [Real.dist_eq,abs_lt] at H
      exact hx ⟨by linarith [H.1],by linarith [H.2]⟩
    exact tendsto_const_nhds.congr (fun n=>((intervalBump c d h n).zero_of_le_dist hX).symm)

theorem intervalBump_integral_limit {W:ℝ→ℝ} (hW:LocallyIntegrable W volume) {c d:ℝ} (h:c<d):
    Tendsto (fun n=>∫ x,W x*intervalBump c d h n x) atTop
      (𝓝 (∫ x in Ioo c d,W x)) := by
  let bound:= (Icc c d).indicator (fun x=>|W x|)
  have hO:IntegrableOn (fun x=>|W x|) (Icc c d) volume:=(hW.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc c d))).abs
  have hI:Integrable bound:=hO.integrable_indicator measurableSet_Icc
  have hM:=hW.aestronglyMeasurable
  have H:Tendsto (fun n=>∫ x,W x*intervalBump c d h n x) atTop
      (𝓝 (∫ x,W x*(Ioo c d).indicator (fun _=>1) x)):=by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall (fun n=>hM.mul (intervalBump c d h n).continuous.aestronglyMeasurable)
    · filter_upwards with n
      filter_upwards with x
      by_cases hx:x∈Icc c d
      · dsimp [bound]
        rw [indicator_of_mem hx,abs_mul,abs_of_nonneg ((intervalBump c d h n).nonneg)]
        exact mul_le_of_le_one_right (abs_nonneg _) (intervalBump c d h n).le_one
      · have H:intervalBump c d h n x=0:=by
          by_contra H
          exact hx ((intervalBump_tsupport h n) ▸ subset_tsupport _ H)
        simp [bound,hx,H]
    · exact hI
    · exact ae_of_all _ (fun x=>tendsto_const_nhds.mul (intervalBump_pointwise h x))
  have hEq:(fun x=>W x*(Ioo c d).indicator (fun _=>1) x)=(Ioo c d).indicator W:=by
    funext x;by_cases hx:x∈Ioo c d <;> simp [hx]
  rwa [hEq,integral_indicator measurableSet_Ioo] at H

#print axioms intervalBump_tsupport
#print axioms intervalBump_pointwise
#print axioms intervalBump_integral_limit
end SemidiskPhysical
