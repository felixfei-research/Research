import ASEPActualPalmFiniteFirstChaosExponential
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmFirstChaosCylinderDense (f:GlobalCloudL2) (hf:∀B,B.card≠1→f B=0):
    ∃ (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n B,B.card≠1→g n B=0)∧
      (∀n,‖actualPalmCylinderLp (V n) (g n) (hg n)‖≤‖f‖+1)∧
      Tendsto (fun n=>actualPalmCylinderLp (V n) (g n) (hg n)) atTop (𝓝 f):=by
  let A:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation f S
  have hA:Tendsto A atTop (𝓝 f):=lp.hasSum_single (by norm_num) f
  have hE:∀n:ℕ,∃S:Finset (Finset Site),dist (A S) f<1/((n:ℝ)+1):=by
    intro n
    obtain ⟨S,hS⟩:=Metric.tendsto_atTop.mp hA _ (by positivity:0<1/((n:ℝ)+1))
    exact ⟨S,hS S le_rfl⟩
  choose S hS using hE
  let V:=fun n=>(S n).biUnion id
  let g:=fun n=>fun B=>A (S n) B
  have hg:∀n B,¬B⊆V n→g n B=0:=fun n=>actualHomogeneousTruncationCylinderSupport f (S n)
  have he:∀n,actualPalmCylinderLp (V n) (g n) (hg n)=A (S n):=by intro n;apply lp.ext;rfl
  refine ⟨V,g,hg,fun n=>actualHomogeneousTruncationDegree 1 f hf (S n),?_,?_⟩
  · intro n
    rw [he]
    have H:=hS n
    rw [dist_eq_norm] at H
    have hN:1/((n:ℝ)+1)≤1:=by apply (div_le_iff₀ (by positivity:0<(n:ℝ)+1)).mpr; linarith [show 0≤(n:ℝ) by positivity]
    exact (norm_le_norm_sub_add (A (S n)) f).trans (by linarith)
  · simp_rw [he]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,HN⟩:=eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε))
    exact ⟨N,fun n hn=>(hS n).trans (HN n hn)⟩

theorem actualPalmFirstChaosCoefficientSquares (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    (∑x∈V,(g {x}).re^2)≤‖actualPalmCylinderLp V g hg‖^2:=by
  let f:=actualPalmCylinderLp V g hg
  have hS:Summable (fun B:Finset Site=>‖f B‖^2):=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  rw [show ‖actualPalmCylinderLp V g hg‖^2=∑'B:Finset Site,‖f B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f]
  calc
    _≤∑x∈V,‖f {x}‖^2:=by
      apply Finset.sum_le_sum
      intro x _
      change (g {x}).re^2≤‖g {x}‖^2
      rw [←sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
    _=∑B∈V.image (fun x=>({x}:Finset Site)),‖f B‖^2:=by
      rw [Finset.sum_image (fun _ _ _ _ h=>Finset.singleton_inj.mp h)]
    _≤_:=hS.sum_le_tsum _ (fun _ _=>sq_nonneg _)

#print axioms actualPalmFirstChaosCylinderDense
#print axioms actualPalmFirstChaosCoefficientSquares
end
end ASEPTwoPin
