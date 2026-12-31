import SemidiskAngularWronskianData
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem smooth_interval_lip {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f) (a b:ℝ):
    ∃ C:NNReal,LipschitzOnWith C f (Icc a b):=by
  obtain ⟨M,hM⟩:=(isCompact_Icc.image (hf.continuous_fderiv (by norm_num))).isBounded.exists_norm_le
  refine ⟨M.toNNReal,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _=>(hf.differentiable (by norm_num)).differentiableAt) ?_ (convex_Icc _ _)⟩
  intro x hx
  have H:=hM _ (mem_image_of_mem (fderiv ℝ f) hx)
  exact_mod_cast H.trans (le_max_left M 0)

theorem lip_product_interval {A F:ℝ→ℝ} {C D:NNReal} {a b:ℝ}
    (hA:LipschitzOnWith C A (Icc a b)) (hF:LipschitzOnWith D F (Icc a b)):
    ∃ K:NNReal,LipschitzOnWith K (fun r=>A r*F r) (Icc a b):=by
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨N,hN⟩:=isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  let M':NNReal:=M.toNNReal
  let N':NNReal:=N.toNNReal
  have hM' x (hx:x∈Icc a b):|A x|≤M':=(show |A x|≤M by simpa [Real.norm_eq_abs] using hM x hx).trans (le_max_left _ _)
  have hN' x (hx:x∈Icc a b):|F x|≤N':=(show |F x|≤N by simpa [Real.norm_eq_abs] using hN x hx).trans (le_max_left _ _)
  refine ⟨M'*D+N'*C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  calc
    |A x*F x-A y*F y|=|(A x-A y)*F x+A y*(F x-F y)|:=by ring_nf
    _≤|(A x-A y)*F x|+|A y*(F x-F y)|:=abs_add_le _ _
    _≤((C:ℝ)*dist x y)*(N':ℝ)+(M':ℝ)*((D:ℝ)*dist x y):=by
      rw [abs_mul,abs_mul]
      apply add_le_add
      · apply mul_le_mul _ (hN' x hx) (abs_nonneg _) (by positivity)
        simpa [Real.dist_eq] using hA.dist_le_mul x hx y hy
      · apply mul_le_mul (hM' y hy) _ (abs_nonneg _) (by positivity)
        simpa [Real.dist_eq] using hF.dist_le_mul x hx y hy
    _=_:=by push_cast;ring

#print axioms smooth_interval_lip
#print axioms lip_product_interval
end SemidiskPhysical
