import TFIMWeightedDiffusionCore
namespace SignedTFIM
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
noncomputable def adjD (V : E → ℝ) (u : E) (f : E → ℝ) (x : E) :=
  dirD u V x * f x - dirD u f x

theorem dirD_adjD (V f : E → ℝ) (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (u v : E) :
    dirD v (adjD V u f) = fun x => adjD V u (dirD v f) x + dirD v (dirD u V) x * f x := by
  funext x
  have h₁ := (dirD_contDiff u V hV (m := 1) (by norm_num)).differentiable le_rfl x
  have h₂ := hf.differentiable (by norm_num) x
  have h₃ := (dirD_contDiff u f hf (m := 1) (by norm_num)).differentiable le_rfl x
  have h := ((h₁.hasFDerivAt.mul h₂.hasFDerivAt).sub h₃.hasFDerivAt).fderiv
  unfold adjD
  change (fderiv ℝ (dirD u V * f - dirD u f) x) v = _
  rw [h]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change dirD u V x * dirD v f x + f x * dirD v (dirD u V) x -
      dirD v (dirD u f) x = _
  rw [dirD_commute v u f hf]
  ring

theorem adjD_commute (V f : E → ℝ) (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (u v : E) :
    adjD V v (adjD V u f) = adjD V u (adjD V v f) := by
  funext x
  have h := congrFun (dirD_adjD V f hV hf u v) x
  have H := congrFun (dirD_adjD V f hV hf v u) x
  unfold adjD at *
  rw [h,H,dirD_commute v u f hf,dirD_commute v u V hV]
  ring

theorem adjD_contDiff1 (V f : E → ℝ) (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (u : E) :
    ContDiff ℝ 1 (adjD V u f) :=
  ((dirD_contDiff u V hV (by norm_num)).mul (hf.of_le (by norm_num))).sub
    (dirD_contDiff u f hf (by norm_num))

theorem adjD_add (V f g : E → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v x : E) :
    adjD V v (f+g) x = adjD V v f x + adjD V v g x := by
  unfold adjD dirD
  rw [fderiv_add (hf x) (hg x), ContinuousLinearMap.add_apply]
  simp only [Pi.add_apply]
  ring

theorem gibbsGenerator_adjoint_commutator (basis : I → E) (V f : E → ℝ)
    (hV : ContDiff ℝ 3 V) (hf : ContDiff ℝ 3 f) (u x : E) :
    gibbsGenerator basis V (adjD V u f) x =
      adjD V u (gibbsGenerator basis V f) x +
        ∑ i, adjD V (basis i) (fun y => dirD (basis i) (dirD u V) y * f y) x := by
  have hV₂ : ContDiff ℝ 2 V := hV.of_le (by norm_num)
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd (v : E) : ContDiff ℝ 2 (dirD v f) := dirD_contDiff v f hf (by norm_num)
  have he (v : E) : ContDiff ℝ 1 (fun y => dirD v (dirD u V) y * f y) :=
    (dirD_contDiff v _ (dirD_contDiff u V hV (m := 2) (by norm_num)) (by norm_num)).mul
      (hf.of_le (by norm_num))
  have h' : gibbsGenerator basis V f = fun y => ∑ i, adjD V (basis i) (dirD (basis i) f) y := rfl
  have F (i : I) : DifferentiableAt ℝ (adjD V (basis i) (dirD (basis i) f)) x :=
    (adjD_contDiff1 V _ hV₂ (hd (basis i)) _).differentiable le_rfl x
  have hs : adjD V u (gibbsGenerator basis V f) x =
      ∑ i, adjD V u (adjD V (basis i) (dirD (basis i) f)) x := by
    rw [h']
    change dirD u V x * (∑ i, adjD V (basis i) (dirD (basis i) f) x) -
      dirD u (fun y => ∑ i, adjD V (basis i) (dirD (basis i) f) y) x =
      ∑ i, (dirD u V x * adjD V (basis i) (dirD (basis i) f) x -
        dirD u (adjD V (basis i) (dirD (basis i) f)) x)
    rw [dirD_finset_sum _ _ _ F, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hs, ← Finset.sum_add_distrib]
  unfold gibbsGenerator
  apply Finset.sum_congr rfl
  intro i _
  let v := basis i
  change adjD V v (dirD v (adjD V u f)) x = _
  rw [dirD_adjD V f hV₂ hf₂ u v]
  change adjD V v (adjD V u (dirD v f) + (fun y => dirD v (dirD u V) y * f y)) x = _
  rw [adjD_add V _ _ ((adjD_contDiff1 V _ hV₂ (hd v) u).differentiable le_rfl)
    ((he v).differentiable le_rfl)]
  rw [adjD_commute V (dirD v f) hV₂ (hd v) u v]

#print axioms gibbsGenerator_adjoint_commutator
end SignedTFIM
