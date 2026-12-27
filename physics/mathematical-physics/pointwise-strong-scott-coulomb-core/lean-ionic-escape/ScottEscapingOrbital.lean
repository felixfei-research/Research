import ScottFermionicEnergyCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2000000

def affineScaledField (f:Space d→H)(a:ℝ)(b:Space d)(x:Space d):H:=f (a • (x-b))

theorem affine_scaled_smooth (f:Space d→H)(hf:ContDiff ℝ ∞s f)(a:ℝ)(b:Space d):
    ContDiff ℝ ∞s (affineScaledField f a b):=
  hf.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem affine_scaled_compact (f:Space d→H)(hf:HasCompactSupport f){a:ℝ}(ha:0<a)(b:Space d):
    HasCompactSupport (affineScaledField f a b):=by
  obtain ⟨R,hR⟩:∃ R,tsupport f⊆closedBall 0 R:=hf.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall b (R/a))
  intro x hx
  have he:a • (x-b)∈tsupport f:=subset_tsupport _ hx
  have hn:‖a • (x-b)‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR he
  rw [norm_smul,Real.norm_of_nonneg ha.le] at hn
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ ha]
  linarith

theorem affine_scaled_first (f:Space d→H)(hf:ContDiff ℝ 1 f)(a:ℝ)(b e x:Space d):
    realDir (affineScaledField f a b) e x=a • realDir f e (a • (x-b)):=by
  let T:Space d→L[ℝ] Space d:=a • ContinuousLinearMap.id ℝ (Space d)
  have he:(fun x:Space d=>a • (x-b))=(fun x=>T x-a • b):=by funext y;simp [T,smul_sub]
  have hd:=((hf.differentiable (by norm_num)) (T x-a • b)).hasFDerivAt.comp x (T.hasFDerivAt.sub_const (a • b))
  unfold realDir affineScaledField
  change (fderiv ℝ (f ∘ fun x=>a • (x-b)) x) e=a • (fderiv ℝ f (a • (x-b))) e
  rw [he,hd.fderiv]
  simp [T,smul_sub]

theorem affine_scaled_second (f:Space d→H)(hf:ContDiff ℝ 2 f)(a:ℝ)(b e j x:Space d):
    realDir (realDir (affineScaledField f a b) j) e x=a^2 • realDir (realDir f j) e (a • (x-b)):=by
  have h1:realDir (affineScaledField f a b) j=fun y=>a • affineScaledField (realDir f j) a b y:=
    funext (affine_scaled_first f (hf.of_le (by norm_num)) a b j)
  have h2:ContDiff ℝ 1 (affineScaledField (realDir f j) a b):=
    (realDir_contDiff f hf j).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  rw [h1,realDir_const_smul _ h2,affine_scaled_first _ (realDir_contDiff f hf j),smul_smul,pow_two]

theorem affine_scaled_laplacian (f:Space d→H)(hf:ContDiff ℝ 2 f)(a:ℝ)(b x:Space d):
    negLap (affineScaledField f a b) x=a^2 • negLap f (a • (x-b)):=by
  unfold negLap
  change -(∑ i:Fin d,realDir (realDir (affineScaledField f a b) (kineticBasis i)) (kineticBasis i) x)=a^2 • -(∑ i:Fin d,realDir (realDir f (kineticBasis i)) (kineticBasis i) (a • (x-b)))
  simp only [affine_scaled_second f hf,←Finset.smul_sum,smul_neg]

theorem affine_integral_scaling {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g:Space d→V){a:ℝ}(ha:0<a)(b:Space d):
    (∫ x,g (a • (x-b)))=(a^d)⁻¹ • ∫ x,g x:=by
  let ν:Measure (Space d):=volume
  let F:=fun x=>g (a • x)
  have he:MeasurePreserving (fun x:Space d=> -b+x) ν ν:=measurePreserving_add_left ν (-b)
  calc
    _=(∫ x,F (-b+x) ∂ν):=by simp [F,ν,sub_eq_add_neg,add_comm]
    _=∫ x,F x ∂ν:=by
      exact he.integral_comp (by
        exact (Homeomorph.addLeft (-b)).measurableEmbedding) _
    _=_:=by
      simpa [F,finrank_euclideanSpace_fin] using (Measure.integral_comp_smul_of_nonneg ν g a (hR:=ha.le))

theorem affine_scaled_norm_sq (f:Space d→H)(hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)
    {a:ℝ}(ha:0<a)(b:Space d):
    ‖compactSmoothL2 (affineScaledField f a b) ((contDiff_infty.mp (affine_scaled_smooth f hf a b)) 0)
      (affine_scaled_compact f hs ha b)‖^2=
      (a^d)⁻¹*‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs‖^2:=by
  unfold compactSmoothL2
  rw [l2_norm_sq_physical,l2_norm_sq_physical]
  exact affine_integral_scaling (fun x=>‖f x‖^2) ha b

end
end ScottKinetic
#print axioms ScottKinetic.affine_scaled_smooth
#print axioms ScottKinetic.affine_scaled_compact
#print axioms ScottKinetic.affine_scaled_laplacian
#print axioms ScottKinetic.affine_integral_scaling
#print axioms ScottKinetic.affine_scaled_norm_sq
