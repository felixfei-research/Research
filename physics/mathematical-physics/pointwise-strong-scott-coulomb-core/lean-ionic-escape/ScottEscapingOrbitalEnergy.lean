import ScottEscapingOrbital

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1500000

theorem compact_free_energy_integral (f:Space d→H)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    ⟪(compactFreeDom f hf hs:L),A (compactFreeDom f hf hs)⟫_ℂ=∫ x,⟪f x,negLap f x⟫_ℂ:=by
  rw [compact_free_map]
  change ⟪compactSmoothL2 f (hf.of_le (by norm_num)) hs,compactComponentLp Finset.univ f hf hs⟫_ℂ=_
  unfold compactSmoothL2 compactComponentLp
  exact l2_inner_physical _ _ _ _

theorem affine_scaled_energy (f:Space d→H)(hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)
    {a:ℝ}(ha:0<a)(b:Space d):
    let u:=compactFreeDom f ((contDiff_infty.mp hf) 2) hs
    let v:=compactFreeDom (affineScaledField f a b) ((contDiff_infty.mp (affine_scaled_smooth f hf a b)) 2)
      (affine_scaled_compact f hs ha b)
    (⟪(v:L),A v⟫_ℂ).re=a^2*(a^d)⁻¹*(⟪(u:L),A u⟫_ℂ).re:=by
  intro u v
  rw [show u=compactFreeDom f ((contDiff_infty.mp hf) 2) hs from rfl,
    show v=compactFreeDom (affineScaledField f a b) ((contDiff_infty.mp (affine_scaled_smooth f hf a b)) 2)
      (affine_scaled_compact f hs ha b) from rfl,compact_free_energy_integral,compact_free_energy_integral]
  simp_rw [affine_scaled_laplacian f ((contDiff_infty.mp hf) 2),affineScaledField,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_right]
  rw [integral_smul,affine_integral_scaling (fun x=>⟪f x,negLap f x⟫_ℂ) ha b]
  simp only [Complex.smul_re,smul_eq_mul]
  ring

end
end ScottKinetic
#print axioms ScottKinetic.compact_free_energy_integral
#print axioms ScottKinetic.affine_scaled_energy
