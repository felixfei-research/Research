import WassersteinQuarticC1

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace HermiteGap

abbrev quarticProfileL (R : ℕ) : ℝ → ℝ := flowProfile (quarticLin R)
abbrev quarticProfileQ (R : ℕ) : ℝ → ℝ := flowProfile (quarticQuad R)
abbrev quarticProfileNegL (R : ℕ) : ℝ → ℝ := flowProfile (-quarticLin R)

def quarticCutJet (R : ℕ) : Plane → E2 :=
  jetVector (quarticProfileNegL R) (quarticProfileQ R) +
    jetVector (quarticProfileQ R) (quarticProfileL R)

def quarticFullJet (z : Plane) : E2 := E2mk
  (z.1 * (z.2^3-3*z.2) - hermiteScalar z.1 * hermiteScalar z.2)
  (z.2 * (z.1^3-3*z.1) - hermiteScalar z.1 * hermiteScalar z.2)

theorem quartic_lin_c1 (R : ℕ) : ContDiff ℝ 1 (quarticLin R) := by
  unfold quarticLin
  exact ((quartic_cut_smooth R).of_le (by simp)).mul contDiff_id

theorem quartic_quad_c1 (R : ℕ) : ContDiff ℝ 1 (quarticQuad R) := by
  unfold quarticQuad
  exact ((quartic_cut_smooth R).of_le (by simp)).mul (by unfold hermiteScalar; fun_prop)

theorem quartic_profile_three (R : ℕ) :
  (Differentiable ℝ (quarticProfileL R) ∧ Continuous (deriv (quarticProfileL R))) ∧
  (Differentiable ℝ (quarticProfileQ R) ∧ Continuous (deriv (quarticProfileQ R))) ∧
  (Differentiable ℝ (quarticProfileNegL R) ∧ Continuous (deriv (quarticProfileNegL R))) := by
  refine ⟨flow_profile_c1 _ (quartic_lin_c1 R) (8*(R+1)) ?_,
    flow_profile_c1 _ (quartic_quad_c1 R) (8*(R+1)) ?_,
    flow_profile_c1 _ (quartic_lin_c1 R).neg (8*(R+1)) ?_⟩ <;>
    intro x hx <;> simp [quarticLin, quarticQuad, quartic_cut_zero R hx]

theorem exact_quartic_jet_on_cut_interior (R : ℕ) (z : Plane)
    (hx : |z.1|<R+1) (hy : |z.2|<R+1) :
    quarticCutJet R z = quarticFullJet z := by
  have l (x : ℝ) (h : |x|<R+1) : quarticLin R x = x ∧ deriv (quarticLin R) x = 1 := by
    have he : quarticLin R =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
      simp [quarticLin,quartic_cut_one R hy]
    refine ⟨by simp [quarticLin,quartic_cut_one R h], ?_⟩
    rw [he.deriv_eq,deriv_id]
  have q (x : ℝ) (h : |x|<R+1) : quarticQuad R x = hermiteScalar x ∧ deriv (quarticQuad R) x = 2*x := by
    have he : quarticQuad R =ᶠ[𝓝 x] hermiteScalar := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
      simp [quarticQuad,quartic_cut_one R hy]
    refine ⟨by simp [quarticQuad,quartic_cut_one R h], ?_⟩
    rw [he.deriv_eq]
    change deriv (fun t : ℝ => t^2-1) x = 2*x
    convert ((hasDerivAt_pow 2 x).sub_const 1).deriv using 1 <;> norm_num
  have hL := (quartic_lin_c1 R).differentiable le_rfl
  have hQ := (quartic_quad_c1 R).differentiable le_rfl
  have hLp := flow_profile_deriv_at_coordinate _ hL
  have hQp := flow_profile_deriv_at_coordinate _ hQ
  have hNp := flow_profile_deriv_at_coordinate _ hL.neg
  have hND (x : ℝ) : deriv (-quarticLin R) x = -deriv (quarticLin R) x := (hL x).hasDerivAt.neg.deriv
  have p1 := (gaussianPDFReal_pos 0 1 z.1 (by norm_num)).ne'
  have p2 := (gaussianPDFReal_pos 0 1 z.2 (by norm_num)).ne'
  apply WithLp.ofLp_injective
  change (jetPhysX _ _ z + jetPhysX _ _ z, jetPhysY _ _ z + jetPhysY _ _ z) = (_, _)
  congr 1 <;>
    simp only [jetPhysX, jetPhysY, flow_profile_value, hLp, hQp,hNp, Pi.neg_apply,
      hND, (l z.1 hx).1,(l z.1 hx).2,(l z.2 hy).1,(l z.2 hy).2,
      (q z.1 hx).1,(q z.1 hx).2,(q z.2 hy).1,(q z.2 hy).2, hermiteScalar] <;>
    field_simp <;> ring

end HermiteGap
