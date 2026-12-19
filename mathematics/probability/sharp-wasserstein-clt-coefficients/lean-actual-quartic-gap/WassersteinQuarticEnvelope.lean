import WassersteinQuarticTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace HermiteGap

def jetWeight (x : ℝ) := 1+x^2

theorem jetWeight_one (x : ℝ) : 1 ≤ jetWeight x := by unfold jetWeight; linarith [sq_nonneg x]
theorem jetWeight_nn (x : ℝ) : 0 ≤ jetWeight x := (zero_le_one).trans (jetWeight_one x)
theorem jetWeight_abs (x : ℝ) : |x| ≤ jetWeight x := by
  unfold jetWeight
  nlinarith [sq_nonneg (|x|-1), sq_abs x]
theorem jetWeight_hermite (x : ℝ) : |hermiteScalar x| ≤ jetWeight x := by
  unfold hermiteScalar jetWeight
  exact (abs_sub _ _).trans (by simp [abs_of_nonneg (sq_nonneg x),add_comm])

theorem cut_polynomial_values_bounds (R : ℕ) (x : ℝ) (hx : |quarticCut R x| ≤ 1) :
    |quarticLin R x| ≤ jetWeight x ∧ |quarticQuad R x| ≤ jetWeight x := by
  unfold quarticLin quarticQuad
  simp only [abs_mul]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hx).trans (jetWeight_abs _),
    (mul_le_of_le_one_left (abs_nonneg _) hx).trans (jetWeight_hermite _)⟩

theorem cut_polynomial_deriv_bounds (R : ℕ) (x C : ℝ) (hC : 0≤C)
    (hx : |quarticCut R x| ≤ 1) (hd : |deriv (quarticCut R) x| ≤ C) :
    |deriv (quarticLin R) x| ≤ (C+2)*jetWeight x ∧
      |deriv (quarticQuad R) x| ≤ (C+2)*jetWeight x := by
  have hCut := (((quartic_cut_smooth R).differentiable (by simp)) x).hasDerivAt
  have dL : deriv (quarticLin R) x = deriv (quarticCut R) x*x + quarticCut R x := by
    simpa only [quarticLin,id,mul_one] using (hCut.mul (hasDerivAt_id x)).deriv
  have dQ : deriv (quarticQuad R) x =
      deriv (quarticCut R) x * hermiteScalar x + quarticCut R x * (2*x) := by
    unfold quarticQuad hermiteScalar
    convert (hCut.mul ((hasDerivAt_pow 2 x).sub_const 1)).deriv using 1 <;> norm_num
  have h1 := jetWeight_one x
  constructor
  · rw [dL]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have B := mul_le_mul hd (jetWeight_abs x) (abs_nonneg _) hC
    have h2 : 0 ≤ C*jetWeight x := by positivity
    linarith
  · rw [dQ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have B := mul_le_mul hd (jetWeight_hermite x) (abs_nonneg _) hC
    have A := mul_le_mul hx (mul_le_mul_of_nonneg_left (jetWeight_abs x) (by norm_num : (0:ℝ)≤2))
      (by positivity) (by norm_num : (0:ℝ)≤1)
    linarith

theorem chart_jet_cancel_X (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (z : Plane) :
    jetPhysX (flowProfile f) (flowProfile g) z =
      -(deriv f z.2-z.2*f z.2)*g z.1 := by
  rw [jetPhysX, flow_profile_deriv_at_coordinate _ hf, flow_profile_value]
  field_simp [(gaussianPDFReal_pos 0 1 z.1 (by norm_num)).ne']
  <;> ring

theorem chart_jet_cancel_Y (f g : ℝ→ℝ) (hg : Differentiable ℝ g) (z : Plane) :
    jetPhysY (flowProfile f) (flowProfile g) z =
      (deriv g z.1-z.1*g z.1)*f z.2 := by
  rw [jetPhysY, flow_profile_deriv_at_coordinate _ hg, flow_profile_value]
  field_simp [(gaussianPDFReal_pos 0 1 z.2 (by norm_num)).ne']
  <;> ring

theorem chart_uniform_edit_norm : ∃ K≥0, ∀ R z,
    ‖trueCutVelocity R z‖ ≤ K * (jetWeight z.1 ^ 2 * jetWeight z.2 ^ 2) := by
  obtain ⟨C,C0,H⟩ := quartic_cut_bound_uniform
  have b0 := quartic_beta_pos.le
  let K := 2 * (hermiteA + quarticBeta * (2*(C+3)))
  refine ⟨K,by dsimp [K]; have := hermiteA_nn; positivity,?_⟩
  intro R z
  let E := jetWeight z.1 ^ 2 * jetWeight z.2 ^ 2
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have amp (i : ℝ) (w : ℝ) (hw : |w| ≤ jetWeight i) (d : ℝ) (hd : |d| ≤ (C+2)*jetWeight i) :
      |d-i*w| ≤ (C+3)*jetWeight i^2 := by
    have i0 := jetWeight_nn i
    have A := (mul_le_mul (jetWeight_abs i) hw (abs_nonneg _) i0)
    have P : jetWeight i ≤ jetWeight i^2 := by nlinarith [jetWeight_one i]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left P (show 0≤C+2 by linarith)]
  have pair (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
      (vf : ∀ x, |f x|≤jetWeight x) (vg : ∀ x, |g x|≤jetWeight x)
      (df : ∀ x, |deriv f x|≤(C+2)*jetWeight x) (dg : ∀ x, |deriv g x|≤(C+2)*jetWeight x) :
      |jetPhysX (flowProfile f) (flowProfile g) z| ≤ (C+3)*E ∧
      |jetPhysY (flowProfile f) (flowProfile g) z| ≤ (C+3)*E := by
    have X : jetWeight z.1 ≤ jetWeight z.1^2 := by nlinarith [jetWeight_one z.1]
    have Y : jetWeight z.2 ≤ jetWeight z.2^2 := by nlinarith [jetWeight_one z.2]
    constructor
    · rw [chart_jet_cancel_X f g hf, abs_mul, abs_neg]
      calc
        _ ≤ ((C+3)*jetWeight z.2^2)*jetWeight z.1^2 :=
          mul_le_mul (amp _ _ (vf _) _ (df _)) ((vg _).trans X)
            (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [E]; ring
    · rw [chart_jet_cancel_Y f g hg, abs_mul]
      calc
        _ ≤ ((C+3)*jetWeight z.1^2)*jetWeight z.2^2 :=
          mul_le_mul (amp _ _ (vg _) _ (dg _)) ((vf _).trans Y)
            (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [E]; ring
  have vL (x : ℝ) := (cut_polynomial_values_bounds R x (H R x).1).1
  have vQ (x : ℝ) := (cut_polynomial_values_bounds R x (H R x).1).2
  have dL (x : ℝ) := (cut_polynomial_deriv_bounds R x C C0 (H R x).1 (H R x).2).1
  have dQ (x : ℝ) := (cut_polynomial_deriv_bounds R x C C0 (H R x).1 (H R x).2).2
  have hL := (quartic_lin_c1 R).differentiable le_rfl
  have hQ := (quartic_quad_c1 R).differentiable le_rfl
  have hNeg (x : ℝ) : deriv (-quarticLin R) x = -deriv (quarticLin R) x := (hL x).hasDerivAt.neg.deriv
  have j1 := pair (-quarticLin R) (quarticQuad R) hL.neg hQ
    (fun x => by simpa using vL x) vQ (fun x => by simpa [hNeg x] using dL x) dQ
  have j2 := pair (quarticQuad R) (quarticLin R) hQ hL vQ vL dQ dL
  have w1 : jetWeight z.1 ≤ E := by
    dsimp [E]
    exact (show jetWeight z.1 ≤ jetWeight z.1^2 by nlinarith [jetWeight_one z.1]).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith [jetWeight_one z.2]))
  have w2 : jetWeight z.2 ≤ E := by
    dsimp [E]
    exact (show jetWeight z.2 ≤ jetWeight z.2^2 by nlinarith [jetWeight_one z.2]).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith [jetWeight_one z.1]))
  have fin (x j k : ℝ) (hx : |hermiteScalar x| ≤ E)
      (hj : |j| ≤ (C+3)*E) (hk : |k| ≤ (C+3)*E) :
      |hermiteA*hermiteScalar x+quarticBeta*(j+k)| ≤ (hermiteA+quarticBeta*(2*(C+3)))*E := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul,abs_of_nonneg hermiteA_nn,abs_of_nonneg b0]
    have H1 := mul_le_mul_of_nonneg_left hx hermiteA_nn
    have H2 := mul_le_mul_of_nonneg_left ((abs_add_le j k).trans (add_le_add hj hk)) b0
    linarith
  let x := hermiteA * hermiteScalar z.1 + quarticBeta *
      (jetPhysX (quarticProfileNegL R) (quarticProfileQ R) z +
        jetPhysX (quarticProfileQ R) (quarticProfileL R) z)
  let y := hermiteA * hermiteScalar z.2 + quarticBeta *
      (jetPhysY (quarticProfileNegL R) (quarticProfileQ R) z +
        jetPhysY (quarticProfileQ R) (quarticProfileL R) z)
  change ‖E2mk x y‖ ≤ K*E
  apply (E2_norm_le_add x y).trans
  have B1 := fin z.1 _ _ ((jetWeight_hermite _).trans w1) j1.1 j2.1
  have B2 := fin z.2 _ _ ((jetWeight_hermite _).trans w2) j1.2 j2.2
  change |x| + |y| ≤ K*E
  dsimp [K]
  linarith [show |x| ≤ _ from B1,show |y| ≤ _ from B2]

end HermiteGap
