import LiebActualProductDiagonalLimit

/-! The literal sine-cosine cut in Lemma 5: the removed component and
the change in the retained component have the same scale-controlled
energy estimate. The actual angle and derivative bounds are exposed
at the weak chain-rule interface. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def tubeRemoved {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (θ : ℝ) (A : G) : G :=
  Real.cos θ • A
def tubeDeficit {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (θ : ℝ) (A : G) : G :=
  (1-Real.sin θ) • A

theorem actual_tube_cutoff_pointwise
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (θ : ℝ) (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/2) (A : G) :
    ‖tubeDeficit θ A‖≤‖tubeRemoved θ A‖ ∧ ‖tubeRemoved θ A‖≤‖A‖ := by
  have hs₀ : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hs₁ : Real.sin θ≤1 := Real.sin_le_one _
  have hc₀ : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hθ1⟩
  have hc₁ : Real.cos θ≤1 := Real.cos_le_one _
  have hh : 1-Real.sin θ≤Real.cos θ := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hs₁) hc₀).mp
    nlinarith only [Real.sin_sq_add_cos_sq θ,mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  unfold tubeDeficit tubeRemoved
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs₁),abs_of_nonneg hc₀]
  exact ⟨mul_le_mul_of_nonneg_right hh (norm_nonneg _),mul_le_of_le_one_left (norm_nonneg _) hc₁⟩

theorem actual_tube_cutoff_derivatives
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (θ : ℝ→ℝ) (A : ℝ→G) (t dθ : ℝ) (dA : G)
    (hθ : HasDerivAt θ dθ t) (hA : HasDerivAt A dA t) :
    HasDerivAt (fun t=>tubeRemoved (θ t) (A t))
      (Real.cos (θ t) • dA-((Real.sin (θ t))*dθ) • A t) t ∧
    HasDerivAt (fun t=>tubeDeficit (θ t) (A t))
      ((1-Real.sin (θ t)) • dA-((Real.cos (θ t))*dθ) • A t) t := by
  have hB := hθ.cos.smul hA
  have hC := (hθ.sin.const_sub 1).smul hA
  constructor
  · convert hB using 1
    simp [tubeRemoved,neg_smul,neg_mul,sub_eq_add_neg,add_comm]
  · convert hC using 1
    simp [tubeDeficit,neg_smul,sub_eq_add_neg,add_comm]

theorem actual_tube_directional_energy
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (θ dθ K : ℝ) (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/2)
    (hK : 0≤K) (hdθ : |dθ|≤K) (A dA : G) :
    ‖Real.cos θ • dA-(Real.sin θ*dθ) • A‖^2≤2*‖dA‖^2+2*K^2*‖A‖^2 ∧
    ‖(1-Real.sin θ) • dA-(Real.cos θ*dθ) • A‖^2≤2*‖dA‖^2+2*K^2*‖A‖^2 := by
  have hs₀ : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hs₁ : Real.sin θ≤1 := Real.sin_le_one _
  have hc₀ : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hθ1⟩
  have hc₁ : Real.cos θ≤1 := Real.cos_le_one _
  have hGen (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
      ‖x • dA-(y*dθ) • A‖^2≤2*‖dA‖^2+2*K^2*‖A‖^2 := by
    have h := norm_sub_le (x • dA) ((y*dθ) • A)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul] at h
    have h1 := mul_le_of_le_one_left (norm_nonneg dA) hx
    have h2 : |y| * |dθ|≤K := (mul_le_of_le_one_left (abs_nonneg _) hy).trans hdθ
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg A)
    have hh := h.trans (add_le_add h1 h3)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤‖dA‖+K*‖A‖)).mpr hh
    nlinarith only [hsq,sq_nonneg (‖dA‖-K*‖A‖)]
  exact ⟨hGen (Real.cos θ) (Real.sin θ) (by rwa [abs_of_nonneg hc₀]) (by rwa [abs_of_nonneg hs₀]),
    hGen (1-Real.sin θ) (Real.cos θ) (by rw [abs_of_nonneg (sub_nonneg.mpr hs₁)]; linarith only [hs₀])
      (by rwa [abs_of_nonneg hc₀])⟩

theorem actual_tube_Hardy_scaled_pointwise
    {G : Type*} [NormedAddCommGroup G] (A : G) (R ell : ℝ)
    (hR : 0<R) (hℓ : 0<ell) (hTube : R≤2*ell) :
    ‖A‖^2/ell^2≤4*(‖A‖/R)^2 := by
  have hR2 := (sq_le_sq₀ hR.le (by positivity : 0≤2*ell)).mpr hTube
  rw [div_pow,←mul_div_assoc]
  apply (div_le_div_iff₀ (sq_pos_of_pos hℓ) (sq_pos_of_pos hR)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hR2 (sq_nonneg ‖A‖)]

#print axioms actual_tube_cutoff_pointwise
#print axioms actual_tube_cutoff_derivatives
#print axioms actual_tube_directional_energy
#print axioms actual_tube_Hardy_scaled_pointwise
end
end LiebFiniteSpinSewing
