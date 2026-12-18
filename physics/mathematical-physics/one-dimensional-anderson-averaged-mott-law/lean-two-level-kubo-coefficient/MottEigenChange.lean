import MottRadical
open Set MeasureTheory
open scoped ENNReal
namespace MottCoefficient

theorem difference_branch_deriv {D τ : ℝ} (hτ : 0<τ) (hD : 2*τ<D) :
    HasDerivAt (fun s=>radical s τ) (D/radical D τ) D := by
  have hpos : 0<D^2-4*τ^2 := by nlinarith
  have h : HasDerivAt (fun s : ℝ=>s^2-4*τ^2) (2*D) D := by
    simpa [id] using (((hasDerivAt_id D).pow 2).sub_const (4*τ^2))
  convert h.sqrt hpos.ne' using 1
  unfold radical
  ring

theorem difference_branch_image {τ : ℝ} (hτ : 0<τ) :
    (fun D=>radical D τ) '' Ioi (2*τ) = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨D,hD,rfl⟩
    exact Real.sqrt_pos.mpr (by nlinarith [show 2*τ<D from hD])
  · intro hu
    let D := Real.sqrt (u^2+4*τ^2)
    have hu' : 0<u := hu
    have hDsq : D^2=u^2+4*τ^2 := Real.sq_sqrt (by positivity)
    have hD0 : 0≤D := Real.sqrt_nonneg _
    have hD : 2*τ<D := by nlinarith [sq_pos_of_pos hu']
    refine ⟨D,hD,?_⟩
    unfold radical
    dsimp only
    rw [hDsq,add_sub_cancel_right,Real.sqrt_sq hu'.le]

theorem difference_branch_inj {τ : ℝ} (hτ : 0<τ) :
    InjOn (fun D=>radical D τ) (Ioi (2*τ)) := by
  intro a ha b hb h
  have ha' : 2*τ<a := ha
  have hb' : 2*τ<b := hb
  have ha2 : (radical a τ)^2=a^2-4*τ^2 := Real.sq_sqrt (by nlinarith)
  have hb2 : (radical b τ)^2=b^2-4*τ^2 := Real.sq_sqrt (by nlinarith)
  change radical a τ=radical b τ at h
  rw [h] at ha2
  exact (sq_eq_sq₀ (by linarith) (by linarith)).mp (by linarith)

theorem tuning_branches (m τ : ℝ) {D : ℝ} (hτ : 0<τ) (hD : 2*τ<D) :
    (upper (m+radical D τ/2) (m-radical D τ/2) τ,
     lower (m+radical D τ/2) (m-radical D τ/2) τ)=(m+D/2,m-D/2) ∧
    (upper (m-radical D τ/2) (m+radical D τ/2) τ,
     lower (m-radical D τ/2) (m+radical D τ/2) τ)=(m+D/2,m-D/2) := by
  have hDD : 0<D := by linarith
  have hRad : (radical D τ)^2=D^2-4*τ^2 := Real.sq_sqrt (by nlinarith)
  have hA : gap (m+radical D τ/2) (m-radical D τ/2) τ=D := by
    unfold gap
    rw [show (m+radical D τ/2-(m-radical D τ/2))=radical D τ by ring,
      hRad,sub_add_cancel,Real.sqrt_sq hDD.le]
  have hB : gap (m-radical D τ/2) (m+radical D τ/2) τ=D := by
    unfold gap
    rw [show (m-radical D τ/2-(m+radical D τ/2))= -radical D τ by ring,
      neg_sq,hRad,sub_add_cancel,Real.sqrt_sq hDD.le]
  constructor <;> apply Prod.ext <;> simp only [upper,lower] <;> simp only [hA,hB] <;> ring

/-- Physical separated-root change of variables. The two diagonal tuning signs
contribute equally when the test depends only on the two ordered roots. -/
theorem two_sign_tuning_coarea (m : ℝ) {τ : ℝ} (hτ : 0<τ)
    (f : ℝ→ℝ→ℝ≥0∞) :
    ((∫⁻ u in Ioi (0:ℝ),
      f (upper (m+u/2) (m-u/2) τ) (lower (m+u/2) (m-u/2) τ))+
    (∫⁻ u in Ioi (0:ℝ),
      f (upper (m-u/2) (m+u/2) τ) (lower (m-u/2) (m+u/2) τ))) =
    ∫⁻ D in Ioi (2*τ), ENNReal.ofReal (2*D/radical D τ) * f (m+D/2) (m-D/2) := by
  let F (sgn : ℝ) := fun u : ℝ =>
    f (upper (m+sgn*u/2) (m-sgn*u/2) τ) (lower (m+sgn*u/2) (m-sgn*u/2) τ)
  have base (s : ℝ) : (∫⁻ u in Ioi (0:ℝ), F s u) =
      ∫⁻ D in Ioi (2*τ), ENNReal.ofReal (|D/radical D τ|)*F s (radical D τ) := by
    rw [←difference_branch_image hτ]
    exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun D hD=>(difference_branch_deriv hτ hD).hasDerivWithinAt) (difference_branch_inj hτ) _
  have each (s : ℝ) (hs : s=1 ∨ s= -1) :
      (∫⁻ u in Ioi (0:ℝ), F s u) =
      ∫⁻ D in Ioi (2*τ), ENNReal.ofReal (D/radical D τ)*f (m+D/2) (m-D/2) := by
    rw [base]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro D hD
    have ht : 2*τ<D := hD
    have hp : 0<D := by linarith
    have hpR : 0<radical D τ := Real.sqrt_pos.mpr (by nlinarith)
    dsimp only
    rw [abs_of_nonneg ((div_pos hp hpR).le)]
    have hh := tuning_branches m τ hτ ht
    rcases hs with rfl|rfl
    · simp only [F,one_mul,Prod.mk.injEq] at *
      rw [hh.1.1,hh.1.2]
    · have e₁ : m+(-1:ℝ)*radical D τ/2=m-radical D τ/2 := by ring
      have e₂ : m-(-1:ℝ)*radical D τ/2=m+radical D τ/2 := by ring
      simp only [F,e₁,e₂,Prod.mk.injEq] at *
      rw [hh.2.1,hh.2.2]
  have eL : (fun u : ℝ=> f (upper (m+u/2) (m-u/2) τ) (lower (m+u/2) (m-u/2) τ))=F 1 := by
    funext u; simp [F]
  have eR : (fun u : ℝ=> f (upper (m-u/2) (m+u/2) τ) (lower (m-u/2) (m+u/2) τ))=F (-1) := by
    funext u
    simp [F]
    ring_nf
  rw [eL,eR,each 1 (Or.inl rfl),each (-1) (Or.inr rfl),←two_mul,
    ←lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro D hD
  have hC : ENNReal.ofReal (2*D/radical D τ)=2*ENNReal.ofReal (D/radical D τ) := by
    rw [mul_div_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  dsimp only
  rw [hC,mul_assoc]

end MottCoefficient
