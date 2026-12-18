import BGKPeriod

noncomputable section
namespace BGKEnergyOrbit
open Set

theorem period_of_bounded_primitive {φ E : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt φ (-E x) x) {x₀ : ℝ} (hmax : ∀ x, φ x≤φ x₀)
    {p : ℝ} (hp : Function.Periodic E p) : Function.Periodic φ p := by
  let f := fun x => φ (x+p)-φ x
  have hf (x : ℝ) : HasDerivAt f 0 x := by
    have A := ((hd (x+p)).comp x ((hasDerivAt_id x).add_const p)).sub (hd x)
    simpa [f, Function.comp_def, hp x] using A
  have H := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv)
  intro x
  have hx := H x x₀
  have hy := H x (x₀-p)
  change φ (x+p)-φ x=φ (x₀+p)-φ x₀ at hx
  change φ (x+p)-φ x=φ (x₀-p+p)-φ (x₀-p) at hy
  rw [sub_add_cancel] at hy
  linarith [hmax (x₀+p),hmax (x₀-p)]

theorem conjugate_oscillator {H Ψ J : ℝ → ℝ} {a k d : ℝ}
    (ha : 0<a) (hk : 0<k) (hd : 0<d)
    (hJ : Continuous J) (hpos : ∀ z ∈ Icc (-a) a, d≤J z)
    (hΨ : ∀ z ∈ Icc (-a) a, HasDerivAt Ψ (J z) z)
    (hmono : StrictMonoOn Ψ (Icc (-a) a))
    (hH : ∀ z ∈ Icc (-a) a, H (Ψ z) = -(k^2*z)/J z) :
    ∃ φ E : ℝ → ℝ, ∃ P>0,
      (∀ x, φ x ∈ Set.image Ψ (Icc (-a) a)) ∧
      (∀ x, HasDerivAt φ (-E x) x) ∧ (∀ x, HasDerivAt E (-H (φ x)) x) ∧
      Function.Periodic φ P ∧ Function.Periodic E P ∧
      (∃ x, E x≠0) ∧ (∀ p>0, Function.Periodic E p → P≤p) := by
  let u := fun t => J (a*Real.cos t)/k
  have hz (t : ℝ) : a*Real.cos t ∈ Icc (-a) a := by
    constructor <;> nlinarith [Real.neg_one_le_cos t,Real.cos_le_one t]
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hup : Function.Periodic u (2*Real.pi) := by intro t; simp [u,Real.cos_add_two_pi]
  have hlow (t : ℝ) : d/k≤u t := div_le_div_of_nonneg_right (hpos _ (hz t)) hk.le
  obtain ⟨e,he,hed⟩ := clock_inverse (div_pos hd hk) hu hlow
  obtain ⟨hp,hpF,hpm⟩ := cosine_clock_minimal hu hup e he
  let θ := fun x => e.symm x
  let Φ := fun x => Ψ (a*Real.cos (θ x))
  let E := fun x => a*k*Real.sin (θ x)
  let P := clock u (2*Real.pi)
  have hdiff (x : ℝ) : HasDerivAt Φ (-E x) x ∧ HasDerivAt E (-H (Φ x)) x := by
    have hpj := hd.trans_le (hpos _ (hz (θ x)))
    have hθ : HasDerivAt θ (k/J (a*Real.cos (θ x))) x := by
      have T := hed x
      convert T using 1
      simp only [u,θ,one_div,inv_div]
    obtain ⟨h₁,h₂⟩ := energy_angle_derivatives Ψ θ x a k _ hpj.ne' hθ (hΨ _ (hz _))
    constructor
    · convert h₁ using 1 <;> simp [Φ,E] <;> ring
    · have T := h₂.neg
      rw [show -H (Φ x) = - (-(a*k^2*Real.cos (θ x))/J (a*Real.cos (θ x))) by
        dsimp only [Φ]; rw [hH _ (hz _)]; congr 2 <;> ring]
      convert T using 1
      funext t
      simp [E]
  have hshift (x : ℝ) : θ (x+P)=θ x+2*Real.pi := by
    apply e.injective
    change e (e.symm (x+P))=e (e.symm x+2*Real.pi)
    rw [e.apply_symm_apply,he,clock_shift hu hup,←he,e.apply_symm_apply]
  have hmax (x : ℝ) : Φ x≤Φ (e 0) := by
    simp only [Φ,θ,e.symm_apply_apply,Real.cos_zero,mul_one]
    exact hmono.monotoneOn (hz _) ⟨by linarith,le_rfl⟩ (by nlinarith [Real.cos_le_one (e.symm x)])
  refine ⟨Φ,E,P,hp,(fun x => ⟨_,hz (θ x),rfl⟩),fun x => (hdiff x).1,fun x => (hdiff x).2,?_ ,?_ ,?_ ,?_⟩
  · intro x
    simpa [Φ,θ] using congrArg (fun z => Ψ (a*z)) (hpF x)
  · intro x
    simp only [E,hshift,Real.sin_add_two_pi]
  · refine ⟨e (Real.pi/2),?_⟩
    simpa [E,θ,Real.sin_pi_div_two] using (mul_pos ha hk).ne'
  · intro p hx hyp
    apply hpm p hx
    intro x
    have h := period_of_bounded_primitive (fun x => (hdiff x).1) hmax hyp x
    have hc := hmono.injOn (hz (θ (x+p))) (hz (θ x)) h
    exact mul_left_cancel₀ ha.ne' hc
end BGKEnergyOrbit
