import GranularShellLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def core (f ρ₀ ρ₁ : Vel→ℝ) (γ₀ γ₁ : ℝ) :=
  f+γ₀ • ρ₀+γ₁ • ρ₁

noncomputable def trial (f ρ₀ ρ₁ η : Vel→ℝ) (γ₀ γ₁ R M : ℝ) :=
  core f ρ₀ ρ₁ γ₀ γ₁+ (M/R^3) • dilate R η

structure ThirdMomentProfile (f : Vel→ℝ) : Prop where
  meas : Measurable f
  third : thirdMomentIntegrable f

theorem ThirdMomentProfile.smul {f : Vel→ℝ} (hf : ThirdMomentProfile f) (a : ℝ) :
    ThirdMomentProfile (a • f) := by
  refine ⟨?_,thirdMoment_smul hf.third a⟩
  exact hf.meas.const_mul a

theorem ThirdMomentProfile.add {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    ThirdMomentProfile (f+g) := ⟨hf.meas.add hg.meas,thirdMoment_add hf.meas hg.meas hf.third hg.third⟩

theorem ThirdMomentProfile.dilate {η : Vel→ℝ} (hf : ThirdMomentProfile η) (R : ℝ) (hR : 0<R) :
    ThirdMomentProfile (dilate R η) := by
  refine ⟨?_,dilate_weight_integrable R hR η hf.meas hf.third⟩
  unfold GranularLocal.dilate
  have := hf.meas
  fun_prop

theorem add_cubic_left {f g h : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) (hh : ThirdMomentProfile h) :
    cubicPair (f+g) h=cubicPair f h+cubicPair g h :=
  cubicPair_add_left hf.meas hg.meas hh.meas hf.third hg.third hh.third

theorem add_cubic_right {f g h : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) (hh : ThirdMomentProfile h) :
    cubicPair h (f+g)=cubicPair h f+cubicPair h g :=
  cubicPair_add_right hf.meas hg.meas hh.meas hf.third hg.third hh.third

theorem core_third {f ρ₀ ρ₁ : Vel→ℝ} (hf : ThirdMomentProfile f) (h₀ : ThirdMomentProfile ρ₀)
    (h₁ : ThirdMomentProfile ρ₁) (γ₀ γ₁ : ℝ) : ThirdMomentProfile (core f ρ₀ ρ₁ γ₀ γ₁) :=
  (hf.add (h₀.smul γ₀)).add (h₁.smul γ₁)

theorem core_cubic_left {f ρ₀ ρ₁ g : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hg : ThirdMomentProfile g) (γ₀ γ₁ : ℝ) :
    cubicPair (core f ρ₀ ρ₁ γ₀ γ₁) g =
      cubicPair f g + γ₀*cubicPair ρ₀ g + γ₁*cubicPair ρ₁ g := by
  unfold core
  rw [add_cubic_left (hf.add (h₀.smul γ₀)) (h₁.smul γ₁) hg,
    add_cubic_left hf (h₀.smul γ₀) hg, cubicPair_smul_left,cubicPair_smul_left]

theorem core_cubic_right {f ρ₀ ρ₁ g : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hg : ThirdMomentProfile g) (γ₀ γ₁ : ℝ) :
    cubicPair g (core f ρ₀ ρ₁ γ₀ γ₁) =
      cubicPair g f + γ₀*cubicPair g ρ₀ + γ₁*cubicPair g ρ₁ := by
  rw [cubicPair_symm g,core_cubic_left hf h₀ h₁ hg,
    cubicPair_symm f g,cubicPair_symm ρ₀ g,cubicPair_symm ρ₁ g]

noncomputable def thirdMom (η : Vel→ℝ) : ℝ := ∫ v, η v*‖v‖^3

theorem shell_trial_cubic_S6 {f ρ₀ ρ₁ η : Vel→ℝ}
    (hf : ThirdMomentProfile f) (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hMass : (∫ v, f v)=1)
    (γ₀ γ₁ R : ℕ→ℝ) (hγ₀ : Tendsto γ₀ atTop (𝓝 0)) (hγ₁ : Tendsto γ₁ atTop (𝓝 0))
    (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop) (M : ℝ) :
    Tendsto (fun j => cubicPair (trial f ρ₀ ρ₁ η (γ₀ j) (γ₁ j) (R j) M)
      (trial f ρ₀ ρ₁ η (γ₀ j) (γ₁ j) (R j) M))
      atTop (𝓝 (cubicPair f f + 2*M*thirdMom η)) := by
  let K j := core f ρ₀ ρ₁ (γ₀ j) (γ₁ j)
  let S j := dilate (R j) η
  let b j := M/(R j)^3
  have H (j) : 0<R j := zero_lt_one.trans_le (hR j)
  have kP j := core_third hf h₀ h₁ (γ₀ j) (γ₁ j)
  have sP j := hη.dilate (R j) (H j)
  have hk (j) (g) (hg : ThirdMomentProfile g) :
      cubicPair (K j) g = cubicPair f g + γ₀ j*cubicPair ρ₀ g + γ₁ j*cubicPair ρ₁ g :=
    core_cubic_left hf h₀ h₁ hg (γ₀ j) (γ₁ j)
  have hk' (j) (g) (hg : ThirdMomentProfile g) :
      cubicPair g (K j) = cubicPair g f + γ₀ j*cubicPair g ρ₀ + γ₁ j*cubicPair g ρ₁ :=
    core_cubic_right hf h₀ h₁ hg (γ₀ j) (γ₁ j)
  have Hcore (g) (hg : ThirdMomentProfile g) :
      Tendsto (fun j => cubicPair (K j) g) atTop (𝓝 (cubicPair f g)) := by
    simp_rw [hk _ g hg]
    simpa using ((tendsto_const_nhds.add (hγ₀.mul_const (cubicPair ρ₀ g))).add
      (hγ₁.mul_const (cubicPair ρ₁ g)))
  have HKK : Tendsto (fun j => cubicPair (K j) (K j)) atTop (𝓝 (cubicPair f f)) := by
    have hlim := (((Hcore f hf).add (hγ₀.mul (Hcore ρ₀ h₀))).add (hγ₁.mul (Hcore ρ₁ h₁)))
    simp only [zero_mul,add_zero] at hlim
    exact hlim.congr' (Eventually.of_forall (fun j => (hk' j (K j) (kP j)).symm))
  have normCross (g) (hg : ThirdMomentProfile g) :=
    cross_normalized_dominated R hR hRt η g hη.meas hg.meas hη.third hg.third
  have HSK : Tendsto (fun j => cubicPair (S j) (K j)/(R j)^3) atTop (𝓝 (thirdMom η)) := by
    have hh (j) : cubicPair (S j) (K j)/(R j)^3 =
        cubicPair (S j) f/(R j)^3 + γ₀ j*(cubicPair (S j) ρ₀/(R j)^3) +
          γ₁ j*(cubicPair (S j) ρ₁/(R j)^3) := by
      rw [hk' _ _ (sP _)]
      ring
    have hlim := (((normCross f hf).add (hγ₀.mul (normCross ρ₀ h₀))).add
      (hγ₁.mul (normCross ρ₁ h₁)))
    simp only [hMass,mul_one,zero_mul,add_zero] at hlim
    exact hlim.congr' (Eventually.of_forall (fun j => (hh j).symm))
    /- simpa [S,hMass,thirdMom] using (((normCross f hf).add (hγ₀.mul (normCross ρ₀ h₀))).add
      (hγ₁.mul (normCross ρ₁ h₁))) -/
  have HSS : Tendsto (fun j => (b j)^2*cubicPair (S j) (S j)) atTop (𝓝 0) := by
    have heq (j) : (b j)^2*cubicPair (S j) (S j)=
         (M^2*cubicPair η η)*((R j)⁻¹)^3 := by
      rw [show cubicPair (S j) (S j)=(R j)^3*cubicPair η η from shell_shell_scale _ (H j) _ hη.meas hη.third]
      unfold b
      field_simp
    simp_rw [heq]
    simpa [Function.comp_def] using ((tendsto_inv_atTop_zero.comp hRt).pow 3).const_mul (M^2*cubicPair η η)
  have heq (j) :
      cubicPair (trial f ρ₀ ρ₁ η (γ₀ j) (γ₁ j) (R j) M)
        (trial f ρ₀ ρ₁ η (γ₀ j) (γ₁ j) (R j) M) =
      cubicPair (K j) (K j) + (2*M)*(cubicPair (S j) (K j)/(R j)^3) +
        (b j)^2*cubicPair (S j) (S j) := by
    change cubicPair (K j+b j•S j) (K j+b j•S j)=_
    rw [add_cubic_left (kP j) ((sP j).smul _) ((kP j).add ((sP j).smul _)),
      add_cubic_right (kP j) ((sP j).smul _) (kP j), cubicPair_smul_left, cubicPair_smul_right,
      add_cubic_right (kP j) ((sP j).smul _) (sP j),cubicPair_smul_right,
      cubicPair_symm (K j) (S j)]
    dsimp [b]
    ring
  simp_rw [heq]
  simpa using (HKK.add (HSK.const_mul (2*M))).add HSS

noncomputable def collisionConstant (e : ℝ) : ℝ := Real.pi*(1-e^2)/8
noncomputable def cooling (e : ℝ) (f : Vel→ℝ) : ℝ := (collisionConstant e/3)*cubicPair f f

theorem actual_cooling_limit_S6 {f ρ₀ ρ₁ η : Vel→ℝ}
    (hf : ThirdMomentProfile f) (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hMass : (∫ v, f v)=1)
    (γ₀ γ₁ R : ℕ→ℝ) (hγ₀ : Tendsto γ₀ atTop (𝓝 0)) (hγ₁ : Tendsto γ₁ atTop (𝓝 0))
    (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop) (M e : ℝ) :
    Tendsto (fun j => cooling e (trial f ρ₀ ρ₁ η (γ₀ j) (γ₁ j) (R j) M))
      atTop (𝓝 (cooling e f + (collisionConstant e/(3/2))*M*thirdMom η)) := by
  unfold cooling
  convert (shell_trial_cubic_S6 hf h₀ h₁ hη hMass γ₀ γ₁ R hγ₀ hγ₁ hR hRt M).const_mul
    (collisionConstant e/3) using 1
  congr 1
  ring

end GranularLocal
