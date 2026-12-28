import OseenActualPeriodicAveraging
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def flatProfile (a d b ξ : ℝ) : ℝ :=
  (2*Real.cos (a*Real.cos ξ)+d*Real.cos ξ*Real.sin (a*Real.cos ξ)+2*b*Real.cos (2*ξ))^2 +
    8*(Real.sin (a*Real.cos ξ)-d*Real.cos ξ*Real.cos (a*Real.cos ξ)-a*b*Real.sin ξ*Real.sin (2*ξ))^2-4

def flatMean (a d b : ℝ) : ℝ :=
  (∫ ξ in 0..2*Real.pi, flatProfile a d b ξ)/(2*Real.pi)

theorem flatProfile_actual (a d b ξ : ℝ) :
    flatExcess ⟨1,0,a,d,b,0,ξ,0⟩ = flatProfile a d b ξ := by
  unfold flatExcess leadingS G α αt D flatProfile
  simp
  ring

theorem flatProfile_continuous (a d b : ℝ) : Continuous (flatProfile a d b) := by
  unfold flatProfile; fun_prop

theorem flatProfile_periodic (a d b : ℝ) : Function.Periodic (flatProfile a d b) (2*Real.pi) := by
  intro ξ
  have hc : Real.cos (ξ+2*Real.pi)=Real.cos ξ := by
    simpa using Real.cos_add_int_mul_two_pi ξ 1
  have hs : Real.sin (ξ+2*Real.pi)=Real.sin ξ := by
    simpa using Real.sin_add_int_mul_two_pi ξ 1
  have hc2 : Real.cos (2*(ξ+2*Real.pi))=Real.cos (2*ξ) := by
    convert Real.cos_add_int_mul_two_pi (2*ξ) 2 using 2
    norm_num; ring
  have hs2 : Real.sin (2*(ξ+2*Real.pi))=Real.sin (2*ξ) := by
    convert Real.sin_add_int_mul_two_pi (2*ξ) 2 using 2
    norm_num; ring
  simp [flatProfile,hc,hs,hc2,hs2]

theorem flatMean_centered (a d b : ℝ) :
    ∫ ξ in 0..2*Real.pi, (flatProfile a d b ξ-flatMean a d b) = 0 := by
  rw [integral_sub ((flatProfile_continuous a d b).intervalIntegrable (μ:=volume) 0 _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  unfold flatMean
  simp only [sub_zero,smul_eq_mul]
  have hp : 2*Real.pi ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem flatMean_bound (a d b M : ℝ) (hM : 0 ≤ M) (h : ∀ ξ, |flatProfile a d b ξ|≤M) :
    |flatMean a d b| ≤ M := by
  have hp : 0 < 2*Real.pi := by positivity
  have hI := norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi) (f:=flatProfile a d b)
    (C:=M) (fun x _ => by simpa only [Real.norm_eq_abs] using h x)
  simp only [Real.norm_eq_abs,sub_zero,abs_of_pos hp] at hI
  unfold flatMean
  rw [abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).2 hI

theorem angularWeightedActual (a d b M N l r θ0 : ℝ) (hM : 0≤M) (hN : 0<N)
    (hm : ∀ ξ, |flatProfile a d b ξ|≤M) :
    |(∫ θ in l..r,Real.sin θ*flatProfile a d b (N*(θ-θ0))) -
      flatMean a d b*(∫ θ in l..r,Real.sin θ)| ≤
      (2*M*(2*Real.pi)/N)*(2+|r-l|) := by
  let g := fun ξ => flatProfile a d b ξ-flatMean a d b
  have hg : Continuous g := (flatProfile_continuous a d b).sub continuous_const
  have hperiod : Function.Periodic g (2*Real.pi) := by
    intro x; dsimp [g]; rw [flatProfile_periodic a d b x]
  have hm0 (x : ℝ) : |g x|≤2*M := by
    dsimp [g]
    calc
      _ ≤ |flatProfile a d b x|+|flatMean a d b| := abs_sub _ _
      _ ≤ M+M := add_le_add (hm x) (flatMean_bound a d b M hM hm)
      _ = _ := by ring
  have hh := weightedPeriodicCentered g (2*Real.pi) (2*M) N l r θ0 (by positivity) (by positivity)
    hN hg hperiod (flatMean_centered a d b) hm0
  have hf : Continuous (fun θ => Real.sin θ*flatProfile a d b (N*(θ-θ0))) :=
    Real.continuous_sin.mul ((flatProfile_continuous a d b).comp (by fun_prop))
  have hc : Continuous (fun θ => Real.sin θ*flatMean a d b) := Real.continuous_sin.mul continuous_const
  have he : (∫ θ in l..r,Real.sin θ*g (N*(θ-θ0))) =
      (∫ θ in l..r,Real.sin θ*flatProfile a d b (N*(θ-θ0))) - flatMean a d b*(∫ θ in l..r,Real.sin θ) := by
    calc
      _ = ∫ θ in l..r, Real.sin θ*flatProfile a d b (N*(θ-θ0)) - Real.sin θ*flatMean a d b := by
        apply integral_congr
        intro θ _
        dsimp [g]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hf.intervalIntegrable (μ:=volume) l r)
          (hc.intervalIntegrable (μ:=volume) l r), intervalIntegral.integral_mul_const]
        ring
  rw [he] at hh
  exact hh

#print axioms flatProfile_actual
#print axioms angularWeightedActual
end OseenRecovery
