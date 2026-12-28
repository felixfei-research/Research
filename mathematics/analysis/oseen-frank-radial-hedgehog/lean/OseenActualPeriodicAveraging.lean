import OseenActualUniformPhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def primitive (g : ℝ → ℝ) (x : ℝ) := ∫ y in 0..x,g y

theorem primitive_periodic (g : ℝ → ℝ) (P : ℝ) (hg : Continuous g)
    (hp : Function.Periodic g P) (hz : ∫ y in 0..P,g y = 0) :
    Function.Periodic (primitive g) P := by
  intro x
  have h := integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ:=volume) 0 P)
    (hg.intervalIntegrable (μ:=volume) P (x+P))
  have hshift : (∫ y in P..x+P,g y) = ∫ y in 0..x,g y := by
    have ht := integral_comp_add_right (a:=0) (b:=x) g P
    simp only [zero_add] at ht
    have he : (∫ y in 0..x,g (y+P)) = ∫ y in 0..x,g y := by
      apply integral_congr
      intro y _
      exact hp y
    rw [he] at ht
    exact ht.symm
  unfold primitive
  rw [hz,hshift,zero_add] at h
  exact h.symm

theorem primitiveBound (g : ℝ → ℝ) (P M : ℝ) (hP : 0 < P) (hM : 0 ≤ M)
    (hg : Continuous g) (hp : Function.Periodic g P)
    (hz : ∫ y in 0..P,g y = 0) (hbound : ∀ x, |g x|≤M) (x : ℝ) :
    |primitive g x| ≤ M*P := by
  let n := ⌊x/P⌋
  let r := x-(n:ℝ)*P
  have hlo : 0 ≤ r := by
    have h := (le_div_iff₀ hP).mp (Int.floor_le (x/P))
    dsimp [r,n]; linarith
  have hhi : r < P := by
    have h := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x/P))
    dsimp [r,n]; nlinarith only [h]
  have hper := (primitive_periodic g P hg hp hz).int_mul n r
  have hx : r+(n:ℝ)*P=x := by dsimp [r]; ring
  rw [hx] at hper
  rw [hper]
  unfold primitive
  have h := norm_integral_le_of_norm_le_const (a:=0) (b:=r) (f:=g) (C:=M)
    (fun y _ => by simpa only [Real.norm_eq_abs] using hbound y)
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hlo] at h
  exact h.trans (mul_le_mul_of_nonneg_left hhi.le hM)

theorem primitiveDerivative (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
    HasDerivAt (primitive g) (g x) x :=
  integral_hasDerivAt_right (hg.intervalIntegrable (μ:=volume) 0 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

-- Integration by parts gives the quantitative finite-frequency estimate
-- for every continuous periodic centered profile with uniform amplitude.
theorem weightedPeriodicCentered (g : ℝ → ℝ) (P M N l r θ0 : ℝ)
    (hP : 0 < P) (hM : 0 ≤ M) (hN : 0 < N)
    (hg : Continuous g) (hp : Function.Periodic g P)
    (hz : ∫ y in 0..P,g y = 0) (hbound : ∀ x, |g x| ≤ M) :
    |∫ θ in l..r, Real.sin θ * g (N*(θ-θ0))| ≤
      (M*P/N)*(2+|r-l|) := by
  let v := fun θ => primitive g (N*(θ-θ0))/N
  have hv (θ : ℝ) : HasDerivAt v (g (N*(θ-θ0))) θ := by
    have hφ : HasDerivAt (fun s : ℝ => N*(s-θ0)) N θ := by
      convert (hasDerivAt_const θ N).mul ((hasDerivAt_id θ).sub_const θ0) using 1
      simp
    have h := ((primitiveDerivative g hg (N*(θ-θ0))).comp θ hφ).div_const N
    convert h using 1
    field_simp [hN.ne']
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hgc : Continuous (fun θ => g (N*(θ-θ0))) := hg.comp (by fun_prop)
  have hparts := integral_mul_deriv_eq_deriv_mul
    (u:=Real.sin) (u':=Real.cos) (v:=v) (v':=fun θ => g (N*(θ-θ0)))
    (a:=l) (b:=r) (fun x _ => Real.hasDerivAt_sin x) (fun x _ => hv x)
    (Real.continuous_cos.intervalIntegrable (μ:=volume) l r)
    (hgc.intervalIntegrable (μ:=volume) l r)
  have hvb (x : ℝ) : |v x| ≤ M*P/N := by
    dsimp [v]
    rw [abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (primitiveBound g P M hP hM hg hp hz hbound _) hN.le
  have hb0 : 0 ≤ M*P/N := by positivity
  have hsin (x : ℝ) : |Real.sin x*v x| ≤ M*P/N := by
    rw [abs_mul]
    calc
      _ ≤ 1*(M*P/N) := mul_le_mul (Real.abs_sin_le_one x) (hvb x) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hcos (x : ℝ) : |Real.cos x*v x| ≤ M*P/N := by
    rw [abs_mul]
    calc
      _ ≤ 1*(M*P/N) := mul_le_mul (Real.abs_cos_le_one x) (hvb x) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hI := norm_integral_le_of_norm_le_const (a:=l) (b:=r) (f:=fun x => Real.cos x*v x)
    (C:=M*P/N) (fun x _ => by simpa only [Real.norm_eq_abs] using hcos x)
  rw [Real.norm_eq_abs] at hI
  rw [hparts]
  calc
    _ ≤ |Real.sin r*v r - Real.sin l*v l| + |∫ x in l..r,Real.cos x*v x| := abs_sub _ _
    _ ≤ (|Real.sin r*v r|+|Real.sin l*v l|) + (M*P/N)*|r-l| :=
      add_le_add (abs_sub _ _) hI
    _ ≤ ((M*P/N)+(M*P/N))+(M*P/N)*|r-l| := add_le_add_right (add_le_add (hsin r) (hsin l)) _
    _ = _ := by ring

#print axioms weightedPeriodicCentered
end OseenRecovery
