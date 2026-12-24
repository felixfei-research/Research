import SKPankovActualBridgeStieltjesWeight

/-! The exact density-ratio lemma from the original tilted Brownian
bridge formula and cited even log-concavity of its Q density.
The density ratio is a conclusion, not a supplied inequality. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_even_log_concave_peak (Q : ℝ → ℝ)
    (hPos : ∀ x,0<Q x) (hEven : ∀ x,Q (-x)=Q x)
    (hLogConcave : ConcaveOn ℝ univ (fun x=>Real.log (Q x))) :
    ∀ x,Q x≤Q 0 := by
  intro x
  have h : (1/2:ℝ) • Real.log (Q x)+(1/2:ℝ) • Real.log (Q (-x)) ≤ Real.log (Q ((1/2:ℝ) • x+(1/2:ℝ) • (-x))) :=
    hLogConcave.2 (mem_univ x) (mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul,hEven x] at h
  have he : (1/2:ℝ)*x+(1/2)*(-x)=0 := by ring
  rw [he] at h
  have hl : Real.log (Q x)≤Real.log (Q 0) := by linarith only [h]
  have hE := Real.exp_le_exp.mpr hl
  simpa only [Real.exp_log (hPos x),Real.exp_log (hPos 0)] using hE

theorem actual_even_convex_minimum (u : ℝ → ℝ) (hEven : ∀ x,u (-x)=u x)
    (hConvex : ConvexOn ℝ univ u) : ∀ x,u 0≤u x := by
  intro x
  have h : u ((1/2:ℝ) • x+(1/2:ℝ) • (-x)) ≤ (1/2:ℝ) • u x+(1/2:ℝ) • u (-x) :=
    hConvex.2 (mem_univ x) (mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul,hEven x] at h
  have he : (1/2:ℝ)*x+(1/2)*(-x)=0 := by ring
  rw [he] at h
  linarith only [h]

theorem actual_density_ratio_from_tilted_bridge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t G c₀ : ℝ) (ht : 0<t) (hG : 0≤G) (hc₀ : 0<c₀)
    (hMass : ν.real univ≤G) (hSupport : ∀ᵐ r ∂ν,r∈Ioc 0 t)
    (u : ℝ → ℝ → ℝ) (U : Ω → ℝ → ℝ) (p Q : ℝ → ℝ)
    (hLip : ∀ r y z,|u r y-u r z|≤|y-z|)
    (huEven : ∀ x,u t (-x)=u t x) (huConvex : ConvexOn ℝ univ (u t))
    (hQPos : ∀ x,0<Q x) (hQEven : ∀ x,Q (-x)=Q x)
    (hQLogConcave : ConcaveOn ℝ univ (fun x=>Real.log (Q x)))
    (hPaths : ∀ x,∀ᵐ ω ∂P,Integrable (fun r=>u r (U ω r+(r/t)*x)) ν)
    (hI : ∀ x,Integrable (fun ω=>Real.exp (-(∫ r,u r (U ω r+(r/t)*x) ∂ν))) P)
    (hQDef : ∀ x,Q x=p x*Real.exp (-(G*u t x)))
    (hQBridge : ∀ x,Q x=(c₀/Real.sqrt (2*Real.pi*t))*Real.exp (-x^2/(2*t))*
      (∫ ω,Real.exp (-(∫ r,u r (U ω r+(r/t)*x) ∂ν)) ∂P)) :
    ∀ x,Real.exp (-x^2/(2*t)-G*|x|)*p 0≤p x ∧ p x≤p 0*Real.exp (G*|x|) := by
  intro x
  let K := c₀/Real.sqrt (2*Real.pi*t)
  let I (x : ℝ) := ∫ ω,Real.exp (-(∫ r,u r (U ω r+(r/t)*x) ∂ν)) ∂P
  have hK : 0<K := by dsimp [K]; positivity
  have hPath₀ : ∀ᵐ ω ∂P,Integrable (fun r=>u r (U ω r)) ν := by
    filter_upwards [hPaths 0] with ω h
    simpa only [mul_zero,add_zero] using h
  have hI₀ : Integrable (fun ω=>Real.exp (-(∫ r,u r (U ω r) ∂ν))) P := by
    simpa only [mul_zero,add_zero] using hI 0
  have hLoW := actual_expect_bridge_stieltjes_weight_lower P ν t G x ht hG hMass hSupport u U hLip
    (by filter_upwards [hPath₀,hPaths x] with ω h₀ hx; exact ⟨h₀,hx⟩) hI₀ (hI x)
  have hLoI : Real.exp (-(G*|x|))*I 0≤I x := by
    simpa only [I,mul_zero,add_zero] using hLoW
  have hQ₀ : Q 0=K*I 0 := by
    rw [hQBridge 0]; simp [K,I]
  have hQx : Q x=K*Real.exp (-x^2/(2*t))*I x := hQBridge x
  have hQlo : Real.exp (-x^2/(2*t)-G*|x|)*Q 0≤Q x := by
    rw [hQ₀,hQx]
    calc
      _ = (K*Real.exp (-x^2/(2*t)))*(Real.exp (-(G*|x|))*I 0) := by
        rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLoI (mul_pos hK (Real.exp_pos _)).le
  have hQhi : Q x≤Q 0 := actual_even_log_concave_peak Q hQPos hQEven hQLogConcave x
  have huLo : u t 0≤u t x := actual_even_convex_minimum (u t) huEven huConvex x
  have huHi : u t x≤u t 0+|x| := by
    have h := hLip t x 0
    rw [sub_zero] at h
    linarith only [h,le_abs_self (u t x-u t 0)]
  have hRecover (z : ℝ) : p z=Q z*Real.exp (G*u t z) := by
    rw [hQDef,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hElo : Real.exp (G*u t 0)≤Real.exp (G*u t x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huLo hG)
  have hEhi : Real.exp (G*u t x)≤Real.exp (G*(u t 0+|x|)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huHi hG)
  constructor
  · rw [hRecover 0,hRecover x]
    calc
      _ = (Real.exp (-x^2/(2*t)-G*|x|)*Q 0)*Real.exp (G*u t 0) := by ring
      _ ≤ _ := mul_le_mul hQlo hElo (Real.exp_pos _).le (hQPos _).le
  · rw [hRecover 0,hRecover x]
    calc
      _ ≤ Q 0*Real.exp (G*(u t 0+|x|)) := mul_le_mul hQhi hEhi (Real.exp_pos _).le (hQPos _).le
      _ = _ := by rw [mul_add,Real.exp_add,mul_assoc]

#print axioms actual_even_log_concave_peak
#print axioms actual_even_convex_minimum
#print axioms actual_density_ratio_from_tilted_bridge

end
end SKPankov
