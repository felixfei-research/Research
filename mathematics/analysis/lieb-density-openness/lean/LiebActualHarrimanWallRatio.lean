import LiebActualHarrimanWallDetBound

/-! Actual quotient by any chamber-wall coordinate is in L² for the
normalized Harriman determinant. Its bound comes from the phase-column
difference and the exact product marginal mass, so it is available
without assuming a separate trace Hardy inequality. -/
open Set Filter MeasureTheory Complex Matrix
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1200000

def harrimanPhaseMatrix {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ)
    (X : Fin (n+1)→ℝ×Y) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (fun k j=>harrimanPhase a m ((k:ℕ)-(n:ℝ)/2) (X j).1)

theorem actual_harriman_slater_squared_phase_factor
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (n : ℕ)
    (f : ℝ×Y→ℝ) (X : Fin (n+1)→ℝ×Y) :
    ‖normalizedHarrimanSlater a m n f X‖^2 =
      (m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))*
      (‖(harrimanPhaseMatrix a m n X).det‖^2)*
      ∏ j,(f (X j))^2/m := by
  let A := harrimanPhaseMatrix a m n X
  let c := m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ))
  let v (j : Fin (n+1)) : ℂ := ((f (X j)/Real.sqrt m:ℝ):ℂ)
  have hEq : (Matrix.of (fun k j=>harrimanOrbital a m (n+1) f k (X j)) :
      Matrix (Fin (n+1)) (Fin (n+1)) ℂ) = A*Matrix.diagonal v := by
    ext k j
    rw [Matrix.mul_diagonal]
    dsimp [A,v,harrimanOrbital,harrimanPhaseMatrix,Matrix.of_apply]
    rw [show ((n+1:ℕ):ℝ)-1=(n:ℝ) by push_cast; ring]
    ring
  have hRaw : rawSlater (harrimanOrbital a m (n+1) f) X = A.det*∏ j,v j := by
    unfold rawSlater
    rw [hEq,Matrix.det_mul,Matrix.det_diagonal]
  have hc : 0≤c := by unfold c; positivity
  unfold normalizedHarrimanSlater
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    norm_zpow,Complex.norm_I,one_zpow,mul_one,mul_pow]
  change (Real.sqrt c)^2*‖rawSlater (harrimanOrbital a m (n+1) f) X‖^2=_
  rw [Real.sq_sqrt hc,hRaw,norm_mul,mul_pow,norm_prod,←Finset.prod_pow]
  have hv (j : Fin (n+1)) : ‖v j‖^2=(f (X j))^2/m := by
    unfold v
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hm.le]
  simp_rw [hv]
  unfold A c
  ring

theorem actual_harriman_wall_ratio_pointwise
    {Y : Type*} (a : ℝ→ℝ) (m K : ℝ) (hm : 0<m) (hK : 0≤K)
    (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (hRate : ∀ t,|(a t)^2/m|≤K)
    (n : ℕ) (f : ℝ×Y→ℝ) (X : Fin (n+1)→ℝ×Y) (i j : Fin (n+1)) (hij:i≠j) :
    (‖normalizedHarrimanSlater a m n f X‖/((X j).1-(X i).1))^2≤
      (m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))*
      (((n+1).factorial:ℝ)*(2*Real.pi*(n+1)*K))^2*
      ∏ l,(f (X l))^2/m := by
  let c := m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ))
  let L := ((n+1).factorial:ℝ)*(2*Real.pi*(n+1)*K)
  let u := (X j).1-(X i).1
  have hC : 0≤c := by unfold c; positivity
  have hL : 0≤L := by unfold L; positivity
  have hProd : 0≤∏ l,(f (X l))^2/m := Finset.prod_nonneg (fun l _=>by positivity)
  have hDet : ‖(harrimanPhaseMatrix a m n X).det‖≤L*|u| := by
    exact actual_harriman_phase_wall_det_bound a m K hK ha hI hRate n (fun l=>(X l).1) i j hij
  change (‖normalizedHarrimanSlater a m n f X‖/u)^2≤c*L^2*(∏ l,(f (X l))^2/m)
  by_cases hu:u=0
  · rw [hu,div_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
    positivity
  · rw [div_pow,actual_harriman_slater_squared_phase_factor a m hm n f X]
    apply (div_le_iff₀ (sq_pos_of_ne_zero hu)).mpr
    have hDet2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))).mpr hDet
    rw [mul_pow,sq_abs] at hDet2
    have hh := mul_le_mul_of_nonneg_left hDet2 (mul_nonneg hC hProd)
    change c*‖(harrimanPhaseMatrix a m n X).det‖^2*(∏ l,(f (X l))^2/m)≤ _
    nlinarith only [hh]

theorem actual_harriman_wall_ratio_L2
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ]
    (a : ℝ→ℝ) (m K : ℝ) (hm : 0<m) (hK : 0≤K)
    (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (hRate : ∀ t,|(a t)^2/m|≤K)
    (n : ℕ) (f : ℝ×Y→ℝ) (hf : Measurable f)
    (hfI : Integrable (fun x=>(f x)^2) μ) (hfM : (∫ x,(f x)^2 ∂μ)=m)
    (i j : Fin (n+1)) (hij:i≠j) :
    let F (X : Fin (n+1)→ℝ×Y) := (‖normalizedHarrimanSlater a m n f X‖/((X j).1-(X i).1))^2
    Integrable F (Measure.pi (fun _=>μ)) ∧
    (∫ X,F X ∂(Measure.pi (fun _=>μ)))≤
      (m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))*
      (((n+1).factorial:ℝ)*(2*Real.pi*(n+1)*K))^2 := by
  dsimp only
  let ν : Measure (Fin (n+1)→ℝ×Y) := Measure.pi (fun _=>μ)
  let c := m/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ))
  let L := ((n+1).factorial:ℝ)*(2*Real.pi*(n+1)*K)
  let P (X : Fin (n+1)→ℝ×Y) := ∏ l,(f (X l))^2/m
  let F (X : Fin (n+1)→ℝ×Y) := (‖normalizedHarrimanSlater a m n f X‖/((X j).1-(X i).1))^2
  have hOrb (k : Fin (n+1)) := actual_harriman_orbital_measurable_integrable μ a m hm ha hI (n+1) f hf hfI k
  have hD : Measurable (normalizedHarrimanSlater a m n f) := by
    change Measurable (fun X=>harrimanSlaterScale m n*rawSlater (harrimanOrbital a m (n+1) f) X)
    apply Measurable.const_mul
    exact actual_column_slater_measurable (fun _ k=>harrimanOrbital a m (n+1) f k) (fun _ k=>(hOrb k).1)
  have hF : Measurable F := (hD.norm.div ((measurable_fst.comp (measurable_pi_apply j)).sub
    (measurable_fst.comp (measurable_pi_apply i)))).pow_const 2
  have hP : Integrable P ν := Integrable.fin_nat_prod (fun _ : Fin (n+1)=>hfI.div_const m)
  have hPI : (∫ X,P X ∂ν)=1 := by
    unfold P ν
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin (n+1)) (x : ℝ×Y)=>(f x)^2/m)]
    simp_rw [integral_div,hfM,div_self hm.ne',Finset.prod_const_one]
  have hDom := hP.const_mul (c*L^2)
  have hBound (X) : F X≤(c*L^2)*P X := actual_harriman_wall_ratio_pointwise a m K hm hK ha hI hRate n f X i j hij
  have hFI : Integrable F ν := by
    apply hDom.mono' hF.aestronglyMeasurable
    filter_upwards [] with X
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hBound X
  refine ⟨hFI,?_⟩
  have h := integral_mono hFI hDom hBound
  change (∫ X,F X ∂ν)≤∫ X,(c*L^2)*P X ∂ν at h
  rwa [integral_const_mul,hPI,mul_one] at h

#print axioms actual_harriman_slater_squared_phase_factor
#print axioms actual_harriman_wall_ratio_pointwise
#print axioms actual_harriman_wall_ratio_L2
end
end LiebFiniteSpinSewing
