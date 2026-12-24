import LiebActualTubeCutoff

/-! Integrate the actual cutoff mass and weak derivative bounds through
the true diagonal tube. The cutoff derivative and the Poincaré/Hardy
estimate are separate physical inputs, not the final continuity. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_integrated_tube_cutoff_costs
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (R θ dθ : X→ℝ) (ell K : ℝ) (hℓ : 0<ell) (hK : 0≤K)
    (A dA : X→G)
    (hAngle : ∀ᵐ x ∂μ,0≤θ x ∧ θ x≤Real.pi/2 ∧ |dθ x|≤K/ell)
    (hOutside : ∀ᵐ x ∂μ,2*ell<R x→θ x=Real.pi/2 ∧ dθ x=0)
    (hM : Integrable (fun x=>(tubeWeight R ell x*‖A x‖)^2) μ)
    (hE : Integrable (fun x=>(tubeWeight R ell x*‖dA x‖)^2) μ)
    (hB : Integrable (fun x=>‖tubeRemoved (θ x) (A x)‖^2) μ)
    (hC : Integrable (fun x=>‖tubeDeficit (θ x) (A x)‖^2) μ)
    (hDB : Integrable (fun x=>‖Real.cos (θ x) • dA x-(Real.sin (θ x)*dθ x) • A x‖^2) μ)
    (hDC : Integrable (fun x=>‖(1-Real.sin (θ x)) • dA x-(Real.cos (θ x)*dθ x) • A x‖^2) μ) :
    let M := ∫ x,(tubeWeight R ell x*‖A x‖)^2 ∂μ
    let E := ∫ x,(tubeWeight R ell x*‖dA x‖)^2 ∂μ
    (∫ x,‖tubeRemoved (θ x) (A x)‖^2 ∂μ)≤M ∧
    (∫ x,‖tubeDeficit (θ x) (A x)‖^2 ∂μ)≤M ∧
    (∫ x,‖Real.cos (θ x) • dA x-(Real.sin (θ x)*dθ x) • A x‖^2 ∂μ)≤
      2*E+2*K^2*(M/ell^2) ∧
    (∫ x,‖(1-Real.sin (θ x)) • dA x-(Real.cos (θ x)*dθ x) • A x‖^2 ∂μ)≤
      2*E+2*K^2*(M/ell^2) := by
  let W := tubeWeight R ell
  let M := ∫ x,(W x*‖A x‖)^2 ∂μ
  let E := ∫ x,(W x*‖dA x‖)^2 ∂μ
  have hMass : ∀ᵐ x ∂μ,
      ‖tubeRemoved (θ x) (A x)‖^2≤(W x*‖A x‖)^2 ∧
      ‖tubeDeficit (θ x) (A x)‖^2≤(W x*‖A x‖)^2 := by
    filter_upwards [hAngle,hOutside] with x hx hOut
    by_cases hr : R x≤2*ell
    · have hh := actual_tube_cutoff_pointwise (θ x) hx.1 hx.2.1 (A x)
      simp only [W,tubeWeight,if_pos hr,one_mul]
      exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hh.2,
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hh.1.trans hh.2)⟩
    · have ho := hOut (lt_of_not_ge hr)
      simp [W,tubeWeight,hr,tubeRemoved,tubeDeficit,ho.1,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have hDBound : ∀ᵐ x ∂μ,
      ‖Real.cos (θ x) • dA x-(Real.sin (θ x)*dθ x) • A x‖^2≤
        2*(W x*‖dA x‖)^2+2*(K/ell)^2*(W x*‖A x‖)^2 ∧
      ‖(1-Real.sin (θ x)) • dA x-(Real.cos (θ x)*dθ x) • A x‖^2≤
        2*(W x*‖dA x‖)^2+2*(K/ell)^2*(W x*‖A x‖)^2 := by
    filter_upwards [hAngle,hOutside] with x hx hOut
    by_cases hr : R x≤2*ell
    · have h := actual_tube_directional_energy (θ x) (dθ x) (K/ell)
        hx.1 hx.2.1 (div_nonneg hK hℓ.le) hx.2.2 (A x) (dA x)
      simpa only [W,tubeWeight,if_pos hr,one_mul] using h
    · have ho := hOut (lt_of_not_ge hr)
      simp [W,tubeWeight,hr,ho.1,ho.2,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have hU : Integrable (fun x=>2*(W x*‖dA x‖)^2+2*(K/ell)^2*(W x*‖A x‖)^2) μ :=
    (hE.const_mul _).add (hM.const_mul _)
  have hBI := integral_mono_ae hB hM (hMass.mono fun x h=>h.1)
  have hCI := integral_mono_ae hC hM (hMass.mono fun x h=>h.2)
  have hdBI := integral_mono_ae hDB hU (hDBound.mono fun x h=>h.1)
  have hdCI := integral_mono_ae hDC hU (hDBound.mono fun x h=>h.2)
  have hUeq : (∫ x,2*(W x*‖dA x‖)^2+2*(K/ell)^2*(W x*‖A x‖)^2 ∂μ)=
      2*E+2*K^2*(M/ell^2) := by
    rw [integral_add (hE.const_mul 2) (hM.const_mul (2*(K/ell)^2)),integral_const_mul,integral_const_mul]
    unfold M E
    rw [div_pow]
    ring
  rw [hUeq] at hdBI hdCI
  exact ⟨hBI,hCI,hdBI,hdCI⟩

#print axioms actual_integrated_tube_cutoff_costs
end
end LiebFiniteSpinSewing
