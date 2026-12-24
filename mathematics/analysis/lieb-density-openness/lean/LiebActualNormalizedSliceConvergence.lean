import LiebActualDiagonalTubeEnergy

/-! The core continuity of actual differentiated-factor terms in
Lemma 4. Normalize each L² slice by its density root; a uniformly
bounded slice multiplier times a strongly converging weighted
derivative converges strongly on the direct integral, using locality
when the limiting derivative vanishes. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def normalizedDensitySlice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : ℝ) (v : G) : G := if 0<r then r⁻¹ • v else 0

theorem actual_normalized_slice_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r N : ℝ) (v : G) (hr : 0≤r) (hN : 0<N)
    (hNorm : r^2=N*‖v‖^2) :
    ‖normalizedDensitySlice r v‖≤(Real.sqrt N)⁻¹ := by
  by_cases hpos : 0<r
  · rw [normalizedDensitySlice,if_pos hpos,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr)]
    have hS : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
    have he : r=Real.sqrt N*‖v‖ := by
      apply (sq_eq_sq₀ hr (mul_nonneg hS.le (norm_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt hN.le,hNorm]
    have h : (Real.sqrt N)*‖v‖=r := he.symm
    rw [←one_div,←one_div,div_mul_eq_mul_div,one_mul]
    exact (div_le_div_iff₀ hpos hS).mpr (by simpa only [one_mul,mul_one,mul_comm] using h.le)
  · simp [normalizedDensitySlice,hpos,inv_nonneg.mpr (Real.sqrt_nonneg _)]

theorem actual_normalized_slice_positive_limit
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : ℕ→ℝ) (v : ℕ→G) (r0 : ℝ) (v0 : G) (hr0 : 0<r0)
    (hr : Tendsto r atTop (𝓝 r0)) (hv : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n=>normalizedDensitySlice (r n) (v n)) atTop (𝓝 (normalizedDensitySlice r0 v0)) := by
  rw [normalizedDensitySlice,if_pos hr0]
  have hh := (hr.inv₀ hr0.ne').smul hv
  apply hh.congr'
  filter_upwards [hr.eventually (lt_mem_nhds hr0)] with n hn
  simp [normalizedDensitySlice,hn]

theorem actual_weighted_slice_strong_multiplication
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (D : X→ℝ) (Dn : ℕ→X→ℝ)
    (V : X→G) (Vn : ℕ→X→G) (C : ℝ) (hC : 0≤C)
    (hV : ∀ x,‖V x‖≤C) (hVn : ∀ n x,‖Vn n x‖≤C)
    (hDM : AEStronglyMeasurable D μ) (hDnM : ∀ n,AEStronglyMeasurable (Dn n) μ)
    (hVM : AEStronglyMeasurable V μ) (hVnM : ∀ n,AEStronglyMeasurable (Vn n) μ)
    (hDI : Integrable (fun x=>(D x)^2) μ)
    (hDnI : ∀ n,Integrable (fun x=>(Dn n x)^2) μ)
    (hDiffI : ∀ n,Integrable (fun x=>(Dn n x-D x)^2) μ)
    (hDStrong : Tendsto (fun n=>∫ x,(Dn n x-D x)^2 ∂μ) atTop (𝓝 0))
    (hSlice : ∀ᵐ x ∂μ,D x=0 ∨ Tendsto (fun n=>Vn n x) atTop (𝓝 (V x))) :
    Tendsto (fun n=>∫ x,‖Dn n x • Vn n x-D x • V x‖^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := (|D x| * ‖Vn n x-V x‖)^2
  let B (n : ℕ) (x : X) := ‖Dn n x • Vn n x-D x • V x‖^2
  let H (x : X) := (2*C)^2*(D x)^2
  have hH : Integrable H μ := hDI.const_mul _
  have hVMbound (n x) : ‖Vn n x-V x‖≤2*C := by
    have hh := norm_sub_le (Vn n x) (V x)
    linarith only [hh,hVn n x,hV x]
  have hFM (n) : AEStronglyMeasurable (F n) μ := by
    simpa only [F,Real.norm_eq_abs,Pi.mul_apply,Pi.pow_apply] using
      (hDM.norm.mul ((hVnM n).sub hVM).norm).pow 2
  have hFBound (n) : ∀ᵐ x ∂μ,‖F n x‖≤H x := by
    filter_upwards [] with x
    dsimp [F,H]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (mul_nonneg (abs_nonneg (D x)) (norm_nonneg (Vn n x-V x)))
      (mul_nonneg (abs_nonneg (D x)) (by positivity : 0≤2*C))).mpr
      (mul_le_mul_of_nonneg_left (hVMbound n x) (abs_nonneg (D x)))
    rw [mul_pow,mul_pow,sq_abs] at hh
    rw [mul_pow,sq_abs]
    nlinarith only [hh]
  have hFI (n) : Integrable (F n) μ := hH.mono' (hFM n) (hFBound n)
  have hFL : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 0) := by
    filter_upwards [hSlice] with x hx
    rcases hx with hx|hx
    · simpa [F,hx] using (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ=>0) atTop (𝓝 0))
    · have hSub := hx.sub (tendsto_const_nhds (x:=V x))
      have hN := (continuous_norm.tendsto (V x-V x)).comp hSub
      rw [sub_self,norm_zero] at hN
      simpa only [F,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0)] using
        ((tendsto_const_nhds (x:=|D x|)).mul hN).pow 2
  have hFine : Tendsto (fun n=>∫ x,F n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence H hFM hH hFBound hFL
  have hBE (n x) : B n x≤2*C^2*(Dn n x-D x)^2+2*F n x := by
    have he : Dn n x • Vn n x-D x • V x=(Dn n x-D x) • Vn n x+D x • (Vn n x-V x) := by
      rw [sub_smul,smul_sub]
      abel
    have hn := norm_add_le ((Dn n x-D x) • Vn n x) (D x • (Vn n x-V x))
    rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hn
    have h := mul_le_mul_of_nonneg_left (hVn n x) (abs_nonneg (Dn n x-D x))
    have hb : ‖Dn n x • Vn n x-D x • V x‖≤|Dn n x-D x| * C+|D x| * ‖Vn n x-V x‖ :=
      hn.trans (add_le_add_right h _)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤|Dn n x-D x| * C+|D x| * ‖Vn n x-V x‖)).mpr hb
    have hsq := sq_nonneg (|Dn n x-D x| * C - |D x| * ‖Vn n x-V x‖)
    have h1 : (|Dn n x-D x| * C)^2=(Dn n x-D x)^2*C^2 := by rw [mul_pow,sq_abs]
    dsimp [B,F]
    nlinarith only [hs,hsq,h1]
  have hUpperI (n) : Integrable (fun x=>2*C^2*(Dn n x-D x)^2+2*F n x) μ :=
    ((hDiffI n).const_mul _).add ((hFI n).const_mul _)
  have hBI (n) : Integrable (B n) μ := by
    apply (hUpperI n).mono'
    · simpa only [B,Pi.smul_apply,Pi.sub_apply,Pi.pow_apply] using
        (((hDnM n).smul (hVnM n)).sub (hDM.smul hVM)).norm.pow 2
    · filter_upwards [] with x
      dsimp [B]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hBE n x
  have hUpper (n) : (∫ x,B n x ∂μ)≤2*C^2*(∫ x,(Dn n x-D x)^2 ∂μ)+2*(∫ x,F n x ∂μ) := by
    have h := integral_mono (hBI n) (hUpperI n) (hBE n)
    rw [integral_add ((hDiffI n).const_mul (2*C^2)) ((hFI n).const_mul 2),integral_const_mul,integral_const_mul] at h
    exact h
  have hTop : Tendsto (fun n=>2*C^2*(∫ x,(Dn n x-D x)^2 ∂μ)+2*(∫ x,F n x ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=2*C^2)).mul hDStrong).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hFine)
  exact squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hUpper hTop

#print axioms actual_normalized_slice_bound
#print axioms actual_normalized_slice_positive_limit
#print axioms actual_weighted_slice_strong_multiplication
end
end LiebFiniteSpinSewing
