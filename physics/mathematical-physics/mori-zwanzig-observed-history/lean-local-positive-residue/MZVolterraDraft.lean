import MZStripContourDraft
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Convolution

open Set MeasureTheory Filter
open scoped Topology FourierTransform BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

section Uniqueness
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem laplace_unique_positive_time (f : ℝ → F) (δ : ℝ)
    (hf : IntegrableOn (fun t : ℝ => Complex.exp (-(δ:ℂ)*(t:ℂ)) • f t) (Ioi 0))
    (hfc : ContinuousOn f (Ioi 0))
    (h0 : ∀ y : ℝ, vectorLaplace f ((δ:ℂ)+(y:ℂ)*Complex.I)=0) :
    ∀ t>0, f t=0 := by
  let g := (Ioi (0:ℝ)).indicator (fun t : ℝ => Complex.exp (-(δ:ℂ)*(t:ℂ)) • f t)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hF : 𝓕 g = (0 : ℝ → F) := by
    ext w
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
    have hrew (v : ℝ) :
        Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • g v =
          (Ioi (0:ℝ)).indicator (fun t =>
            Complex.exp (-((δ:ℂ)+((2*Real.pi*w:ℝ):ℂ)*Complex.I)*(t:ℂ)) • f t) v := by
      by_cases hv : v∈Ioi (0:ℝ)
      · rw [show g v = _ from indicator_of_mem hv _,
          indicator_of_mem hv _,smul_smul,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [show g v = _ from indicator_of_notMem hv _,
          indicator_of_notMem hv _,smul_zero]
    simp_rw [hrew]
    rw [integral_indicator measurableSet_Ioi]
    exact h0 (2*Real.pi*w)
  intro t ht
  have htmem : t∈Ioi (0:ℝ) := ht
  have hg' : ContinuousAt g t := by
    have hX : Continuous (fun t : ℝ => Complex.exp (-(δ:ℂ)*(t:ℂ))) := by fun_prop
    have htN : Ioi (0:ℝ)∈𝓝 t := isOpen_Ioi.mem_nhds htmem
    apply (hX.continuousAt.smul (hfc.continuousAt htN)).congr
    change (fun w : ℝ => Complex.exp (-(δ:ℂ)*(w:ℂ)) • f w) =ᶠ[𝓝 t] g
    filter_upwards [htN] with w hw
    change Complex.exp (-(δ:ℂ)*(w:ℂ)) • f w =
      (Ioi (0:ℝ)).indicator (fun v : ℝ => Complex.exp (-(δ:ℂ)*(v:ℂ)) • f v) w
    rw [indicator_of_mem hw]
  have hFI : Integrable (𝓕 g) := by rw [hF]; exact integrable_zero ℝ F volume
  have hInv := hg.fourier_inversion hFI hg'
  rw [hF, Real.fourierIntegralInv_eq] at hInv
  have hEq : (Complex.exp (-(δ:ℂ)*(t:ℂ))) • f t=0 := by
    simpa only [Pi.zero_apply,smul_zero,integral_zero,g,indicator_of_mem htmem] using hInv.symm
  exact (smul_eq_zero.mp hEq).resolve_left (Complex.exp_ne_zero _)

end Uniqueness
section MatrixVolterra
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private noncomputable def matMulL : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mul ℝ Mat).mkContinuous₂ (Fintype.card I:ℝ) (fun A B =>
    (mat_norm_mul_dim A B).trans_eq (by ring))

@[simp] private theorem matMulL_apply (A B : Mat) : matMulL A B=A*B := rfl

noncomputable def forwardMatrix (K C : ℝ → Mat) (t : ℝ) : Mat :=
  ∫ s : ℝ in 0..t,K s*C (t-s)

private noncomputable def matrixWeight (z : ℂ) (f : ℝ → Mat) (t : ℝ) : Mat :=
  Complex.exp (-z*(t:ℂ)) • f t

private theorem continuous_forwardMatrix (K C : ℝ → Mat) (hK : Continuous K)
    (hC : ContinuousOn C (Ici 0)) : ContinuousOn (forwardMatrix K C) (Ici 0) := by
  let Cplus := fun t => C (max 0 t)
  have hcplus : Continuous Cplus :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have ho : Continuous (Function.uncurry (fun t s : ℝ => K s*Cplus (t-s))) := by
    exact (hK.comp continuous_snd).mul (hcplus.comp (continuous_fst.sub continuous_snd))
  have hh : Continuous (forwardMatrix K Cplus) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ho continuous_id
  apply hh.continuousOn.congr
  intro t ht
  have ht0 : 0≤t := ht
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht0] at hs
  have hts := sub_nonneg.mpr hs.2
  simpa [Cplus,max_eq_right hts]

private theorem weight_forward (K C : ℝ → Mat) (z : ℂ) (t : ℝ) :
    matrixWeight z (forwardMatrix K C) t =
      ∫ s : ℝ in 0..t,matMulL (matrixWeight z K s) (matrixWeight z C (t-s)) := by
  unfold matrixWeight forwardMatrix
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [matMulL_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.exp_add,Complex.ofReal_sub]
  congr 2
  ring

private theorem forward_integrable (K C : ℝ → Mat) (z : ℂ)
    (hK : IntegrableOn (matrixWeight z K) (Ioi 0))
    (hC : IntegrableOn (matrixWeight z C) (Ioi 0)) :
    IntegrableOn (matrixWeight z (forwardMatrix K C)) (Ioi 0) := by
  have h := integrable_posConvolution (μ := volume) (ν := volume) hK hC matMulL
  apply h.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  rw [weight_forward,posConvolution,indicator_of_mem ht]

theorem actual_laplace_forward (K C : ℝ → Mat) (z : ℂ)
    (hK : IntegrableOn (matrixWeight z K) (Ioi 0))
    (hC : IntegrableOn (matrixWeight z C) (Ioi 0)) :
    vectorLaplace (forwardMatrix K C) z = vectorLaplace K z * vectorLaplace C z := by
  change (∫ t : ℝ in Ioi 0, matrixWeight z (forwardMatrix K C) t) = _
  simp_rw [weight_forward]
  rw [integral_posConvolution hK hC matMulL,matMulL_apply]
  rfl

private theorem matrix_exponential_integrable {f : ℝ → Mat} {M γ : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) : IntegrableOn (matrixWeight z f) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
      hf).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold matrixWeight
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)

private theorem matrixWeight_mul_left (D : Mat) (f : ℝ → Mat) (z : ℂ) (t : ℝ) :
    matrixWeight z (fun t => D*f t) t=D*matrixWeight z f t := by simp [matrixWeight,Matrix.mul_smul]

private theorem matrixLaplace_mul_left (D : Mat) (f : ℝ → Mat) (z : ℂ)
    (h : IntegrableOn (matrixWeight z f) (Ioi 0)) :
    vectorLaplace (fun t => D*f t) z=D*vectorLaplace f z := by
  change (∫ t : ℝ in Ioi 0,matrixWeight z (fun t => D*f t) t) =
    D*(∫ t : ℝ in Ioi 0,matrixWeight z f t)
  simp_rw [matrixWeight_mul_left]
  simpa only [Function.comp_apply,matMulL_apply] using
    ((matMulL D).integral_comp_comm h : _)

private noncomputable def matEntryCLM (i j : I) : Mat →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)

@[simp] private theorem matEntryCLM_apply (i j : I) (D : Mat) :
    matEntryCLM i j D=D i j := rfl

private theorem matrixLaplace_entry (f : ℝ → Mat) (z : ℂ)
    (h : IntegrableOn (matrixWeight z f) (Ioi 0)) (i j : I) :
    vectorLaplace f z i j = laplace (fun t => f t i j) z := by
  change (∫ t : ℝ in Ioi 0,matrixWeight z f t) i j = _
  have H := (matEntryCLM i j).integral_comp_comm h
  simpa only [Function.comp_apply,matEntryCLM_apply,matrixWeight,Matrix.smul_apply,smul_eq_mul,
    laplace] using H.symm

private theorem valid_matrix_slot (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ : ℝ) (k : ℕ)
    (hM : 0≤M k) (hcont : ∀ i j, ContinuousOn (fun t => C k t i j) (Ici 0))
    (hdec : ∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ContinuousOn (C k) (Ici 0) ∧ ∀ t>0, ‖C k t‖≤M k * Real.exp (-γ*t) := by
  constructor
  · exact continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont i))
  · intro t ht
    exact (Matrix.norm_le_iff (by positivity)).mpr (fun i j => hdec i j t ht)

private theorem exact_matrix_laplace_derivative (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ : ℝ)
    (h0 : C 0 0=1) (hM : ∀ k,0≤M k)
    (hcont : ∀ k≤1,∀ i j, ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ i j t,0<t → HasDerivAt (fun s => C 0 s i j) (C 1 t i j) t)
    (hdec : ∀ k≤1,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) :
    vectorLaplace (C 1) z = z • vectorLaplace (C 0) z - (1:Mat) := by
  obtain ⟨hc₀,hm₀⟩ := valid_matrix_slot C M γ 0 (hM 0) (hcont 0 (by decide)) (hdec 0 (by decide))
  obtain ⟨hc₁,hm₁⟩ := valid_matrix_slot C M γ 1 (hM 1) (hcont 1 (by decide)) (hdec 1 (by decide))
  have i₀ := matrix_exponential_integrable (hc₀.mono Ioi_subset_Ici_self) hm₀ z hz
  have i₁ := matrix_exponential_integrable (hc₁.mono Ioi_subset_Ici_self) hm₁ z hz
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,matrixLaplace_entry _ _ i₀,
    matrixLaplace_entry _ _ i₁,smul_eq_mul]
  have q := laplace_ibp (fun t => C 0 t i j) (fun t => C 1 t i j) (M 0) (M 1) γ
    (hM 0) (hcont 0 (by decide) i j) ((hcont 1 (by decide) i j).mono Ioi_subset_Ici_self)
    (hd i j) (hdec 0 (by decide) i j) (hdec 1 (by decide) i j) z hz
  dsimp only at q
  rw [h0] at q
  rw [q]
  abel

private theorem modes_bounded (P : Finset ℂ) (D : P → Mat) (him : ∀ p : P,p.val.re=0) :
    ∀ t : ℝ, ‖purePoleTerms P D t‖ ≤ ∑ p : P,‖D p‖ := by
  intro t
  simpa [purePoleTerms,norm_smul,Complex.norm_exp,Complex.mul_re,him] using
    (norm_sum_le Finset.univ (fun p : P => Complex.exp (p.val*(t:ℂ)) • D p))

private theorem weight_residual (K C Cp : ℝ → Mat) (D : Mat) (z : ℂ) (t : ℝ) :
    matrixWeight z (fun s => Cp s-D*C s+forwardMatrix K C s) t =
      matrixWeight z Cp t-(matMulL D) (matrixWeight z C t)+
        matrixWeight z (forwardMatrix K C) t := by
  unfold matrixWeight
  simp only [smul_add,smul_sub,matMulL_apply,Matrix.mul_smul]

private theorem matrixForward_residual_integrable (K C Cp : ℝ → Mat) (D : Mat) (z : ℂ)
    (hK : IntegrableOn (matrixWeight z K) (Ioi 0))
    (hC : IntegrableOn (matrixWeight z C) (Ioi 0))
    (hCp : IntegrableOn (matrixWeight z Cp) (Ioi 0)) :
    IntegrableOn (matrixWeight z (fun s => Cp s-D*C s+forwardMatrix K C s)) (Ioi 0) := by
  have h₁ : IntegrableOn (fun t => matrixWeight z Cp t -
      (matMulL D) (matrixWeight z C t) + matrixWeight z (forwardMatrix K C) t) (Ioi 0) :=
    (hCp.sub ((matMulL D).integrable_comp hC)).add (forward_integrable K C z hK hC)
  refine h₁.congr_fun ?_ measurableSet_Ioi
  intro t ht
  exact (weight_residual K C Cp D z t).symm

private theorem matrixForward_residual_transform (K C Cp : ℝ → Mat) (D : Mat) (z : ℂ)
    (hK : IntegrableOn (matrixWeight z K) (Ioi 0))
    (hC : IntegrableOn (matrixWeight z C) (Ioi 0))
    (hCp : IntegrableOn (matrixWeight z Cp) (Ioi 0)) :
    vectorLaplace (fun s => Cp s-D*C s+forwardMatrix K C s) z =
      vectorLaplace Cp z-D*vectorLaplace C z+vectorLaplace K z*vectorLaplace C z := by
  change (∫ t : ℝ in Ioi 0,matrixWeight z (fun s => Cp s-D*C s+forwardMatrix K C s) t) = _
  have hm := (matMulL D).integrable_comp hC
  have q₁ := integral_add (hCp.sub hm) (forward_integrable K C z hK hC)
  have q₂ := integral_sub hCp hm
  simp only [Pi.sub_apply] at q₁
  simp_rw [weight_residual]
  rw [q₁,q₂, (matMulL D).integral_comp_comm hC]
  simp only [matMulL_apply]
  change vectorLaplace Cp z-D*vectorLaplace C z+vectorLaplace (forwardMatrix K C) z = _
  rw [actual_laplace_forward K C z hK hC]

end MatrixVolterra

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

/-- The original (M.7): the reconstructed causal kernel solves the actual
compressed response equation, with no unproved inverse or convolution premise. -/
theorem actual_memory_volterra (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (T : Fin 3 → Mat)
      (V : ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,Kf t = smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      C 0 0=1 ∧ ∀ t≥0, C 1 t=C 1 0*C 0 t-forwardMatrix K (C 0) t := by
  obtain ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKfc,hKc,hKdef,hKfdef,⟨L,hL,hExp⟩,hLapl⟩ :=
    actual_memory_bromwich U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  have hCzero : C 0 0=1 := by
    ext i j
    rw [hC0,compressedEntry,h0,J.inner_map_map,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  have hγ : 0<γ := hγ₀.trans hgap
  obtain ⟨hc₀,hm₀⟩ := valid_matrix_slot C M γ 0 (hM 0) (hcont 0 (by decide)) (hdec 0 (by decide))
  obtain ⟨hc₁,hm₁⟩ := valid_matrix_slot C M γ 1 (hM 1) (hcont 1 (by decide)) (hdec 1 (by decide))
  let D := C 1 0
  let R₀ := fun p : P => R p 0
  let M_K := (∑ p : P,‖R₀ p‖)+L
  have hKil (t : ℝ) (ht : 0<t) : ‖K t‖≤M_K*Real.exp (-(0:ℝ)*t) := by
    rw [hKfdef,neg_zero,zero_mul,Real.exp_zero,mul_one]
    exact (norm_add_le _ _).trans
      (add_le_add (modes_bounded P R₀ (fun p => ((hP p.val).mp p.property).1) t)
        ((hExp t ht).trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith)) hL).trans_eq (mul_one _))))
  have mkInt (z : ℂ) (hz : 0<z.re) :
      IntegrableOn (matrixWeight z K) (Ioi 0) :=
    matrix_exponential_integrable hKc.continuousOn hKil z (by simpa)
  have cInt (z : ℂ) (hz : 0<z.re) : IntegrableOn (matrixWeight z (C 0)) (Ioi 0) :=
    matrix_exponential_integrable (hc₀.mono Ioi_subset_Ici_self) hm₀ z (add_pos hγ hz)
  have cpInt (z : ℂ) (hz : 0<z.re) : IntegrableOn (matrixWeight z (C 1)) (Ioi 0) :=
    matrix_exponential_integrable (hc₁.mono Ioi_subset_Ici_self) hm₁ z (add_pos hγ hz)
  have hG (z : ℂ) (hz : 0<z.re) : vectorLaplace (C 0) z=actualG U J z := by
    ext i j
    rw [matrixLaplace_entry _ _ (cInt z hz)]
    change laplace (fun t => C 0 t i j) z=laplace (compressedEntry U J i j) z
    simp_rw [hC0]
  let res := fun t => C 1 t-D*C 0 t+forwardMatrix K (C 0) t
  have hresCont : ContinuousOn res (Ici 0) :=
    (hc₁.sub (continuousOn_const.mul hc₀)).add (continuous_forwardMatrix K (C 0) hKc hc₀)
  have hresInt (z : ℂ) (hz : 0<z.re) : IntegrableOn (matrixWeight z res) (Ioi 0) :=
    matrixForward_residual_integrable K (C 0) (C 1) D z (mkInt z hz) (cInt z hz) (cpInt z hz)
  have hresZero (z : ℂ) (hz : 0<z.re) : vectorLaplace res z=0 := by
    have he := matrixForward_residual_transform K (C 0) (C 1) D z
      (mkInt z hz) (cInt z hz) (cpInt z hz)
    change vectorLaplace res z=_ at he
    rw [he,exact_matrix_laplace_derivative C M γ hCzero hM
      (fun k hk => hcont k (by omega)) (hd 0 (by decide))
      (fun k hk => hdec k (by omega)) z (add_pos hγ hz),hG z hz,hLapl z hz]
    let G := actualG U J z
    change z • G - 1 - D*G + (G⁻¹-z • (1:Mat)+D)*G=0
    have hdet := actualG_right_invertible U J hcontU hcU hu h0 z hz
    rw [add_mul,sub_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.smul_mul,one_mul]
    abel
  have hen : ∀ t>0,res t=0 := laplace_unique_positive_time res 1
    (hresInt 1 (by simp)) (hresCont.mono Ioi_subset_Ici_self)
    (fun y => hresZero _ (by simp [Complex.add_re]))
  have heq₀ : EqOn res (fun _ => (0:Mat)) (Ioi 0) := fun t ht => hen t ht
  have hE : EqOn res (fun _ => (0:Mat)) (Ici 0) :=
    heq₀.of_subset_closure hresCont continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  refine ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKfc,hKc,hKdef,hKfdef,⟨L,hL,hExp⟩,hLapl,hCzero,?_⟩
  intro t ht
  have h := hE ht
  change C 1 t-D*C 0 t+forwardMatrix K (C 0) t=0 at h
  change C 1 t=D*C 0 t-forwardMatrix K (C 0) t
  apply sub_eq_zero.mp
  convert h using 1 <;> abel

#print axioms actual_memory_volterra
end MZResidue
