import MZBernsteinModelDraft
import MZActualWeightedDraft

open Set MeasureTheory Filter
open scoped Topology FourierTransform BigOperators Matrix.Norms.Elementwise ComplexOrder Interval Matrix
namespace MZResidue.Bernstein
set_option maxHeartbeats 2000000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private noncomputable def matMulL : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mul ℝ Mat).mkContinuous₂ (Fintype.card I:ℝ) (fun A B =>
    (mat_norm_mul_dim A B).trans_eq (by ring))

@[simp] private theorem matMulL_apply (A B : Mat) : matMulL A B=A*B := rfl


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

private theorem forward_cont_positive (A C : ℝ → Mat)
    (hA : Continuous A) (hC : ContinuousOn C (Ici 0)) :
    ContinuousOn (forwardMatrix A C) (Ici 0) := by
  let Ce := fun t => C (max 0 t)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hpar : Continuous (Function.uncurry (fun t s : ℝ => A s*Ce (t-s))) :=
    (hA.comp continuous_snd).mul (hCe.comp (continuous_fst.sub continuous_snd))
  have haux : Continuous (forwardMatrix A Ce) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hpar continuous_id
  apply haux.continuousOn.congr
  intro t ht
  unfold forwardMatrix
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp [Ce,max_eq_right (sub_nonneg.mpr hs.2)]


private theorem vectorLaplace_sub (X Y : ℝ → Mat) (z : ℂ)
    (hX : IntegrableOn (matrixWeight z X) (Ioi 0))
    (hY : IntegrableOn (matrixWeight z Y) (Ioi 0)) :
    vectorLaplace (fun t => X t-Y t) z = vectorLaplace X z-vectorLaplace Y z := by
  change (∫ t in Ioi (0:ℝ), matrixWeight z (fun t => X t-Y t) t) = _
  simp_rw [matrixWeight,smul_sub]
  exact integral_sub hX hY

private theorem vectorLaplace_add (X Y : ℝ → Mat) (z : ℂ)
    (hX : IntegrableOn (matrixWeight z X) (Ioi 0))
    (hY : IntegrableOn (matrixWeight z Y) (Ioi 0)) :
    vectorLaplace (fun t => X t+Y t) z = vectorLaplace X z+vectorLaplace Y z := by
  change (∫ t in Ioi (0:ℝ), matrixWeight z (fun t => X t+Y t) t) = _
  simp_rw [matrixWeight,smul_add]
  exact integral_add hX hY

/-- Recover the ordered perturbation identity from the original memory symbol
and a genuinely differentiable causal feedback trajectory. -/
theorem actual_ordered_variation_from_ode (C X K L : ℝ → Mat) (Z : ℕ → ℝ → Mat)
    (D : Mat) (M : ℕ → ℝ) (γ Q : ℝ) (hγQ : 0≤γ+Q)
    (hZ : Z 0=X) (hX0 : X 0=1) (hM : ∀ k,0≤M k)
    (hCX : ContinuousOn C (Ici 0)) (hK : Continuous K) (hL : Continuous L)
    (hc : ∀ k≤1,∀ i j,ContinuousOn (fun t => Z k t i j) (Ici 0))
    (hd : ∀ i j t,0<t → HasDerivAt (fun s => Z 0 s i j) (Z 1 t i j) t)
    (hb : ∀ k≤1,∀ i j t,0<t → ‖Z k t i j‖≤M k*Real.exp (-γ*t))
    (hODE : ∀ t>0,Z 1 t=D*X t-forwardMatrix L X t)
    (hint : ∀ z : ℂ, Q<z.re → IntegrableOn (matrixWeight z C) (Ioi 0) ∧
      IntegrableOn (matrixWeight z K) (Ioi 0) ∧ IntegrableOn (matrixWeight z L) (Ioi 0))
    (hSym : ∀ z : ℂ,0<z.re →
      vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+D)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0) :
    ∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C (fun s => K s-L s)) X t := by
  let E := fun t => K t-L t
  let A := forwardMatrix C E
  let F := forwardMatrix A X
  let res := fun t => X t-(C t+F t)
  have hE : Continuous E := hK.sub hL
  have hcX : ContinuousOn X (Ici 0) := by
    rw [←hZ]
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hc 0 (by decide) i)
  have hA : ContinuousOn A (Ici 0) := by
    let C₀ := fun t => C (max 0 t)
    have hC₀ : Continuous C₀ :=
      hCX.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
    apply (continuous_forwardMatrix C₀ E hC₀ hE.continuousOn).congr
    intro t ht
    unfold A forwardMatrix
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only [C₀]
    rw [max_eq_right hs.1]
  have hF : ContinuousOn F (Ici 0) := by
    let A₀ := fun t => A (max 0 t)
    have hA₀ : Continuous A₀ :=
      hA.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
    apply (continuous_forwardMatrix A₀ X hA₀ hcX).congr
    intro t ht
    unfold F forwardMatrix
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only [A₀]
    rw [max_eq_right hs.1]
  have hrc : ContinuousOn res (Ici 0) := hcX.sub (hCX.add hF)
  have hInt (z : ℂ) (hz : 0<z.re) (hQ : Q<z.re) :
      IntegrableOn (matrixWeight z res) (Ioi 0) ∧ vectorLaplace res z=0 := by
    obtain ⟨ic,ik,il⟩ := hint z hQ
    have hz' : 0<γ+z.re := by linarith
    obtain ⟨hc₀,hm₀⟩ := valid_matrix_slot Z M γ 0 (hM 0) (hc 0 (by decide)) (hb 0 (by decide))
    obtain ⟨hc₁,hm₁⟩ := valid_matrix_slot Z M γ 1 (hM 1) (hc 1 (by decide)) (hb 1 (by decide))
    have ix : IntegrableOn (matrixWeight z X) (Ioi 0) := by
      rw [←hZ]
      exact matrix_exponential_integrable (hc₀.mono Ioi_subset_Ici_self) hm₀ z hz'
    have ix' := matrix_exponential_integrable (hc₁.mono Ioi_subset_Ici_self) hm₁ z hz'
    have ie : IntegrableOn (matrixWeight z E) (Ioi 0) := by
      refine IntegrableOn.congr_fun (Integrable.sub ik il) ?_ measurableSet_Ioi
      intro t ht
      simp only [Pi.sub_apply,matrixWeight,E,smul_sub]
    have ia := forward_integrable C E z ic ie
    have if' := forward_integrable A X z ia ix
    have idif : IntegrableOn (matrixWeight z res) (Ioi 0) := by
      refine IntegrableOn.congr_fun (Integrable.sub ix (Integrable.add ic if')) ?_ measurableSet_Ioi
      intro t ht
      simp only [Pi.sub_apply,Pi.add_apply,matrixWeight,res,F,smul_sub,smul_add]
    refine ⟨idif,?_⟩
    let G := vectorLaplace C z
    let Y := vectorLaplace X z
    let J := vectorLaplace E z
    let Ls := vectorLaplace L z
    have hDx : vectorLaplace (Z 1) z=z • Y-(1:Mat) := by
      dsimp only [Y]
      rw [←hZ]
      exact exact_matrix_laplace_derivative Z M γ ((congrFun hZ 0).trans hX0) hM hc hd hb z hz'
    have hLz : Ls=G⁻¹-z • (1:Mat)+D-J := by
      have he : J=vectorLaplace K z-Ls := vectorLaplace_sub K L z ik il
      rw [hSym z hz] at he
      change J=G⁻¹-z • (1:Mat)+D-Ls at he
      rw [he]
      abel
    have hEQ := matrixForward_residual_transform L X (Z 1) D z il ix ix'
    have hz₀ : vectorLaplace (fun t => Z 1 t-D*X t+forwardMatrix L X t) z=0 := by
      unfold vectorLaplace
      have hzero : (∫ t : ℝ in Ioi 0, Complex.exp (-z*(t:ℂ)) •
          (Z 1 t-D*X t+forwardMatrix L X t)) = ∫ _ : ℝ in Ioi 0,(0:Mat) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [hODE t ht]
        have h : D*X t-forwardMatrix L X t-D*X t+forwardMatrix L X t=(0:Mat) := by abel
        rw [h,smul_zero]
      simpa using hzero
    rw [hz₀,hDx] at hEQ
    change (0:Mat)=z • Y-1-D*Y+Ls*Y at hEQ
    rw [hLz] at hEQ
    simp only [sub_mul,add_mul,Matrix.smul_mul,one_mul] at hEQ
    have hre : G⁻¹*Y=1+J*Y := by
      rw [show z • Y-1-D*Y+(G⁻¹*Y-z • Y+D*Y-J*Y)=G⁻¹*Y-(1+J*Y) by abel] at hEQ
      exact sub_eq_zero.mp hEQ.symm
    have hG : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hDet z hz))
    have hy := congrArg (fun B : Mat => G*B) hre
    change G*(G⁻¹*Y)=G*(1+J*Y) at hy
    rw [←mul_assoc,hG,one_mul,mul_add,mul_one,←mul_assoc] at hy
    rw [show vectorLaplace res z=Y-vectorLaplace (fun t=>C t+F t) z from
      vectorLaplace_sub X (fun t => C t+F t) z ix (by
        refine IntegrableOn.congr_fun (Integrable.add ic if') ?_ measurableSet_Ioi
        intro t ht
        simp only [Pi.add_apply,matrixWeight,F,smul_add]),
      vectorLaplace_add C F z ic if',actual_laplace_forward A X z ia ix,
      actual_laplace_forward C E z ic ie]
    exact sub_eq_zero.mpr hy
  let δ := max 1 (Q+1)
  have hδ : 0<δ := zero_lt_one.trans_le (le_max_left _ _)
  have hδQ : Q<δ := (show Q<Q+1 by linarith).trans_le (le_max_right _ _)
  have hi := (hInt (δ:ℂ) (by simpa) (by simpa)).1
  have hx : ∀ t>0,res t=0 := laplace_unique_positive_time res δ hi
    (hrc.mono Ioi_subset_Ici_self) (fun y =>
      (hInt _ (by simpa [Complex.add_re] using hδ) (by simpa [Complex.add_re] using hδQ)).2)
  have hz : EqOn res (fun _ => (0:Mat)) (Ici 0) :=
    (show EqOn res (fun _ => (0:Mat)) (Ioi 0) from fun t ht => hx t ht).of_subset_closure
      hrc continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro t ht
  exact sub_eq_zero.mp (hz ht)

#print axioms actual_ordered_variation_from_ode
end MZResidue.Bernstein
