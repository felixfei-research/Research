import MZRealBernsteinEuclideanDraft
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Filter
open scoped Topology FourierTransform BigOperators Interval Matrix Matrix.Norms.Elementwise ComplexConjugate
namespace MZResidue.FiniteAuxiliary.RealData
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000

section Generic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
noncomputable def vectorLaplace (f : ℝ → F) (z : ℂ) : F :=
  ∫ t : ℝ in Ioi 0,Complex.exp (-z*(t:ℂ)) • f t

theorem vectorLaplace_integrable {f : ℝ → F} {M γ : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤M * Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
      hf).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)


noncomputable def purePoleTerms (P : Finset ℂ) (D : P → F) (t : ℝ) : F :=
  ∑ p : P, Complex.exp (p.val*(t:ℂ)) • D p
theorem vectorLaplace_poles (P : Finset ℂ) (D : P → F)
    (him : ∀ p : P,p.val.re=0) (z : ℂ) (hz : 0<z.re) :
    vectorLaplace (purePoleTerms P D) z = ∑ p : P, (z-p.val)⁻¹ • D p := by
  unfold vectorLaplace purePoleTerms
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro p _
    simp_rw [smul_smul,←Complex.exp_add,←add_mul]
    rw [integral_smul_const,integral_exp_mul_complex_Ioi (by simp [him p,hz] :
      (-z+p.val).re<0)]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
    rw [←inv_neg,neg_add,neg_neg,sub_eq_add_neg]
  · intro p _
    apply vectorLaplace_integrable (M := ‖D p‖) (γ := 0) (z := z)
    · exact (show Continuous (fun t : ℝ => Complex.exp (p.val*(t:ℂ)) • D p) by fun_prop).continuousOn
    · intro t ht
      simp [norm_smul,Complex.norm_exp,Complex.mul_re,him p]
    · simpa

end Generic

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


variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def conjMatrix : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.pi fun i : I => ContinuousLinearMap.pi fun j : I =>
    Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => I→ℂ) i))

theorem conj_matrix_entry (A : Mat) (i j : I) : conjMatrix A i j=star (A i j) := rfl

theorem conj_matrix_involutive : Function.Involutive (conjMatrix (I := I)) := by
  intro A
  ext i j
  simp [conj_matrix_entry]

theorem conj_matrix_smul (a : ℂ) (A : Mat) : conjMatrix (a • A)=star a • conjMatrix A := by
  ext i j
  simp [conj_matrix_entry,smul_eq_mul,star_mul,mul_comm]

theorem conj_matrix_det (A : Mat) : (conjMatrix A).det=star A.det := by
  exact (((starRingEnd ℂ).map_det A)).symm

theorem conj_matrix_inv (A : Mat) (ha : A.det≠0) : conjMatrix A⁻¹=(conjMatrix A)⁻¹ := by
  let ϕ := Complex.conjAe.toRingEquiv.mapMatrix (m := I)
  change ϕ A⁻¹=(ϕ A)⁻¹
  symm
  apply Matrix.inv_eq_left_inv
  rw [←map_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),map_one]

theorem conj_matrix_one : conjMatrix (1:Mat)=1 := by
  let ϕ := Complex.conjAe.toRingEquiv.mapMatrix (m := I)
  exact ϕ.map_one

theorem conj_weight_exp (z : ℂ) (t : ℝ) :
    star (Complex.exp (-z*(t:ℂ))) = Complex.exp (-(star z)*(t:ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (-z*(t:ℂ))) = Complex.exp (-((starRingEnd ℂ) z)*(t:ℂ))
  rw [←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]

theorem conj_laplace (f : ℝ → Mat) (z : ℂ)
    (hi : IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t) (Ioi 0)) :
    conjMatrix (vectorLaplace f z)=vectorLaplace (fun t => conjMatrix (f t)) (star z) := by
  unfold vectorLaplace
  rw [←conjMatrix.integral_comp_comm hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [Function.comp_apply]
  rw [conj_matrix_smul]
  rw [conj_weight_exp]

theorem real_response_transform (C : ℝ→Mat) (γ M : ℝ)
    (hc : ContinuousOn C (Ici 0)) (hCr : ∀ t≥0,conjMatrix (C t)=C t)
    (hb : ∀ t>0,‖C t‖≤M*Real.exp (-γ*t)) (z : ℂ) (hz : 0<γ+z.re) :
    conjMatrix (vectorLaplace C z)=vectorLaplace C (star z) := by
  rw [conj_laplace C z (vectorLaplace_integrable (hc.mono Ioi_subset_Ici_self) hb z hz)]
  unfold vectorLaplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hCr t ht.le]

/-- Real observed data force the reconstructed original memory to be real. -/
theorem original_reconstructed_memory_real (D : Mat) (C K : ℝ→Mat) (γ MC MK : ℝ)
    (hγ : 0<γ) (hc : ContinuousOn C (Ici 0)) (hk : Continuous K)
    (hCr : ∀ t≥0,conjMatrix (C t)=C t) (hDr : conjMatrix D=D)
    (hcB : ∀ t>0,‖C t‖≤MC*Real.exp (-γ*t)) (hkB : ∀ t>0,‖K t‖≤MK)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0)
    (hK : ∀ z : ℂ,0<z.re → vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+D) :
    ∀ t≥0,conjMatrix (K t)=K t := by
  let f := fun t => conjMatrix (K t)-K t
  have hf : Continuous f := (conjMatrix.continuous.comp hk).sub hk
  have hKInt (z : ℂ) (hz : 0<z.re) :
      IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • K t) (Ioi 0) :=
    vectorLaplace_integrable (M := MK) (γ := 0) hk.continuousOn (fun t ht => by simpa using hkB t ht)
      z (by simpa)
  have zs (z : ℂ) (hz : 0<z.re) : 0<(star z).re := by simpa [Complex.star_def] using hz
  have hSig (z : ℂ) (hz : 0<z.re) :
      conjMatrix (vectorLaplace K (star z))=vectorLaplace K z := by
    rw [hK _ (zs z hz),hK _ hz,map_add,map_sub,conj_matrix_inv _ (hDet _ (zs z hz)),
      real_response_transform C γ MC hc hCr hcB _ (add_pos hγ (zs z hz)),
      conj_matrix_smul,conj_matrix_one,star_star,hDr]
  have hConjInt (z : ℂ) (hz : 0<z.re) :
      IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • conjMatrix (K t)) (Ioi 0) := by
    have hi := conjMatrix.integrable_comp (hKInt (star z) (zs z hz))
    apply hi.congr
    filter_upwards with t
    simp only [Function.comp_apply,conj_matrix_smul,conj_weight_exp,star_star]
  have hInt (z : ℂ) (hz : 0<z.re) :
      IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t) (Ioi 0) := by
    apply (Integrable.sub (hConjInt z hz) (hKInt z hz)).congr
    filter_upwards with t
    simp [f,smul_sub]
  have hzero (z : ℂ) (hz : 0<z.re) : vectorLaplace f z=0 := by
    unfold vectorLaplace
    simp_rw [f,smul_sub]
    rw [integral_sub (hConjInt z hz) (hKInt z hz)]
    change vectorLaplace (fun t => conjMatrix (K t)) z-vectorLaplace K z=0
    have he := conj_laplace K (star z) (hKInt (star z) (zs z hz))
    rw [star_star,hSig z hz] at he
    rw [←he,sub_self]
  have hh : ∀ t>0,f t=0 := laplace_unique_positive_time f 1
    (hInt 1 (by norm_num)) hf.continuousOn
      (fun y => hzero _ (by simp [Complex.add_re,Complex.mul_re]))
  have hcl := (show EqOn f (fun _ : ℝ => (0:Mat)) (Ioi 0) from fun t ht => hh t ht
    ).of_subset_closure hf.continuousOn continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro t ht
  exact sub_eq_zero.mp (hcl ht)

/-- Conjugacy of the actual finite zero catalogue, by the transform of real observations. -/
theorem finite_pole_conjugation (C : ℝ→Mat) (γ MC : ℝ) (hγ : 0<γ)
    (hc : ContinuousOn C (Ici 0)) (hCr : ∀ t≥0,conjMatrix (C t)=C t)
    (hcB : ∀ t>0,‖C t‖≤MC*Real.exp (-γ*t))
    (P : Finset ℂ) (hP : ∀ z,z∈P ↔ z.re=0 ∧ (vectorLaplace C z).det=0) :
    ∃ σ : P≃P,Function.Involutive σ ∧ ∀ p : P,(σ p).val=star p.val := by
  have hmem (p : P) : star p.val∈P := by
    obtain ⟨hre,hdet⟩ := (hP p.val).mp p.property
    have hpos : 0<γ+p.val.re := by simpa [hre]
    have he := real_response_transform C γ MC hc hCr hcB p.val hpos
    have hdet' := congrArg Matrix.det he
    rw [conj_matrix_det,hdet,star_zero] at hdet'
    exact (hP _).mpr ⟨by simpa [Complex.star_def] using hre,hdet'.symm⟩
  let g : P→P := fun p => ⟨star p.val,hmem p⟩
  have hg : Function.Involutive g := by
    intro p
    apply Subtype.ext
    exact star_star _
  exact ⟨{toFun:=g,invFun:=g,left_inv:=hg,right_inv:=hg},hg,fun _=>rfl⟩

#print axioms original_reconstructed_memory_real
#print axioms finite_pole_conjugation
end MZResidue.FiniteAuxiliary.RealData
