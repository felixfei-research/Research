import CriticalRange.ActualFBMAnchorTransport
import Mathlib.Tactic.Abel

/-! ## Actual finite-law stationarity and scaling
The normalized field at b + a • t is formed from the original samples,
not defined by a separate fitted Gaussian law. Its joint finite laws
are obtained by actual Gaussian and product-measure pushforwards and
by uniqueness of a centered Gaussian law with its exact covariance.
This is a source-only draft, separate from spatial diameter scaling. -/

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace CriticalRange

noncomputable section

private theorem affine_real_coord_measurable {I : Type} (j : I) :
    Measurable (fun v : I → ℝ => v j) := measurable_pi_apply j

private theorem affine_real_coord_memLp {I : Type} [Fintype I]
    (μ : Measure (I → ℝ)) [IsGaussian μ] (j : I) :
    MemLp (fun v : I → ℝ => v j) 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.proj j) 2 (by norm_num)

/-- Actual centered Gaussian uniqueness for a finite real coordinate law,
derived using the characteristic function of every continuous linear
functional. The premises compare actual coordinate covariances. -/
theorem finite_centered_gaussian_eq_of_coordinate_covariance {I : Type} [Fintype I]
    (μ ν : Measure (I → ℝ)) [IsGaussian μ] [IsGaussian ν]
    (hμ : ∀ j, (∫ v : I → ℝ, v j ∂μ) = 0)
    (hν : ∀ j, (∫ v : I → ℝ, v j ∂ν) = 0)
    (hcv : ∀ j k, cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);μ] =
      cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);ν]) :
    μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  let Lc (j : I) : ℝ →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) j)
  let a (j : I) : ℝ := Lc j 1
  have hTerm (j : I) (z : ℝ) : Lc j z = a j*z := by
    calc
      _ = Lc j (z • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = z * Lc j 1 := by rw [map_smul,smul_eq_mul]
      _ = _ := mul_comm _ _
  have hRep : (L : (I → ℝ) → ℝ) = (fun v => ∑ j, a j*v j) := by
    funext v
    calc
      L v = ∑ j, Lc j (v j) :=
        (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) L v).symm
      _ = _ := Finset.sum_congr rfl fun j _ => hTerm j (v j)
  have hMean (ξ : Measure (I → ℝ)) [IsGaussian ξ]
      (hm : ∀ j, (∫ v : I → ℝ, v j ∂ξ) = 0) : (∫ v, L v ∂ξ) = 0 := by
    change (∫ v, (L : (I → ℝ) → ℝ) v ∂ξ) = 0
    rw [hRep, integral_finset_sum]
    · simp only [integral_const_mul,hm,mul_zero,Finset.sum_const_zero]
    · exact fun j _ => (IsGaussian.integrable_dual ξ (ContinuousLinearMap.proj j)).const_mul (a j)
  have hVar (ξ : Measure (I → ℝ)) [IsGaussian ξ] :
      Var[L;ξ] = ∑ j, ∑ k, a j*a k*
        cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);ξ] := by
    have hl (j : I) : MemLp (fun v : I → ℝ => a j*v j) 2 ξ :=
      (affine_real_coord_memLp ξ j).const_mul (a j)
    rw [← covariance_self L.continuous.measurable.aemeasurable,hRep,
      covariance_fun_sum_fun_sum hl hl]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [covariance_mul_left,covariance_mul_right]
    ring
  rw [IsGaussian.charFunDual_eq (μ:=μ) L,IsGaussian.charFunDual_eq (μ:=ν) L]
  simp only [integral_complex_ofReal,hMean μ hμ,hMean ν hν,hVar μ,hVar ν,hcv]

section Process

variable {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [NormedAddCommGroup V]
variable [NormedSpace ℝ V] {d : ℕ}

/-- Original-field recentering at b and exact positive spatial
normalization a^(-H), expressed by the inverse of a^H. -/
def literalAffineRecenteredFBM (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (H a : ℝ) (b : V) : Ω × V → EuclideanSpace ℝ (Fin d) :=
  fun p => ((a^H)⁻¹ : ℝ) • (x (p.1,b+a • p.2) - x (p.1,b))

theorem literal_affine_recentered_fbm_measurable [BorelSpace V]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H a : ℝ) (b : V) :
    Measurable (literalAffineRecenteredFBM x H a b) := by
  have htime : Continuous (fun t : V => b+a • t) :=
    continuous_const.add (continuous_id.const_smul a)
  have hleft : Measurable (fun p : Ω × V => x (p.1,b+a • p.2)) :=
    hx.comp (measurable_fst.prodMk (htime.measurable.comp measurable_snd))
  have hright : Measurable (fun p : Ω × V => x (p.1,b)) :=
    hx.comp (measurable_fst.prodMk measurable_const)
  have hsmul : Continuous (fun w : EuclideanSpace ℝ (Fin d) => ((a^H)⁻¹ : ℝ) • w) :=
    continuous_id.const_smul _
  exact hsmul.measurable.comp (hleft.sub hright)

private theorem affine_fbm_eval_measurable {V₀ I : Type} [MeasurableSpace V₀]
    (x : Ω × V₀ → EuclideanSpace ℝ (Fin d)) (hx : Measurable x) (t : I → V₀) :
    Measurable (literalFBMFiniteEval x t) :=
  measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    (PiLp.continuous_apply (2:ℝ≥0∞) (fun _ : Fin d => ℝ) i).measurable.comp
      (hx.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => t j))))))

private theorem isotropic_fbm_covariance_smul_exact {V₀ : Type}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (H : ℝ) {a : ℝ} (ha : 0<a)
    (s t : V₀) :
    isotropicFBMCovariance H (a • s) (a • t) = a^(2*H)*isotropicFBMCovariance H s t := by
  have hnorm (v : V₀) : ‖a • v‖ ^ (2*H) = a^(2*H)*‖v‖^(2*H) := by
    rw [norm_smul,Real.norm_of_nonneg ha.le,Real.mul_rpow ha.le (norm_nonneg v)]
  unfold isotropicFBMCovariance
  simp only [← smul_sub,hnorm]
  ring

/-- Actual coordinate-product finite laws of the normalized transform
are those of the original centered isotropic fBM. The normalization,
translate/scale covariance and independence are proved here from the
given laws, not supplied as equality in distribution. -/
theorem literal_affine_fbm_finite_grid_law {I : Type} [Fintype I]
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H a : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (hH : 0<H) (ha : 0<a)
    (b : V) (t : I → V) :
    P.map (literalFBMFiniteEval (literalAffineRecenteredFBM x H a b) t) =
      P.map (literalFBMFiniteEval x t) := by
  let c : ℝ := a^H
  let τ : Option I → V := fun j => j.elim b (fun u => b+a • t u)
  let A : (Option I → ℝ) →L[ℝ] (I → ℝ) :=
    gaussianAnchorMap (none : Option I) some
  let S : (I → ℝ) →L[ℝ] (I → ℝ) := c⁻¹ • ContinuousLinearMap.id ℝ (I → ℝ)
  let L : (Option I → ℝ) →L[ℝ] (I → ℝ) := S.comp A
  let ξ := literalFBMScalarFiniteLaw P x τ
  let η (i : Fin d) := actualAnchoredSampleLaw (ξ i) (none : Option I) (some : I → Option I)
  let ζ (i : Fin d) := (ξ i).map L
  letI (i : Fin d) : IsGaussian (ξ i) := law.gaussian τ i
  letI (i : Fin d) : IsGaussian (η i) := actualAnchoredSampleLaw_gaussian (ξ i) none some
  letI (i : Fin d) : IsGaussian (ζ i) := isGaussian_map L
  letI (i : Fin d) : IsGaussian (literalFBMScalarFiniteLaw P x t i) := law.gaussian t i
  have hS (v : I → ℝ) (j : I) : S v j = c⁻¹*v j := rfl
  have hτ (j : I) : τ (some j)-τ none = a • t j := by
    change b+a • t j-b = a • t j
    abel
  have hc : 0<c := Real.rpow_pos_of_pos ha H
  have hpow : a^(2*H) = c*c := by
    change a^(2*H)=a^H*a^H
    rw [show 2*H=H+H by ring,Real.rpow_add ha]
  have hcancel : c⁻¹*c⁻¹*a^(2*H)=1 := by
    rw [hpow]
    calc
      _ = (c⁻¹*c)*(c⁻¹*c) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc.ne',one_mul]
  have hηcov (i : Fin d) (j k : I) :
      cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);η i] =
        a^(2*H)*isotropicFBMCovariance H (t j) (t k) := by
    rw [show η i = actualAnchoredSampleLaw (ξ i) (none : Option I)
      (some : I → Option I) by rfl]
    rw [actual_anchored_gaussian_covariance (ξ i) H hH τ none some (law.covariance τ i)]
    simp only [hτ]
    exact isotropic_fbm_covariance_smul_exact H ha (t j) (t k)
  have hηmean (i : Fin d) (j : I) : (∫ v : I → ℝ, v j ∂η i)=0 :=
    actual_anchored_gaussian_mean_zero (ξ i) none some (law.centered τ i) j
  have hζ (i : Fin d) : ζ i = (η i).map S := by
    change (ξ i).map L = ((ξ i).map A).map S
    rw [Measure.map_map S.continuous.measurable A.continuous.measurable]; rfl
  have hζmean (i : Fin d) (j : I) : (∫ v : I → ℝ, v j ∂ζ i)=0 := by
    rw [hζ,integral_map S.continuous.measurable.aemeasurable
      (affine_real_coord_measurable j).aestronglyMeasurable]
    simp only [hS,integral_const_mul,hηmean,mul_zero]
  have hζcov (i : Fin d) (j k : I) :
      cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);ζ i] =
        cov[(fun v : I → ℝ => v j),(fun v : I → ℝ => v k);literalFBMScalarFiniteLaw P x t i] := by
    rw [hζ,covariance_map_fun (affine_real_coord_measurable j).aestronglyMeasurable
      (affine_real_coord_measurable k).aestronglyMeasurable S.continuous.measurable.aemeasurable]
    simp only [hS,covariance_mul_left,covariance_mul_right,hηcov,law.covariance t i]
    calc
      _ = (c⁻¹*c⁻¹*a^(2*H))*isotropicFBMCovariance H (t j) (t k) := by ring
      _ = _ := by rw [hcancel,one_mul]
  have hEach (i : Fin d) : ζ i = literalFBMScalarFiniteLaw P x t i :=
    finite_centered_gaussian_eq_of_coordinate_covariance _ _ (hζmean i) (law.centered t i) (hζcov i)
  let LP : (Fin d → Option I → ℝ) → (Fin d → I → ℝ) := fun z i => L (z i)
  have hmLP : Measurable LP :=
    measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  have hm (i : Fin d) : AEMeasurable (L : (Option I → ℝ) → (I → ℝ)) (ξ i) :=
    L.continuous.measurable.aemeasurable
  have hEval : literalFBMFiniteEval (literalAffineRecenteredFBM x H a b) t =
      LP ∘ literalFBMFiniteEval x τ := by
    funext ω i j
    rfl
  rw [hEval,← Measure.map_map hmLP (affine_fbm_eval_measurable x hx τ),
    law.coordinateProduct τ,law.coordinateProduct t]
  change (Measure.pi ξ).map LP = _
  rw [show (Measure.pi ξ).map LP = Measure.pi ζ from Measure.pi_map_pi hm]
  exact congrArg (fun η : Fin d → Measure (I → ℝ) => Measure.pi η) (funext hEach)

/-- Repack the genuine finite coordinate-product laws into the actual
Euclidean spatial evaluations at each finite parameter tuple. -/
theorem literal_affine_fbm_finite_spatial_grid_law
    [BorelSpace V] {I : Type} [Fintype I]
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H a : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (hH : 0<H) (ha : 0<a)
    (b : V) (t : I → V) :
    P.map (fun (ω : Ω) (j : I) => literalAffineRecenteredFBM x H a b (ω,t j)) =
      P.map (fun (ω : Ω) (j : I) => x (ω,t j)) := by
  let y := literalAffineRecenteredFBM x H a b
  let pack : (Fin d → I → ℝ) → I → EuclideanSpace ℝ (Fin d) :=
    fun z j => WithLp.toLp (2:ℝ≥0∞) (fun i => z i j)
  have hp : Measurable pack := by
    apply measurable_pi_lambda
    intro j
    exact (PiLp.continuous_toLp (2:ℝ≥0∞) (fun _ : Fin d => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hy : Measurable y := literal_affine_recentered_fbm_measurable x hx H a b
  have hpy : pack ∘ literalFBMFiniteEval y t = (fun (ω : Ω) (j : I) => y (ω,t j)) := by
    funext ω j
    ext i
    rfl
  have hpx : pack ∘ literalFBMFiniteEval x t = (fun (ω : Ω) (j : I) => x (ω,t j)) := by
    funext ω j
    ext i
    rfl
  change P.map (fun ω j => y (ω,t j)) = _
  rw [← hpy,← hpx,← Measure.map_map hp (affine_fbm_eval_measurable y hy t),
    ← Measure.map_map hp (affine_fbm_eval_measurable x hx t)]
  exact congrArg (fun m : Measure (Fin d → I → ℝ) => m.map pack)
    (literal_affine_fbm_finite_grid_law P x hx H a law hH ha b t)

end Process
end
end CriticalRange
