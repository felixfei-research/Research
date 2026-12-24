import CriticalRange.ActualFBMAnchoredGridCovariance
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite Fourier cylinder mixing for actual anchored isotropic fBM
blocks. No nonsingular joint law, bounded-density approximation, or
mixing assumption is required: the exact finite Gaussian character on
the original sample space factors at infinity by covariance decay. -/

open Bornology Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace CriticalRange
noncomputable section

variable {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [NormedAddCommGroup V]
variable {d : ℕ}

private def realFourierPhase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private theorem realFourierPhase_add (x y : ℝ) :
    realFourierPhase (x+y) = realFourierPhase x*realFourierPhase y := by
  simp only [realFourierPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem realFourierPhase_sum {I : Type*} (s : Finset I) (c : I → ℝ) :
    realFourierPhase (∑ i ∈ s, c i) = ∏ i ∈ s, realFourierPhase (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFourierPhase]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, realFourierPhase_add, ih]

private theorem mixing_gaussian_centered_clm {I : Type*} [Fintype I]
    (μ : Measure (I → ℝ)) [IsGaussian μ]
    (hm : ∀ j, (∫ z : I → ℝ, z j ∂μ) = 0)
    (L : (I → ℝ) →L[ℝ] ℝ) :
    (∫ z, L z ∂μ) = 0 := by
  classical
  let Lj (j : I) := L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) j)
  let a (j : I) : ℝ := Lj j 1
  have hl (j : I) (y : ℝ) : Lj j y = a j*y := by
    calc
      _ = Lj j (y • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = y * Lj j 1 := by rw [map_smul,smul_eq_mul]
      _ = _ := mul_comm _ _
  have hfun : (L : (I → ℝ) → ℝ) = (fun z => ∑ j, a j*z j) := by
    funext z
    calc
      L z = ∑ j, Lj j (z j) :=
        (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) L z).symm
      _ = _ := Finset.sum_congr rfl fun j _ => hl j _
  rw [hfun,integral_finset_sum]
  · simp only [integral_const_mul,hm,mul_zero,Finset.sum_const_zero]
  · exact fun j _ =>
      (IsGaussian.integrable_dual μ (ContinuousLinearMap.proj j)).const_mul (a j)

private theorem mixing_clm_character {I : Type*} [Fintype I]
    (μ : Measure (I → ℝ)) [IsGaussian μ]
    (hm : ∀ j, (∫ z : I → ℝ, z j ∂μ) = 0)
    (L : (I → ℝ) →L[ℝ] ℝ) :
    (∫ z, realFourierPhase (L z) ∂μ) = Complex.exp (-(Var[L;μ]:ℂ)/2) := by
  change charFunDual μ L = _
  rw [IsGaussian.charFunDual_eq (μ:=μ) L]
  simp only [integral_complex_ofReal, mixing_gaussian_centered_clm μ hm L,
    Complex.ofReal_zero, zero_mul,zero_sub,neg_div]

private theorem literal_fbm_grid_character_factor {T : Type} [Fintype T]
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (τ : T → V)
    (L : Fin d → (T → ℝ) →L[ℝ] ℝ) :
    (∫ ω, realFourierPhase (∑ i, L i (literalFBMFiniteEval x τ ω i)) ∂P) =
      ∏ i, Complex.exp (-(Var[(fun ω => L i (literalFBMFiniteEval x τ ω i));P]:ℂ)/2) := by
  let ξ := literalFBMScalarFiniteLaw P x τ
  let E := literalFBMFiniteEval x τ
  let φ (i : Fin d) : (T → ℝ) → ℂ := fun z => realFourierPhase (L i z)
  letI (i : Fin d) : IsGaussian (ξ i) := law.gaussian τ i
  have hE : Measurable E := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) i).measurable.comp
        (hx.comp (measurable_id.prodMk measurable_const))))
  have hφ (i : Fin d) : Continuous (φ i) := by
    dsimp only [φ,realFourierPhase]
    fun_prop
  have hf : Measurable (fun z : Fin d → T → ℝ => ∏ i, φ i (z i)) := by
    exact Finset.measurable_prod _ (fun i _ => (hφ i).measurable.comp (measurable_pi_apply i))
  calc
    _ = ∫ ω, ∏ i, φ i (E ω i) ∂P := by
      simp only [realFourierPhase_sum,φ,E]
    _ = ∫ z : Fin d → T → ℝ, ∏ i, φ i (z i) ∂(P.map E) :=
      (integral_map hE.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∏ i, ∫ z, φ i z ∂(ξ i) := by
      change (∫ z, ∏ i, φ i (z i) ∂(P.map (literalFBMFiniteEval x τ))) = _
      rw [law.coordinateProduct τ,integral_fintype_prod_eq_prod]
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (∫ z, φ i z ∂(ξ i)) =
          Complex.exp (-(Var[L i;ξ i]:ℂ)/2) from
        mixing_clm_character (ξ i) (law.centered τ i) (L i)]
      have hEi : Measurable (fun ω => E ω i) := (measurable_pi_apply i).comp hE
      have hvar := variance_map (μ:=P) (L i).continuous.measurable.aemeasurable
        hEi.aemeasurable
      exact congrArg (fun r : ℝ => Complex.exp (-(r:ℂ)/2)) hvar

/-- Actual one-coordinate anchored scalar block, in the original space. -/
def literalFBMAnchoredScalarGridLinear {I : Type*} [Fintype I]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (b : V) (s : I → V)
    (a : Fin d → I → ℝ) (i : Fin d) (ω : Ω) : ℝ :=
  ∑ j, a i j * literalAnchoredFBMCoordinate x b (s j) i ω

/-- Joint character for any weights and finite time nodes, including
degenerate grids. -/
def literalFBMAnchoredGridFourier {I : Type*} [Fintype I]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (b : V) (s : I → V)
    (a : Fin d → I → ℝ) (ω : Ω) : ℂ :=
  realFourierPhase (∑ i, literalFBMAnchoredScalarGridLinear x b s a i ω)

private theorem scalar_anchor_grid_memLp {I : Type*} [Fintype I]
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : V) (s : I → V) (a : Fin d → I → ℝ) (i : Fin d) :
    MemLp (literalFBMAnchoredScalarGridLinear x b s a i) 2 P := by
  unfold literalFBMAnchoredScalarGridLinear
  exact memLp_finset_sum _ (fun j _ =>
    (literal_fbm_anchored_coordinate_memLp P x hx H law b (s j) i).const_mul (a i j))

private theorem scalar_anchor_grid_covariance {I J : Type*} [Fintype I] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b c : V) (s : I → V) (t : J → V) (a : Fin d → I → ℝ) (q : Fin d → J → ℝ) (i : Fin d) :
    cov[literalFBMAnchoredScalarGridLinear x b s a i,
        literalFBMAnchoredScalarGridLinear x c t q i;P] =
      ∑ j : I, ∑ l : J, a i j * (q i l * isotropicAnchoredCrossCovariance H (c-b) (s j) (t l)) := by
  have hS (j : I) : MemLp (fun ω => a i j * literalAnchoredFBMCoordinate x b (s j) i ω) 2 P :=
    (literal_fbm_anchored_coordinate_memLp P x hx H law b (s j) i).const_mul (a i j)
  have hT (l : J) : MemLp (fun ω => q i l * literalAnchoredFBMCoordinate x c (t l) i ω) 2 P :=
    (literal_fbm_anchored_coordinate_memLp P x hx H law c (t l) i).const_mul (q i l)
  unfold literalFBMAnchoredScalarGridLinear
  rw [covariance_fun_sum_fun_sum hS hT]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_mul_left,covariance_mul_right,literal_fbm_anchored_coordinate_covariance P x hx H law,
    if_pos rfl]

private theorem scalar_anchor_grid_variance_stationary {I : Type*} [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b c : V) (s : I → V) (a : Fin d → I → ℝ) (i : Fin d) :
    Var[literalFBMAnchoredScalarGridLinear x c s a i;P] =
      Var[literalFBMAnchoredScalarGridLinear x b s a i;P] := by
  rw [← covariance_self (scalar_anchor_grid_memLp P x hx H law c s a i).aemeasurable,
      ← covariance_self (scalar_anchor_grid_memLp P x hx H law b s a i).aemeasurable]
  simp only [scalar_anchor_grid_covariance P x hx H law,sub_self]

private def gridMixLeftMap {I J : Type*} [Fintype I] (a : I → ℝ) :
    ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • ((ContinuousLinearMap.proj (Sum.inl (some j)) :
      ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (Sum.inl none) : ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ))

private def gridMixRightMap {I J : Type*} [Fintype J] (a : J → ℝ) :
    ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • ((ContinuousLinearMap.proj (Sum.inr (some j)) :
      ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (Sum.inr none) : ((Option I ⊕ Option J) → ℝ) →L[ℝ] ℝ))

/-- Genuine mixing of finite Fourier cylinders of two actual anchored
blocks at large spatial separation. The finite variables on both sides
are evaluated on the original fBM; no Gaussian nondegeneracy is assumed. -/
theorem literal_fbm_anchored_finite_fourier_mixing [InnerProductSpace ℝ V]
    {I J : Type} [Fintype I] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (hH : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : V) (s : I → V) (t : J → V) (a : Fin d → I → ℝ) (q : Fin d → J → ℝ) :
    Tendsto (fun k : V => ∫ ω, literalFBMAnchoredGridFourier x b s a ω *
        literalFBMAnchoredGridFourier x (b+k) t q ω ∂P) (cobounded V)
      (𝓝 ((∫ ω, literalFBMAnchoredGridFourier x b s a ω ∂P) *
        (∫ ω, literalFBMAnchoredGridFourier x b t q ω ∂P))) := by
  let τ (k : V) : (Option I ⊕ Option J) → V :=
    Sum.elim (fun j => j.elim b (fun u => b+s u)) (fun j => j.elim (b+k) (fun u => b+k+t u))
  let L (i : Fin d) := gridMixLeftMap (J:=J) (a i)
  let R (i : Fin d) := gridMixRightMap (I:=I) (q i)
  let U (i : Fin d) := literalFBMAnchoredScalarGridLinear x b s a i
  let W (k : V) (i : Fin d) := literalFBMAnchoredScalarGridLinear x (b+k) t q i
  have hL (k : V) (i : Fin d) (ω : Ω) : L i (literalFBMFiniteEval x (τ k) ω i) = U i ω := by
    simp only [L,U,gridMixLeftMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
      literalFBMAnchoredScalarGridLinear,literalAnchoredFBMCoordinate,Pi.sub_apply,
      literalFBMCoordinate,literalFBMFiniteEval,τ,Sum.elim_inl,Option.elim_some,Option.elim_none]
  have hR (k : V) (i : Fin d) (ω : Ω) : R i (literalFBMFiniteEval x (τ k) ω i) = W k i ω := by
    simp only [R,W,gridMixRightMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
      literalFBMAnchoredScalarGridLinear,literalAnchoredFBMCoordinate,Pi.sub_apply,
      literalFBMCoordinate,literalFBMFiniteEval,τ,Sum.elim_inr,Option.elim_some,Option.elim_none]
  have hU (i : Fin d) : MemLp (U i) 2 P := scalar_anchor_grid_memLp P x hx H law b s a i
  have hW (k : V) (i : Fin d) : MemLp (W k i) 2 P :=
    scalar_anchor_grid_memLp P x hx H law (b+k) t q i
  have hvarW (k : V) (i : Fin d) : Var[W k i;P] = Var[W 0 i;P] :=
    scalar_anchor_grid_variance_stationary P x hx H law (b+0) (b+k) t q i
  have hcov (i : Fin d) :
      Tendsto (fun k : V => cov[U i,W k i;P]) (cobounded V) (𝓝 0) := by
    have he (k : V) : b+k-b=k := by abel
    simp only [U,W,scalar_anchor_grid_covariance P x hx H law,he]
    have hterm (j : I) (l : J) :
        Tendsto (fun k : V => a i j * (q i l * isotropicAnchoredCrossCovariance H k (s j) (t l)))
          (cobounded V) (𝓝 0) := by
      have h := (isotropic_radial_mixed_difference_tendsto H hH (t l) (-(s j))).div_const 2
      have h' : Tendsto (fun k : V => isotropicAnchoredCrossCovariance H k (s j) (t l))
          (cobounded V) (𝓝 0) := by simpa only [isotropicAnchoredCrossCovariance,zero_div] using h
      simpa only [mul_zero] using (tendsto_const_nhds (x:=a i j)).mul
        ((tendsto_const_nhds (x:=q i l)).mul h')
    have hrow (j : I) :
        Tendsto (fun k : V => ∑ l : J, a i j * (q i l *
          isotropicAnchoredCrossCovariance H k (s j) (t l))) (cobounded V) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun l _ => hterm j l)
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun j _ => hrow j)
  have hjoint (k : V) :
      (∫ ω, literalFBMAnchoredGridFourier x b s a ω * literalFBMAnchoredGridFourier x (b+k) t q ω ∂P) =
        ∏ i : Fin d, Complex.exp (-(Var[U i+W k i;P]:ℂ)/2) := by
    have hsum (i : Fin d) : (fun ω => (L i+R i) (literalFBMFiniteEval x (τ k) ω i)) =
        U i+W k i := by
      funext ω
      simp only [ContinuousLinearMap.add_apply,Pi.add_apply,hL,hR]
    calc
      _ = ∫ ω, realFourierPhase (∑ i : Fin d, (L i+R i) (literalFBMFiniteEval x (τ k) ω i)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        change realFourierPhase (∑ i : Fin d, U i ω) *
          realFourierPhase (∑ i : Fin d, W k i ω) =
            realFourierPhase (∑ i : Fin d, (L i+R i) (literalFBMFiniteEval x (τ k) ω i))
        rw [← realFourierPhase_add]
        simp only [ContinuousLinearMap.add_apply,hL,hR,Finset.sum_add_distrib]
      _ = _ := by
        simpa only [hsum] using
          literal_fbm_grid_character_factor P x hx H law (τ k) (fun i => L i+R i)
  have hmU : (∫ ω, literalFBMAnchoredGridFourier x b s a ω ∂P) =
      ∏ i : Fin d, Complex.exp (-(Var[U i;P]:ℂ)/2) := by
    simpa only [hL,literalFBMAnchoredGridFourier,U] using
      literal_fbm_grid_character_factor P x hx H law (τ 0) L
  have hmW : (∫ ω, literalFBMAnchoredGridFourier x b t q ω ∂P) =
      ∏ i : Fin d, Complex.exp (-(Var[W 0 i;P]:ℂ)/2) := by
    simpa only [hR,literalFBMAnchoredGridFourier,W,add_zero] using
      literal_fbm_grid_character_factor P x hx H law (τ 0) R
  have hlimit (i : Fin d) : Tendsto (fun k : V => Var[U i+W k i;P]) (cobounded V)
      (𝓝 (Var[U i;P]+Var[W 0 i;P])) := by
    have hvar (k : V) : Var[U i+W k i;P] = Var[U i;P]+2*cov[U i,W k i;P]+Var[W 0 i;P] := by
      rw [variance_add (hU i) (hW k i),hvarW]
    simp_rw [hvar]
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=Var[U i;P])).add
        ((tendsto_const_nhds (x:=(2:ℝ))).mul (hcov i))).add
        (tendsto_const_nhds (x:=Var[W 0 i;P]))
  have hexp : Continuous (fun r : ℝ => Complex.exp (-(r:ℂ)/2)) := by fun_prop
  have hprod (i : Fin d) :
      Tendsto (fun k : V => Complex.exp (-(Var[U i+W k i;P]:ℂ)/2)) (cobounded V)
        (𝓝 (Complex.exp (-(Var[U i;P]:ℂ)/2)*Complex.exp (-(Var[W 0 i;P]:ℂ)/2))) := by
    have he :
        Complex.exp (-((Var[U i;P]+Var[W 0 i;P] : ℝ):ℂ)/2) =
          Complex.exp (-(Var[U i;P]:ℂ)/2)*Complex.exp (-(Var[W 0 i;P]:ℂ)/2) := by
      rw [← Complex.exp_add, Complex.ofReal_add]
      congr 1
      ring
    rw [← he]
    exact (show Tendsto (fun r : ℝ => Complex.exp (-(r:ℂ)/2))
        (𝓝 (Var[U i;P]+Var[W 0 i;P])) _ from hexp.continuousAt).comp (hlimit i)
  simp_rw [hjoint,hmU,hmW,← Finset.prod_mul_distrib]
  exact tendsto_finset_prod Finset.univ (fun i _ => hprod i)

end
end CriticalRange
