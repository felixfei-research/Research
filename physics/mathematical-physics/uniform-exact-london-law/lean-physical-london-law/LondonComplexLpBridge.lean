import LondonRealComplexification
import Mathlib.MeasureTheory.Function.L2Space

namespace LondonOperator
noncomputable section
open MeasureTheory
open RealComplexification
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

def lpRealToComplex : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ

def lpComplexificationRead (x:RealComplexification (Lp ℝ 2 μ)) : Lp ℂ 2 μ :=
  lpRealToComplex μ (re x)+Complex.I • lpRealToComplex μ (im x)

lemma lpComplexificationRead_ae (x:RealComplexification (Lp ℝ 2 μ)) :
    ∀ᵐt ∂μ,lpComplexificationRead μ x t=(re x t:ℂ)+(im x t:ℂ)*Complex.I := by
  unfold lpComplexificationRead lpRealToComplex
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (re x))
      (Complex.I • Complex.ofRealCLM.compLpL 2 μ (im x)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 μ (im x)),
    Complex.ofRealCLM.coeFn_compLpL (re x),Complex.ofRealCLM.coeFn_compLpL (im x)] with t h1 h2 h3 h4
  change _ = (Complex.ofRealCLM.compLpL 2 μ (re x)) t + (Complex.I • Complex.ofRealCLM.compLpL 2 μ (im x)) t at h1
  change _ = Complex.I * (Complex.ofRealCLM.compLpL 2 μ (im x)) t at h2
  rw [h1,h2,h3,h4]
  change (re x t:ℂ)+Complex.I*(im x t:ℂ)=(re x t:ℂ)+(im x t:ℂ)*Complex.I
  ring

def lpComplexificationLinear : RealComplexification (Lp ℝ 2 μ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := lpComplexificationRead μ
  map_add' x y := by
    apply Lp.ext
    filter_upwards [lpComplexificationRead_ae μ (x+y),lpComplexificationRead_ae μ x,
      lpComplexificationRead_ae μ y,Lp.coeFn_add (lpComplexificationRead μ x) (lpComplexificationRead μ y),
      Lp.coeFn_add (re x) (re y),Lp.coeFn_add (im x) (im y)] with t hxy hx hy hAdd hr hi
    change _ = lpComplexificationRead μ x t + lpComplexificationRead μ y t at hAdd
    change _ = re x t + re y t at hr
    change _ = im x t + im y t at hi
    rw [hxy,hAdd,hx,hy,re_add,im_add,hr,hi]
    push_cast;ring
  map_smul' a x := by
    apply Lp.ext
    filter_upwards [lpComplexificationRead_ae μ (a•x),lpComplexificationRead_ae μ x,
      Lp.coeFn_smul a (lpComplexificationRead μ x),
      Lp.coeFn_sub (a.re•re x) (a.im•im x),Lp.coeFn_add (a.im•re x) (a.re•im x),
      Lp.coeFn_smul a.re (re x),Lp.coeFn_smul a.im (im x),
      Lp.coeFn_smul a.im (re x),Lp.coeFn_smul a.re (im x)] with t hax hx hS hSub hAdd hr hi hri hir
    change lpComplexificationRead μ (a•x) t = (a•lpComplexificationRead μ x) t
    change _ = a * lpComplexificationRead μ x t at hS
    change _ = (a.re•re x) t - (a.im•im x) t at hSub
    change _ = (a.im•re x) t + (a.re•im x) t at hAdd
    change _ = a.re * re x t at hr
    change _ = a.im * im x t at hi
    change _ = a.im * re x t at hri
    change _ = a.re * im x t at hir
    rw [hax,hS,hx,re_smul,im_smul,hSub,hAdd,hr,hi,hri,hir]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

lemma lpL2_real_norm_sq (f:Lp ℝ 2 μ) : ‖f‖^2=∫t,f t^2∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  ext t
  simp [RCLike.inner_apply,pow_two]

lemma lpL2_complex_norm_sq (f:Lp ℂ 2 μ) : ‖f‖^2=∫t,‖f t‖^2∂μ := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def]
  have hE : (fun t=>⟪f t,f t⟫_ℂ) = fun t=>((‖f t‖^2:ℝ):ℂ) := by
    funext t
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [hE,integral_complex_ofReal]
  rfl

lemma lpComplexification_norm (x:RealComplexification (Lp ℝ 2 μ)) :
    ‖lpComplexificationRead μ x‖=‖x‖ := by
  have hI1 : Integrable (fun t=>re x t^2) μ := (Lp.memLp (re x)).integrable_sq
  have hI2 : Integrable (fun t=>im x t^2) μ := (Lp.memLp (im x)).integrable_sq
  have H : ‖lpComplexificationRead μ x‖^2=‖x‖^2 := by
    rw [lpL2_complex_norm_sq,RealComplexification.norm_sq,lpL2_real_norm_sq,lpL2_real_norm_sq,
      ←integral_add hI1 hI2]
    apply integral_congr_ae
    filter_upwards [lpComplexificationRead_ae μ x] with t ht
    rw [ht,Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  nlinarith only [H,norm_nonneg (lpComplexificationRead μ x),norm_nonneg x]

def lpComplexificationIsometry : RealComplexification (Lp ℝ 2 μ) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  ⟨lpComplexificationLinear μ,lpComplexification_norm μ⟩

def lpComplexificationParts (f:Lp ℂ 2 μ):RealComplexification (Lp ℝ 2 μ) :=
  mk (Complex.reCLM.compLpL 2 μ f) (Complex.imCLM.compLpL 2 μ f)

theorem lpComplexification_surjective : Function.Surjective (lpComplexificationIsometry μ) := by
  intro f
  refine ⟨lpComplexificationParts μ f,?_⟩
  apply Lp.ext
  change lpComplexificationRead μ (lpComplexificationParts μ f) =ᵐ[μ] f
  filter_upwards [lpComplexificationRead_ae μ (lpComplexificationParts μ f),
    Complex.reCLM.coeFn_compLpL f,Complex.imCLM.coeFn_compLpL f] with t ht hr hi
  rw [ht]
  change (Complex.reCLM.compLpL 2 μ f t:ℂ)+(Complex.imCLM.compLpL 2 μ f t:ℂ)*Complex.I=f t
  rw [hr,hi]
  exact Complex.re_add_im (f t)

def lpComplexificationUnitary : RealComplexification (Lp ℝ 2 μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (lpComplexificationIsometry μ) (lpComplexification_surjective μ)

#print axioms lpComplexification_norm
#print axioms lpComplexification_surjective
end
end LondonOperator
