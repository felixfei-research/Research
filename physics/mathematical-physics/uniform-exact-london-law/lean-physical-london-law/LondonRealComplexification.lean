import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace LondonOperator
noncomputable section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical complexification of a real Hilbert space, represented by
its two real components with the genuine Hilbert-product norm. -/
def RealComplexification := WithLp 2 (V × V)

namespace RealComplexification
variable {V}
instance : NormedAddCommGroup (RealComplexification V) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (V×V)))
instance [CompleteSpace V] : CompleteSpace (RealComplexification V) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (V×V)))

def mk (x y:V) : RealComplexification V := WithLp.toLp 2 (x,y)
def re (x:RealComplexification V) : V := (WithLp.ofLp x).1
def im (x:RealComplexification V) : V := (WithLp.ofLp x).2

@[ext] lemma ext {x y:RealComplexification V} (hr:re x=re y)(hi:im x=im y):x=y :=
  WithLp.ofLp_injective 2 (Prod.ext hr hi)

@[simp] lemma re_mk (x y:V):re (mk x y)=x := rfl
@[simp] lemma im_mk (x y:V):im (mk x y)=y := rfl
@[simp] lemma re_zero : re (0:RealComplexification V)=0 := rfl
@[simp] lemma im_zero : im (0:RealComplexification V)=0 := rfl
@[simp] lemma re_add (x y:RealComplexification V):re (x+y)=re x+re y := rfl
@[simp] lemma im_add (x y:RealComplexification V):im (x+y)=im x+im y := rfl
@[simp] lemma re_neg (x:RealComplexification V):re (-x)= -re x := rfl
@[simp] lemma im_neg (x:RealComplexification V):im (-x)= -im x := rfl
@[simp] lemma re_sub (x y:RealComplexification V):re (x-y)=re x-re y := rfl
@[simp] lemma im_sub (x y:RealComplexification V):im (x-y)=im x-im y := rfl

instance : SMul ℂ (RealComplexification V) :=
  ⟨fun a x=>mk (a.re • re x-a.im • im x) (a.im • re x+a.re • im x)⟩

@[simp] lemma re_smul (a:ℂ)(x:RealComplexification V) :
    re (a•x)=a.re • re x-a.im • im x := rfl
@[simp] lemma im_smul (a:ℂ)(x:RealComplexification V) :
    im (a•x)=a.im • re x+a.re • im x := rfl

instance : Module ℂ (RealComplexification V) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by
    ext <;> simp only [re_smul,im_smul,Complex.mul_re,Complex.mul_im,
      add_smul,sub_smul,smul_add,smul_sub,smul_smul] <;> module
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp only [re_add,im_add,re_smul,im_smul,smul_add] <;> abel
  add_smul a b x := by
    ext <;> simp only [re_add,im_add,re_smul,im_smul,Complex.add_re,Complex.add_im,add_smul] <;> abel
  zero_smul x := by ext <;> simp

lemma norm_sq (x:RealComplexification V): ‖x‖^2=‖re x‖^2+‖im x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

instance : Inner ℂ (RealComplexification V) :=
  ⟨fun x y=>⟨⟪re x,re y⟫_ℝ+⟪im x,im y⟫_ℝ,
    ⟪re x,im y⟫_ℝ-⟪im x,re y⟫_ℝ⟩⟩

lemma inner_re (x y:RealComplexification V) :
    (⟪x,y⟫_ℂ).re=⟪re x,re y⟫_ℝ+⟪im x,im y⟫_ℝ := rfl
lemma inner_im (x y:RealComplexification V) :
    (⟪x,y⟫_ℂ).im=⟪re x,im y⟫_ℝ-⟪im x,re y⟫_ℝ := rfl

lemma complex_norm_smul (a:ℂ)(x:RealComplexification V) :
    ‖a•x‖=‖a‖*‖x‖ := by
  have H : ‖a•x‖^2=(‖a‖*‖x‖)^2 := by
    rw [mul_pow, norm_sq (a•x),norm_sq x,Complex.sq_norm,Complex.normSq_apply,re_smul,im_smul,
      ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm (im x) (re x), real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  nlinarith only [H,norm_nonneg (a•x),mul_nonneg (norm_nonneg a) (norm_nonneg x)]

instance : NormedSpace ℂ (RealComplexification V) where
  norm_smul_le a x := (complex_norm_smul a x).le

instance : InnerProductSpace ℂ (RealComplexification V) where
  norm_sq_eq_re_inner x := by
    change ‖x‖^2=(⟪x,x⟫_ℂ).re
    rw [norm_sq,inner_re,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    apply Complex.ext
    · change ((starRingEnd ℂ) ⟪y,x⟫_ℂ).re=(⟪x,y⟫_ℂ).re
      rw [Complex.conj_re,inner_re,inner_re,real_inner_comm (re y),real_inner_comm (im y)]
    · change ((starRingEnd ℂ) ⟪y,x⟫_ℂ).im=(⟪x,y⟫_ℂ).im
      rw [Complex.conj_im,inner_im,inner_im,real_inner_comm (re y),real_inner_comm (im y)]
      ring
  add_left x y z := by
    apply Complex.ext
    · change (⟪x+y,z⟫_ℂ).re=(⟪x,z⟫_ℂ+⟪y,z⟫_ℂ).re
      simp only [inner_re,Complex.add_re,re_add,im_add,inner_add_left]
      ring
    · change (⟪x+y,z⟫_ℂ).im=(⟪x,z⟫_ℂ+⟪y,z⟫_ℂ).im
      simp only [inner_im,Complex.add_im,re_add,im_add,inner_add_left]
      ring
  smul_left x y a := by
    apply Complex.ext
    · change (⟪a•x,y⟫_ℂ).re=(((starRingEnd ℂ) a)*⟪x,y⟫_ℂ).re
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,inner_re,inner_im,re_smul,im_smul,
        inner_sub_left,inner_add_left,real_inner_smul_left]
      ring
    · change (⟪a•x,y⟫_ℂ).im=(((starRingEnd ℂ) a)*⟪x,y⟫_ℂ).im
      simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,inner_re,inner_im,re_smul,im_smul,
        inner_sub_left,inner_add_left,real_inner_smul_left]
      ring

variable {W:Type*}[NormedAddCommGroup W][InnerProductSpace ℝ W]

def liftLinear (T:V→L[ℝ]W) : RealComplexification V →ₗ[ℂ] RealComplexification W where
  toFun x:=mk (T (re x)) (T (im x))
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp [map_smul]

@[simp] lemma liftLinear_re (T:V→L[ℝ]W)(x:RealComplexification V):
    re (liftLinear T x)=T (re x) := rfl
@[simp] lemma liftLinear_im (T:V→L[ℝ]W)(x:RealComplexification V):
    im (liftLinear T x)=T (im x) := rfl

lemma liftLinear_bound (T:V→L[ℝ]W)(x:RealComplexification V):
    ‖liftLinear T x‖≤‖T‖*‖x‖ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg (T (re x))) (T.le_opNorm (re x)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg (T (im x))) (T.le_opNorm (im x)) 2
  have H : ‖liftLinear T x‖^2≤(‖T‖*‖x‖)^2 := by
    rw [mul_pow,norm_sq,norm_sq,liftLinear_re,liftLinear_im]
    simp only [mul_pow] at h1 h2
    nlinarith only [h1,h2]
  nlinarith only [H,norm_nonneg (liftLinear T x),mul_nonneg (norm_nonneg T) (norm_nonneg x)]

def lift (T:V→L[ℝ]W) : RealComplexification V →L[ℂ] RealComplexification W :=
  (liftLinear T).mkContinuous ‖T‖ (liftLinear_bound T)

@[simp] lemma lift_re (T:V→L[ℝ]W)(x:RealComplexification V):re (lift T x)=T (re x) := rfl
@[simp] lemma lift_im (T:V→L[ℝ]W)(x:RealComplexification V):im (lift T x)=T (im x) := rfl

theorem lift_dense (T:V→L[ℝ]W)(hT:DenseRange T) : DenseRange (lift T) := by
  rw [Metric.denseRange_iff] at hT ⊢
  intro x ε hε
  obtain ⟨u,hu⟩:=hT (re x) (ε/2) (by positivity)
  obtain ⟨v,hv⟩:=hT (im x) (ε/2) (by positivity)
  rw [dist_eq_norm] at hu hv
  refine ⟨mk u v,?_⟩
  rw [dist_eq_norm]
  have H : ‖x-lift T (mk u v)‖^2 = ‖re x-T u‖^2+‖im x-T v‖^2 := by
    rw [norm_sq,re_sub,im_sub,lift_re,lift_im,re_mk,im_mk]
  nlinarith only [H,hu,hv,norm_nonneg (re x-T u),norm_nonneg (im x-T v),
    norm_nonneg (x-lift T (mk u v)),sq_nonneg ε]

theorem lift_adjoint [CompleteSpace V][CompleteSpace W](T:V→L[ℝ]W) :
    ContinuousLinearMap.adjoint (lift T)=lift (ContinuousLinearMap.adjoint T) := by
  apply ContinuousLinearMap.ext
  intro x
  have H (y:RealComplexification V) :
      ⟪ContinuousLinearMap.adjoint (lift T) x,y⟫_ℂ=
        ⟪lift (ContinuousLinearMap.adjoint T) x,y⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    apply Complex.ext
    · simp only [inner_re,lift_re,lift_im,ContinuousLinearMap.adjoint_inner_left]
    · simp only [inner_im,lift_re,lift_im,ContinuousLinearMap.adjoint_inner_left]
  have hz:=H (ContinuousLinearMap.adjoint (lift T) x-lift (ContinuousLinearMap.adjoint T) x)
  have hz0 : ⟪ContinuousLinearMap.adjoint (lift T) x-lift (ContinuousLinearMap.adjoint T) x,
    ContinuousLinearMap.adjoint (lift T) x-lift (ContinuousLinearMap.adjoint T) x⟫_ℂ=0 := by
    rw [inner_sub_left,hz,_root_.sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz0)

#print axioms complex_norm_smul
#print axioms lift_dense
#print axioms lift_adjoint
end RealComplexification
end
end LondonOperator
