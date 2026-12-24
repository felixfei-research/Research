import BOActualResolventPairing

/-! The zero-regulator bounded real Toeplitz realization is defined
on the full actual Hardy L² space and has every nonreal resolvent.
It agrees on the actual common domain with the L²-symbol Toeplitz
operator, so both original regulator families use the same
strong-on-core convergence mechanism. -/
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualFullDomainOperator (A:H→L[ℂ]H):(⊤:Submodule ℂ H)→ₗ[ℂ]H:=
  A.toLinearMap.comp (⊤:Submodule ℂ H).subtype

theorem actual_bounded_operator_large_resolvent (A:H→L[ℂ]H) (z:ℂ) (hz:z≠0) (hBig:‖A‖<‖z‖):
    Nonempty (ActualDomainResolvent ⊤ (actualFullDomainOperator A) z) := by
  let K:H→L[ℂ]H:=z⁻¹ • A
  have hK:‖K‖<1:=by
    unfold K
    rw [norm_smul,norm_inv,inv_mul_eq_div]
    exact (div_lt_one (norm_pos_iff.mpr hz)).mpr hBig
  let W:H→L[ℂ]H:=1-K
  have hW:IsUnit W:=isUnit_one_sub_of_norm_lt_one hK
  let V:=Ring.inverse W
  let R:H→L[ℂ]H:=(-z⁻¹) • V
  have hWV:W*V=1:=Ring.mul_inverse_cancel W hW
  have hVW:V*W=1:=Ring.inverse_mul_cancel W hW
  refine ⟨⟨R,fun _=>Submodule.mem_top,?_,?_⟩⟩
  · intro x
    have he:actualFullDomainOperator A ⟨R x,Submodule.mem_top⟩-z • R x=W (V x):=by
      change A ((-z⁻¹) • V x)-z • ((-z⁻¹) • V x)=V x-z⁻¹ • A (V x)
      rw [map_smul,smul_smul]
      have h:z*(-z⁻¹)=-1:=by field_simp
      rw [h,neg_smul,neg_smul,one_smul]
      abel
    rw [he]
    exact congrArg (fun f:H→L[ℂ]H=>f x) hWV
  · intro f
    have he:actualFullDomainOperator A f-z • (f:H)=(-z) • W f:=by
      change A f-z • (f:H)=(-z) • ((f:H)-z⁻¹ • A f)
      rw [smul_sub,smul_smul]
      have h:(-z)*z⁻¹=-1:=by field_simp
      rw [h,neg_smul,neg_smul,one_smul]
      abel
    rw [he]
    change (-z⁻¹) • V ((-z) • W f)=f
    rw [map_smul,smul_smul]
    have h:(-z⁻¹)*(-z)=1:=by field_simp
    rw [h,one_smul]
    exact congrArg (fun g:H→L[ℂ]H=>g (f:H)) hVW

theorem actual_bounded_symmetric_operator_nonreal
    (A:H→L[ℂ]H) (hSym:∀ f g:H,inner ℂ (A f) g=inner ℂ f (A g)) (w:ℂ) (hw:w.im≠0):
    Nonempty (ActualDomainResolvent ⊤ (actualFullDomainOperator A) w) := by
  let Y:=‖A‖+1
  have hY:0<Y:=by unfold Y;positivity
  have hS:∀ f g:(⊤:Submodule ℂ H),inner ℂ (actualFullDomainOperator A f) (g:H)=
      inner ℂ (f:H) (actualFullDomainOperator A g):=fun f g=>hSym f g
  rcases lt_or_gt_of_ne hw with hNeg|hPos
  · let z:ℂ:=(-Y:ℝ)*I
    have hz:z.im<0:=by simp [z,hY]
    have hNorm:‖A‖<‖z‖:=by
      rw [show z=(↑(-Y):ℂ)*I from rfl,Complex.norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonpos (neg_nonpos.mpr hY.le),neg_neg]
      unfold Y; linarith
    obtain ⟨R⟩:=actual_bounded_operator_large_resolvent A z (by intro e;rw [e,Complex.zero_im] at hz;exact lt_irrefl _ hz) hNorm
    exact actual_resolvent_same_halfplane _ _ hS z w (Or.inr ⟨hz,hNeg⟩) R
  · let z:ℂ:=(Y:ℝ)*I
    have hz:0<z.im:=by simp [z,hY]
    have hNorm:‖A‖<‖z‖:=by
      rw [show z=(↑Y:ℂ)*I from rfl,Complex.norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg hY.le]
      unfold Y; linarith
    obtain ⟨R⟩:=actual_bounded_operator_large_resolvent A z (by intro e;rw [e,Complex.zero_im] at hz;exact lt_irrefl _ hz) hNorm
    exact actual_resolvent_same_halfplane _ _ hS z w (Or.inl ⟨hz,hPos⟩) R

variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "Hh" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualBoundedHardyToeplitz (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M):Hh→L[ℂ]Hh:=
  (actualHardySpace T).orthogonalProjection.comp
    ((actualBoundedCoreMultiplier μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB).comp
      (actualHardySpace T).subtypeL)

theorem actual_bounded_Toeplitz_product_ae (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M) (f:Hh):
    actualBoundedCoreMultiplier μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB (f:L)=ᵐ[μ]
      (fun x=>(f:L) x*φ x) := by
  have he:=actual_core_multiplier_apply μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB
    (fun x=>(f:L) x) (Lp.memLp (f:L))
  rw [Lp.toLp_coeFn] at he
  rw [he]
  exact MemLp.coeFn_toLp _

theorem actual_bounded_Toeplitz_agrees_domain (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M) (f:D):
    actualBoundedHardyToeplitz T φ M hM hB f=actualHardyToeplitz T φ f := by
  change (actualHardySpace T).orthogonalProjection
    (actualBoundedCoreMultiplier μ (fun x=>φ x) (Lp.memLp φ).aestronglyMeasurable M hM hB ((f:Hh):L))=
      (actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f)
  congr 1
  apply Lp.ext
  filter_upwards [actual_bounded_Toeplitz_product_ae T φ M hM hB f,actual_Hardy_Toeplitz_product_ae T φ f,
     actual_Hardy_domain_continuous_ae T f] with x h1 h2 h3
  rw [h1,h2,h3,mul_comm]

theorem actual_bounded_Toeplitz_real_symmetry (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (f g:Hh):
    inner ℂ (actualBoundedHardyToeplitz T φ M hM hB f) g=
      inner ℂ f (actualBoundedHardyToeplitz T φ M hM hB g) := by
  unfold actualBoundedHardyToeplitz
  simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_bounded_Toeplitz_product_ae T φ M hM hB f,
    actual_bounded_Toeplitz_product_ae T φ M hM hB g,hφ] with x h1 h2 hr
  change inner ℂ _ ((g:L) x)=inner ℂ ((f:L) x) _
  rw [h1,h2,RCLike.inner_apply',RCLike.inner_apply',map_mul,hr]
  ring

theorem actual_zero_regulator_every_nonreal_resolvent (φ:L) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖φ x‖≤M)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (z:ℂ) (hz:z.im≠0):
    Nonempty (ActualDomainResolvent ⊤ (actualFullDomainOperator (actualBoundedHardyToeplitz T φ M hM hB)) z) :=
  actual_bounded_symmetric_operator_nonreal _ (actual_bounded_Toeplitz_real_symmetry T φ M hM hB hφ) z hz

#print axioms BOActual.actual_bounded_operator_large_resolvent
#print axioms BOActual.actual_bounded_symmetric_operator_nonreal
#print axioms BOActual.actual_bounded_Toeplitz_product_ae
#print axioms BOActual.actual_bounded_Toeplitz_agrees_domain
#print axioms BOActual.actual_bounded_Toeplitz_real_symmetry
#print axioms BOActual.actual_zero_regulator_every_nonreal_resolvent
end BOActual
