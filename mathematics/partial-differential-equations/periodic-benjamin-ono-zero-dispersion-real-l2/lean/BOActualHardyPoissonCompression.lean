import BOActualBlaschkeCommutatorBoundary

/-! Physical operator Eq. (4), not just a pointwise calculation:
the genuine Blaschke isometry preserves the weighted domain;
the actual orthogonal compression of D is D+T_{P_a}, and the
unbounded-symbol L² Toeplitz compression is exactly invariant. -/
set_option maxHeartbeats 4400000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualHardyPoissonContinuous (a:ℂ) (ha:‖a‖<1):C(X,ℂ) where
  toFun x:=(actualPoissonBoundary a (fourier 1 x):ℂ)
  continuous_toFun:=by
    apply Complex.continuous_ofReal.comp
    unfold actualPoissonBoundary
    apply continuous_const.div (((continuous_const.sub (continuous_const.mul (fourier 1).continuous)).norm).pow 2)
    intro x
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (actual_blaschke_boundary_denominator_ne a (fourier 1 x) ha (actual_fourier_character_norm T 1 x)))

def actualHardyPoissonSymbol (a:ℂ) (ha:‖a‖<1):L:=
  ContinuousMap.toLp 2 μ ℂ (actualHardyPoissonContinuous T a ha)

theorem actual_hardy_poisson_symbol_ae (a:ℂ) (ha:‖a‖<1):
    actualHardyPoissonSymbol T a ha=ᵐ[μ](fun x=>(actualPoissonBoundary a (fourier 1 x):ℂ)) :=
  ContinuousMap.coeFn_toLp (𝕜:=ℂ) μ (actualHardyPoissonContinuous T a ha) (p:=2)

theorem actual_hardy_poisson_symbol_bounded (a:ℂ) (ha:‖a‖<1):
    ∀ᵐ x∂μ,‖actualHardyPoissonSymbol T a ha x‖≤‖actualHardyPoissonContinuous T a ha‖:=by
  filter_upwards [actual_hardy_poisson_symbol_ae T a ha] with x hx
  rw [hx]
  exact ContinuousMap.norm_coe_le_norm (actualHardyPoissonContinuous T a ha) x

theorem actual_hardy_circle_blaschke_adjoint_left_inverse (a:ℂ) (ha:‖a‖<1) (f:H):
    (actualHardyCircleBlaschke T a).adjoint (actualHardyCircleBlaschke T a f)=f :=
  actual_blaschke_adjoint_left_inverse (actualHardyShift T) (conj a) (actual_hardy_shift_isometry T)
    (by simpa using ha) f

theorem actual_hardy_circle_blaschke_unit_boundary (a:ℂ) (ha:‖a‖<1) (x:X):
    conj (actualBlaschkeValue a (fourier 1 x))*actualBlaschkeValue a (fourier 1 x)=1 := by
  rw [Complex.conj_mul',actual_blaschke_boundary_norm a (fourier 1 x) ha (actual_fourier_character_norm T 1 x)]
  norm_num

theorem actual_hardy_blaschke_comm_compression_poisson (a:ℂ) (ha:‖a‖<1) (f:D):
    (actualHardyCircleBlaschke T a).adjoint (actualHardyCircleBlaschkeComm T a f)=
      actualHardyToeplitz T (actualHardyPoissonSymbol T a ha) f := by
  let B:=actualHardyCircleBlaschke T a
  let E:=actualHardyCircleBlaschkeComm T a
  let φ:=actualHardyPoissonSymbol T a ha
  apply actual_hardy_coeff_ext T
  intro n
  let g:=actualHardyBasis T n
  change inner ℂ g (B.adjoint (E f))=inner ℂ g (actualHardyToeplitz T φ f)
  rw [B.adjoint_inner_right]
  change inner ℂ ((B g):L) ((E f):L)=
    inner ℂ g ((actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f))
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_circle_blaschke_multiplier_ae T a ha g,
    actual_hardy_circle_blaschke_comm_ae T a ha f,actual_Hardy_Toeplitz_product_ae T φ f,
    actual_Hardy_domain_continuous_ae T f,actual_hardy_poisson_symbol_ae T a ha] with x hg hf hp hrep hP
  change inner ℂ ((B g:L) x) ((E f:L) x)=inner ℂ ((g:L) x) (actualHardyToeplitzProduct T φ f x)
  rw [hg,hf,hp,hrep,hP,RCLike.inner_apply',RCLike.inner_apply',map_mul]
  calc
    _=conj (actualBlaschkeValue a (fourier 1 x))*fourier 1 x*actualBlaschkeDerivative a (fourier 1 x)*
        (conj ((g:L) x)*((f:H):L) x):=by ring
    _=_:=by rw [actual_blaschke_poisson_boundary_identity a (fourier 1 x) ha (actual_fourier_character_norm T 1 x)];ring

theorem actual_hardy_blaschke_derivative_compression (a:ℂ) (ha:‖a‖<1) (f:D):
    ∃ hB:actualHardyCircleBlaschke T a f∈D,
      (actualHardyCircleBlaschke T a).adjoint (actualHardyDerivative T ⟨actualHardyCircleBlaschke T a f,hB⟩)=
        actualHardyDerivative T f+actualHardyToeplitz T (actualHardyPoissonSymbol T a ha) f := by
  obtain ⟨hB,hEq⟩:=actual_hardy_circle_blaschke_comm_graph T a ha f
  refine ⟨hB,?_⟩
  rw [hEq,map_add,actual_hardy_circle_blaschke_adjoint_left_inverse T a ha,
    actual_hardy_blaschke_comm_compression_poisson T a ha f]

theorem actual_hardy_blaschke_toeplitz_compression (a:ℂ) (ha:‖a‖<1) (φ:L) (f:D)
    (hB:actualHardyCircleBlaschke T a f∈D):
    (actualHardyCircleBlaschke T a).adjoint (actualHardyToeplitz T φ ⟨actualHardyCircleBlaschke T a f,hB⟩)=
      actualHardyToeplitz T φ f := by
  let B:=actualHardyCircleBlaschke T a
  let bf:D:=⟨B f,hB⟩
  apply actual_hardy_coeff_ext T
  intro n
  let g:=actualHardyBasis T n
  change inner ℂ g (B.adjoint (actualHardyToeplitz T φ bf))=inner ℂ g (actualHardyToeplitz T φ f)
  rw [B.adjoint_inner_right]
  change inner ℂ (B g) ((actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ bf))=
    inner ℂ g ((actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f))
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,Submodule.inner_orthogonalProjection_eq_of_mem_left,
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_circle_blaschke_multiplier_ae T a ha g,
    actual_circle_blaschke_multiplier_ae T a ha f,actual_Hardy_Toeplitz_product_ae T φ bf,
    actual_Hardy_Toeplitz_product_ae T φ f,actual_Hardy_domain_continuous_ae T bf,
    actual_Hardy_domain_continuous_ae T f] with x hg hb hf1 hf2 hrep1 hrep2
  change inner ℂ ((B g:L) x) (actualHardyToeplitzProduct T φ bf x)=
    inner ℂ ((g:L) x) (actualHardyToeplitzProduct T φ f x)
  rw [hg,hf1,hf2,hrep1,hrep2]
  change inner ℂ _ (φ x*(B f:L) x)=_
  rw [hb,RCLike.inner_apply',RCLike.inner_apply',map_mul]
  calc
    _=(conj (actualBlaschkeValue a (fourier 1 x))*actualBlaschkeValue a (fourier 1 x))*
        (conj ((g:L) x)*(φ x*((f:H):L) x)):=by ring
    _=_:=by rw [actual_hardy_circle_blaschke_unit_boundary T a ha x,one_mul]

#print axioms BOActual.actualHardyPoissonContinuous
#print axioms BOActual.actual_hardy_poisson_symbol_ae
#print axioms BOActual.actual_hardy_poisson_symbol_bounded
#print axioms BOActual.actual_hardy_circle_blaschke_adjoint_left_inverse
#print axioms BOActual.actual_hardy_circle_blaschke_unit_boundary
#print axioms BOActual.actual_hardy_blaschke_comm_compression_poisson
#print axioms BOActual.actual_hardy_blaschke_derivative_compression
#print axioms BOActual.actual_hardy_blaschke_toeplitz_compression
end BOActual
