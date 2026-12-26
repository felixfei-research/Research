import NativeFockR121

/-! Literal real and imaginary parts of the finite complex spin
tensor as continuous real-linear maps; their squared norms add to
the actual complex squared norm, and real pairings split exactly. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {S:Type*}[Fintype S]
local instance : InnerProductSpace ℝ (EuclideanSpace ℂ S) := InnerProductSpace.rclikeToReal ℂ _

def spinReCLM : EuclideanSpace ℂ S →L[ℝ] EuclideanSpace ℝ S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:S=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s=>Complex.reCLM.comp ((EuclideanSpace.proj s : EuclideanSpace ℂ S →L[ℂ] ℂ).restrictScalars ℝ)))

def spinImCLM : EuclideanSpace ℂ S →L[ℝ] EuclideanSpace ℝ S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:S=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s=>Complex.imCLM.comp ((EuclideanSpace.proj s : EuclideanSpace ℂ S →L[ℂ] ℂ).restrictScalars ℝ)))

theorem spin_re_apply (x:EuclideanSpace ℂ S)(s:S):spinReCLM x s=(x s).re:=rfl
theorem spin_im_apply (x:EuclideanSpace ℂ S)(s:S):spinImCLM x s=(x s).im:=rfl

theorem complex_spin_norm_split (x:EuclideanSpace ℂ S):
    ‖x‖^2=‖spinReCLM x‖^2+‖spinImCLM x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [spin_re_apply,spin_im_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Complex.sq_norm]
  simpa [pow_two] using Complex.normSq_apply (x s)

theorem complex_spin_inner_split (x y:EuclideanSpace ℂ S):
    inner ℝ x y=inner ℝ (spinReCLM x) (spinReCLM y)+inner ℝ (spinImCLM x) (spinImCLM y):=by
  have hx:=complex_spin_norm_split x
  have hy:=complex_spin_norm_split y
  have hxy:=complex_spin_norm_split (x+y)
  simp only [map_add,norm_add_sq_real] at hxy
  linarith

variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev ComplexSpinTensor (ι:Type*)[Fintype ι](q:ℕ):=EuclideanSpace ℂ (ι→Fin q)

def ComplexFermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q):Prop :=
  ∀ (X:ι→PhysSpace)(t:Sector n)(s:ι→Fin q)(i j:ι),i≠j→
    F (X∘Equiv.swap i j,t) (s∘Equiv.swap i j)= -F (X,t) s

theorem real_part_fermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (h:ComplexFermionic F):SimultaneousFermionic (spinReCLM∘F) := by
  intro X t s i j hij
  simp only [Function.comp_apply,spin_re_apply]
  rw [h X t s i j hij,Complex.neg_re]

theorem imaginary_part_fermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (h:ComplexFermionic F):SimultaneousFermionic (spinImCLM∘F) := by
  intro X t s i j hij
  simp only [Function.comp_apply,spin_im_apply]
  rw [h X t s i j hij,Complex.neg_im]

variable {U:Type*}[NormedAddCommGroup U][NormedSpace ℝ U][FiniteDimensional ℝ U]

theorem spin_projection_compact {n:ℕ}(L:EuclideanSpace ℂ S→L[ℝ]EuclideanSpace ℝ S)
    (F:U×Sector n→EuclideanSpace ℂ S)(hc:HasCompactSupport F):HasCompactSupport (L∘F) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro p hp
  by_contra H
  have h:F p=0:=by by_contra h; exact H (subset_tsupport _ h)
  exact hp (by simp [h])

theorem spin_projection_bosonic {n:ℕ}(L:EuclideanSpace ℂ S→L[ℝ]EuclideanSpace ℝ S)
    (F:U×Sector n→EuclideanSpace ℂ S)(hB:∀ X,Bosonic (fun z=>F (X,z)))(X:U):
    Bosonic (fun z=>(L∘F) (X,z)) := by
  intro e z
  exact congrArg L (hB X e z)

theorem spin_projection_partial {n:ℕ}(L:EuclideanSpace ℂ S→L[ℝ]EuclideanSpace ℝ S)
    (F:U×Sector n→EuclideanSpace ℂ S)(hF:ContDiff ℝ 1 F)(X w:U)(z:Sector n):
    jointPartial (L∘F) X w z=L (jointPartial F X w z) := by
  unfold jointPartial
  rw [(L.hasFDerivAt.comp (X,z) ((hF.differentiable le_rfl _).hasFDerivAt)).fderiv]
  rfl

end NeutralFrohlichFock
