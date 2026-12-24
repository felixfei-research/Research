import IwaniecActualPeriodicTestFields

/-! Geometric translations preserve the actual distributional weak gauge and
pointwise-radius constraint of manuscript §2. The Hilbert projection
minimizer therefore obeys the exact translation contraction in the
original proof, with no abstract translation invariance premise. -/
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem actualTorusShift_inner (y : ActualTorus d) (f g : H2 μ E) :
    ⟪f,actualTorusShift y g⟫=⟪actualTorusShift (-y) f,g⟫ := by
  rw [←actualTorusShift_inverse]
  exact ((actualTorusShift y).symm.inner_map_eq_flip f g).symm

theorem actualPeriodicKernel_iff (A : d→E→L[ℝ]U) (v : H2 μ U) :
    v∈weakExteriorKernel μ (actualWeakTestAdjoint A) ↔
      ∀ φ : ActualTorusC1Test d E,⟪actualWeakTestAdjoint A φ,v⟫=0 := by
  change weakExteriorTestMap μ (actualWeakTestAdjoint A) v=0 ↔ _
  constructor
  · intro h φ; exact congrFun h φ
  · intro h; funext φ; exact h φ

theorem actualPeriodicKernel_shift (A : d→E→L[ℝ]U) (y : ActualTorus d) (v : H2 μ U)
    (hv : v∈weakExteriorKernel μ (actualWeakTestAdjoint A)) :
    actualTorusShift y v∈weakExteriorKernel μ (actualWeakTestAdjoint A) := by
  rw [actualPeriodicKernel_iff] at hv ⊢
  intro φ
  rw [actualTorusShift_inner,actualWeakTestAdjoint_translated]
  exact hv (actualTranslatedTest (-y) φ)

theorem actualPeriodicGauge_shift (A : d→E→L[ℝ]U) (y : ActualTorus d) (v : H2 μ U)
    (hv : weakGaugePi μ (actualWeakTestAdjoint A) v=v) :
    weakGaugePi μ (actualWeakTestAdjoint A) (actualTorusShift y v)=actualTorusShift y v := by
  have hv' := weakGaugePi_mem μ (actualWeakTestAdjoint A) v
  rw [hv] at hv'
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal] at hv' ⊢
  intro u hu
  rw [actualTorusShift_inner]
  exact hv' _ (actualPeriodicKernel_shift A (-y) u hu)

def actualConstantL2 (a : E) : H2 μ E :=
  torusContinuousL2 (ContinuousMap.const _ a)

theorem actualConstantL2_shift (a : E) (y : ActualTorus d) :
    actualTorusShift y (actualConstantL2 (d:=d) a)=actualConstantL2 a := by
  unfold actualConstantL2
  rw [actualTorusShift_continuousL2]
  congr 1

def actualPeriodicConstraint (A : d→E→L[ℝ]U) (a : E) (R : ℝ) : Set (H2 μ U) :=
  weakRadiusConstraint μ (actualWeakTestAdjoint A) actualWeakTestValue (actualConstantL2 a) R

theorem actualPeriodicConstraint_shift (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (y : ActualTorus d) (v : H2 μ U) (hv : v∈actualPeriodicConstraint A a R) :
    actualTorusShift y v∈actualPeriodicConstraint A a R := by
  obtain ⟨hf,z,hz,hzEq⟩ := hv
  refine ⟨actualPeriodicGauge_shift A y v hf,actualTorusShift y z,actualTorusShift_radius y R z hz,?_⟩
  intro φ
  rw [actualTorusShift_inner,actualWeakTestValue_translated,actualTorusShift_inner,
    actualWeakTestAdjoint_translated,hzEq]
  have ha := actualTorusShift_inner y (actualWeakTestValue φ) (actualConstantL2 a)
  rw [actualConstantL2_shift,actualWeakTestValue_translated] at ha
  rw [←ha]

theorem actualPeriodicVariational_shift (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (y : ActualTorus d) (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hvar : ∀ v∈actualPeriodicConstraint A a R,⟪η-ζ,v-ζ⟫≤0) :
    ∀ v∈actualPeriodicConstraint A a R,
      ⟪actualTorusShift y η-actualTorusShift y ζ,v-actualTorusShift y ζ⟫≤0 := by
  intro v hv
  have hv' := actualPeriodicConstraint_shift A a R (-y) v hv
  have hh := hvar _ hv'
  rw [←map_sub,LinearIsometryEquiv.inner_map_eq_flip,map_sub,actualTorusShift_inverse,
    LinearIsometryEquiv.symm_apply_apply] 
  exact hh

theorem literal_periodic_minimizer_translation_contraction (A : d→E→L[ℝ]U)
    (a : E) (R : ℝ) (y : ActualTorus d) (η ζ : H2 μ U)
    (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖) :
    ‖actualTorusShift y ζ-ζ‖≤‖actualTorusShift y η-η‖ := by
  have hC : Convex ℝ (actualPeriodicConstraint (d:=d) A a R) :=
    literal_convex_weak_constraint _ _ _ _ _
  have hz := actualPeriodicConstraint_shift A a R y ζ hζ
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hC hζ).mp hmin
  have hnew := (norm_eq_iInf_iff_real_inner_le_zero hC hz).mpr
    (actualPeriodicVariational_shift A a R y η ζ hζ hvar)
  exact literal_minimizers_contractive μ (actualWeakTestAdjoint A) actualWeakTestValue
    (actualConstantL2 a) R (actualTorusShift y η) η (actualTorusShift y ζ) ζ hz hζ hnew hmin

#print axioms IwaniecMartin.actualPeriodicKernel_shift
#print axioms IwaniecMartin.actualPeriodicGauge_shift
#print axioms IwaniecMartin.actualConstantL2_shift
#print axioms IwaniecMartin.actualPeriodicConstraint_shift
#print axioms IwaniecMartin.actualPeriodicVariational_shift
#print axioms IwaniecMartin.literal_periodic_minimizer_translation_contraction
end IwaniecMartin

