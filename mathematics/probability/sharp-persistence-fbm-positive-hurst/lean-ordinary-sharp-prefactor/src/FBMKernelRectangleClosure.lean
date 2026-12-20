import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
Density of finite linear combinations of actual product-measure
rectangle kernels in L². For the fBM state product this applies to the
full two heads and both countable fast lists; no finite-dimensional
cutoff or further separability assumption on the stationary law.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]

theorem product_integrable_ae_zero_of_zero_rectangle_integrals {q : X × Y → ℝ}
    (hq : Integrable q (m.prod n))
    (hRect : ∀ A B, MeasurableSet A → MeasurableSet B →
      (∫ z in A ×ˢ B, q z ∂m.prod n) = 0) :
    q =ᵐ[m.prod n] 0 := by
  have hUniv : ∫ z, q z ∂m.prod n = 0 := by
    simpa only [Set.univ_prod_univ,Measure.restrict_univ] using
      hRect (Set.univ : Set X) (Set.univ : Set Y) MeasurableSet.univ MeasurableSet.univ
  have hAll (S : Set (X × Y)) (hS : MeasurableSet S) :
      (∫ z in S, q z ∂m.prod n) = 0 := by
    induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic S hS =>
      obtain ⟨A,hA,B,hB,rfl⟩ := hS
      exact hRect A B hA hB
    | compl S hS ih =>
      rw [setIntegral_compl hS hq,hUniv,ih,sub_zero]
    | iUnion S hDis hMeas ih =>
      rw [integral_iUnion hMeas hDis hq.integrableOn]
      simp_rw [ih,tsum_zero]
  exact hq.ae_eq_zero_of_forall_setIntegral_eq_zero (fun S hS _ ↦ hAll S hS)

def rectangleKernel {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Lp ℝ 2 (m.prod n) :=
  indicatorConstLp 2 (hA.prod hB) (measure_ne_top (m.prod n) _) 1

theorem rectangleKernel_inner {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (q : Lp ℝ 2 (m.prod n)) :
    ⟪rectangleKernel m n hA hB,q⟫_ℝ = ∫ z in A ×ˢ B, q z ∂m.prod n := by
  rw [L2.inner_def,← integral_indicator (hA.prod hB)]
  apply integral_congr_ae
  have hI : ((rectangleKernel m n hA hB : Lp ℝ 2 (m.prod n)) : X × Y → ℝ) =ᵐ[m.prod n]
      (A ×ˢ B).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  filter_upwards [hI] with z hz
  rw [hz]
  by_cases he : z ∈ A ×ˢ B <;> simp [he]

def rectangleKernelGenerators : Set (Lp ℝ 2 (m.prod n)) :=
  {q | ∃ (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B),
    q = rectangleKernel m n hA hB}

def rectangleKernelSpan : Submodule ℝ (Lp ℝ 2 (m.prod n)) :=
  Submodule.span ℝ (rectangleKernelGenerators m n)

theorem rectangleKernelSpan_dense :
    (rectangleKernelSpan m n).topologicalClosure = ⊤ := by
  let V := rectangleKernelSpan m n
  have hV : Vᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro q hq
    have hI : Integrable q (m.prod n) := (Lp.memLp q).integrable (by norm_num)
    have hZero : (q : X × Y → ℝ) =ᵐ[m.prod n] 0 := by
      apply product_integrable_ae_zero_of_zero_rectangle_integrals m n hI
      intro A B hA hB
      have hGen : rectangleKernel m n hA hB ∈ rectangleKernelGenerators m n :=
        ⟨A,B,hA,hB,rfl⟩
      exact (rectangleKernel_inner m n hA hB q).symm.trans
        ((V.mem_orthogonal q).mp hq _ (Submodule.subset_span hGen))
    apply (Submodule.mem_bot ℝ).mpr
    apply Lp.ext
    exact hZero.trans (Lp.coeFn_zero ℝ 2 (m.prod n)).symm
  change V.topologicalClosure = ⊤
  rw [← Submodule.orthogonal_orthogonal_eq_closure,hV,Submodule.bot_orthogonal_eq_top]

#print axioms rectangleKernelSpan_dense

end PositiveHurstFBM
