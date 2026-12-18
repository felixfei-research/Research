import NashExteriorMeasure
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def outsideSpin (A : Finset ℤ) (x : InfiniteSpin) : Spin (Outside A) := fun i=>x i.val

lemma outsideSpin_measurable (A : Finset ℤ) : Measurable (outsideSpin A) :=
  measurable_pi_lambda _ fun i=>measurable_pi_apply i.val

def quenchedLaw (Q : Measure Joint) [IsFiniteMeasure Q] : Kernel Disorder InfiniteSpin :=
  condDistrib Prod.snd Prod.fst Q

instance (Q : Measure Joint) [IsFiniteMeasure Q] : IsMarkovKernel (quenchedLaw Q) :=
  inferInstanceAs (IsMarkovKernel (condDistrib Prod.snd Prod.fst Q))

lemma quenchedLaw_compProd (Q : Measure Joint) [IsFiniteMeasure Q] :
    Q.map Prod.fst ⊗ₘ quenchedLaw Q = Q := by
  rw [quenchedLaw,compProd_map_condDistrib measurable_snd.aemeasurable]
  change Q.map id=Q
  exact Measure.map_id

/-- The full annealed finite-block DLR identity disintegrates to the original signed
Boltzmann weights for almost every fixed disorder, as equality of all exterior measures. -/
theorem actual_quenched_exterior_measure (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ} (hF : (F:Filter ℕ)≤atTop)
    (hD : P.map Prod.fst=(disorderLaw α β).map compactDisorder)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (hG : (P.map realJoint).map realGauge=disorderLaw α β)
    (hQ : (P.map realJoint).map Prod.fst=disorderLaw α β) :
    ∀ᵐ J ∂disorderLaw α β, ∀ (A : Finset ℤ) (s : Spin A),
      (((quenchedLaw (P.map realJoint)) J).withDensity
        (fun x=>spinBlockDensity A s (J,x))).map (outsideSpin A) =
      (((quenchedLaw (P.map realJoint)) J).withDensity
        (fun x=>kernelBlockDensity A β s (J,x))).map (outsideSpin A) := by
  let Q := P.map realJoint
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map realJoint_measurable.aemeasurable
  let κ := quenchedLaw Q
  let μ := disorderLaw α β
  have hκ : μ ⊗ₘ κ = Q := by
    change disorderLaw α β ⊗ₘ quenchedLaw Q=Q
    rw [← hQ]
    exact quenchedLaw_compProd Q
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro s
  let f (J : Disorder) (x : InfiniteSpin) := spinBlockDensity A s (J,x)
  let g (J : Disorder) (x : InfiniteSpin) := kernelBlockDensity A β s (J,x)
  have hf : Measurable (Function.uncurry f) := spinBlockDensity_measurable A s
  have hg : Measurable (Function.uncurry g) := kernelBlockDensity_measurable A β s
  have hfb (J x) : f J x≤1 := by
    change ENNReal.ofReal (atomTest s (A.restrict x)) ≤ 1
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (atomTest_bounds s (A.restrict x)).2
  have hgb (J x) : g J x≤1 := by
    change ENNReal.ofReal (infiniteBlockExpected A β (atomTest s) (J,x))≤1
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (infiniteAtom_bounds A β s (J,x)).2
  letI : IsFiniteKernel (κ.withDensity f) := Kernel.isFiniteKernel_withDensity_of_bounded κ ENNReal.one_ne_top hfb
  letI : IsFiniteKernel (κ.withDensity g) := Kernel.isFiniteKernel_withDensity_of_bounded κ ENNReal.one_ne_top hgb
  let κf := (κ.withDensity f).map (outsideSpin A)
  let κg := (κ.withDensity g).map (outsideSpin A)
  have hμ : μ ⊗ₘ κf=(Q.withDensity (spinBlockDensity A s)).map (exterior A) := by
    unfold κf
    rw [Measure.compProd_map (outsideSpin_measurable A),Measure.compProd_withDensity hf,hκ]
    rfl
  have hν : μ ⊗ₘ κg=(Q.withDensity (kernelBlockDensity A β s)).map (exterior A) := by
    unfold κg
    rw [Measure.compProd_map (outsideSpin_measurable A),Measure.compProd_withDensity hg,hκ]
    rfl
  have E : μ ⊗ₘ κf=μ ⊗ₘ κg :=
    hμ.trans ((actual_joint_exterior_measure α β ha hb hF hD h hG A s).trans hν.symm)
  filter_upwards [Kernel.ae_eq_of_compProd_eq E] with J Eq
  simpa only [κf,κg,Kernel.map_apply _ (outsideSpin_measurable A), Kernel.withDensity_apply _ hf,
    Kernel.withDensity_apply _ hg] using Eq

#print axioms actual_quenched_exterior_measure
end NishimoriCoexistence
