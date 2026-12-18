import NashProductExtent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

abbrev Outside (A : Finset ℤ) := {i : ℤ // i∉A}
abbrev Exterior (A : Finset ℤ) := Disorder × Spin (Outside A)

def exterior (A : Finset ℤ) (p : Joint) : Exterior A := (p.1,fun i=>p.2 i.val)

lemma exterior_measurable (A : Finset ℤ) : Measurable (exterior A) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i=>(measurable_pi_apply i.val).comp measurable_snd)

def atomTest {A : Finset ℤ} (s : Spin A) (v : Spin A) : ℝ :=
  if v=s then 1 else 0

lemma atomTest_bounds {A : Finset ℤ} (s v : Spin A) : 0≤atomTest s v ∧ atomTest s v≤1 := by
  unfold atomTest
  split <;> norm_num

lemma infiniteAtom_bounds (A : Finset ℤ) (β : ℝ) (s : Spin A) (p : Joint) :
    0 ≤ infiniteBlockExpected A β (atomTest s) p ∧ infiniteBlockExpected A β (atomTest s) p≤1 := by
  have H := blockExpected_abs β (infiniteInsideEnergy A p.1) (boundaryField A p)
    (f:=atomTest s) (fun v=>by rw [abs_of_nonneg (atomTest_bounds s v).1]; exact (atomTest_bounds s v).2)
  have J : 0 ≤ infiniteBlockExpected A β (atomTest s) p := by
    unfold infiniteBlockExpected blockExpectation probGibbsMean
    exact div_nonneg (Finset.sum_nonneg fun v _=>mul_nonneg (Real.exp_nonneg _) (atomTest_bounds s v).1)
      (Finset.sum_nonneg fun v _=>Real.exp_nonneg _)
  exact ⟨J, (abs_of_nonneg J).symm.trans_le H⟩

def spinBlockDensity (A : Finset ℤ) (s : Spin A) (p : Joint) : ℝ≥0∞ :=
  ENNReal.ofReal (observedBlock A (atomTest s) p)

def kernelBlockDensity (A : Finset ℤ) (β : ℝ) (s : Spin A) (p : Joint) : ℝ≥0∞ :=
  ENNReal.ofReal (infiniteBlockExpected A β (atomTest s) p)

lemma spinBlockDensity_measurable (A : Finset ℤ) (s : Spin A) : Measurable (spinBlockDensity A s) := by
  exact (((measurable_of_finite (atomTest s)).comp
    (measurable_pi_lambda (A.restrict : InfiniteSpin→Spin A) fun _=>measurable_pi_apply _)).comp
      measurable_snd).ennreal_ofReal

lemma kernelBlockDensity_measurable (A : Finset ℤ) (β : ℝ) (s : Spin A) :
    Measurable (kernelBlockDensity A β s) :=
  (infiniteBlockExpected_measurable A β (atomTest s)).ennreal_ofReal

def outsideFiniteSet (A : Finset ℤ) (V : Finset (Outside A)) : Finset ℤ :=
  V.map ⟨Subtype.val,Subtype.val_injective⟩

lemma outsideFiniteSet_disjoint (A : Finset ℤ) (V : Finset (Outside A)) :
    Disjoint (outsideFiniteSet A V) A := by
  rw [Finset.disjoint_left]
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact y.property

def outsideFiniteEmbed (A : Finset ℤ) (V : Finset (Outside A)) (j : V) : outsideFiniteSet A V :=
  ⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩

def transportOutsideTest (A : Finset ℤ) (U : Finset LineEdge) (V : Finset (Outside A))
    (g : BoundedContinuousFunction ((U→ℝ)×(V→Bool)) ℝ) : RealBlockTest U (outsideFiniteSet A V) :=
  g.compContinuous ⟨fun p=>(p.1,fun j : V=>p.2 (outsideFiniteEmbed A V j)),
    continuous_fst.prodMk (continuous_pi fun j=>(continuous_apply (outsideFiniteEmbed A V j)).comp continuous_snd)⟩

theorem actual_joint_exterior_measure (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ} (hF : (F:Filter ℕ)≤atTop)
    (hD : P.map Prod.fst=(disorderLaw α β).map compactDisorder)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (hG : (P.map realJoint).map realGauge=disorderLaw α β)
    (A : Finset ℤ) (s : Spin A) :
    ((P.map realJoint).withDensity (spinBlockDensity A s)).map (exterior A) =
      ((P.map realJoint).withDensity (kernelBlockDensity A β s)).map (exterior A) := by
  let Q := P.map realJoint
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map realJoint_measurable.aemeasurable
  let μ := Q.withDensity (spinBlockDensity A s)
  let ν := Q.withDensity (kernelBlockDensity A β s)
  have I1 : μ≤Q := by
    rw [← withDensity_one (μ:=Q)]
    exact withDensity_mono (Eventually.of_forall fun p=>by
      simpa only [spinBlockDensity, Pi.one_apply, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (atomTest_bounds s (A.restrict p.2)).2)
  have I2 : ν≤Q := by
    rw [← withDensity_one (μ:=Q)]
    exact withDensity_mono (Eventually.of_forall fun p=>by
      simpa only [kernelBlockDensity, Pi.one_apply, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (infiniteAtom_bounds A β s p).2)
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le Q I1
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le Q I2
  apply finite_restrict_product_unique
  intro U V
  let W := restrictProduct U V ∘ exterior A
  have hW : Measurable W := (restrictProduct_measurable U V).comp (exterior_measurable A)
  rw [Measure.map_map (restrictProduct_measurable U V) (exterior_measurable A),
    Measure.map_map (restrictProduct_measurable U V) (exterior_measurable A)]
  have Iμ : IsFiniteMeasure (μ.map W) := inferInstance
  have Iν : IsFiniteMeasure (ν.map W) := inferInstance
  change μ.map W=ν.map W
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hW.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hW.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  change (∫ p,g (W p) ∂Q.withDensity (spinBlockDensity A s)) =
    ∫ p,g (W p) ∂Q.withDensity (kernelBlockDensity A β s)
  rw [integral_withDensity_eq_integral_toReal_smul (spinBlockDensity_measurable A s)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (kernelBlockDensity_measurable A β s)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  have E (p : Joint) : (spinBlockDensity A s p).toReal=observedBlock A (atomTest s) p :=
    ENNReal.toReal_ofReal (atomTest_bounds s (A.restrict p.2)).1
  simp only [E,kernelBlockDensity,smul_eq_mul,ENNReal.toReal_ofReal (infiniteAtom_bounds _ _ _ _).1]
  simp_rw [mul_comm _ (g (W _))]
  exact actual_joint_conditional_cylinders α β ha hb hF hD h hG A (outsideFiniteSet A V) U
    (transportOutsideTest A U V g) (atomTest s) (outsideFiniteSet_disjoint A V)
      zero_le_one (fun v=>by rw [abs_of_nonneg (atomTest_bounds s v).1]; exact (atomTest_bounds s v).2)

#print axioms actual_joint_exterior_measure
end NishimoriCoexistence
