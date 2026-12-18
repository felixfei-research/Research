import NashAdmissibleSpecification
import NashFiniteBlockSpecification
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def insideEdge {A : Finset ℤ} (i j : A) (h : i.val<j.val) : LineEdge :=
  ⟨(i.val,j.val),h⟩

def infiniteInsideEnergy (A : Finset ℤ) (J : Disorder) (s : Spin A) : ℝ :=
  ∑ i : A, ∑ j : A, if h : i.val<j.val then J (insideEdge i j h)*sign (s i)*sign (s j) else 0

lemma boundaryField_measurable (A : Finset ℤ) (i : A) : Measurable (fun p=>boundaryField A p i) :=
  (StronglyMeasurable.limUnder (fun n=> (boundaryField_measurable_cutoff A i.val n).stronglyMeasurable)).measurable

def infiniteBlockExpected (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) (p : Joint) : ℝ :=
  blockExpectation β (infiniteInsideEnergy A p.1) (boundaryField A p) f

def cutoffBlockExpected (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) (n : ℕ) (p : Joint) : ℝ :=
  blockExpectation β (infiniteInsideEnergy A p.1) (fun i=>boundaryFieldCutoff A i.val p n) f

lemma blockExpectation_measurable {X : Type*} [MeasurableSpace X] {A : Finset ℤ} (β : ℝ)
    (inside : X→Spin A→ℝ) (h : ∀ s,Measurable (fun x=>inside x s))
    (field : X→A→ℝ) (q : ∀ i,Measurable (fun x=>field x i)) (f : Spin A→ℝ) :
    Measurable (fun x=>blockExpectation β (inside x) (field x) f) := by
  have H (s : Spin A) : Measurable (fun x=>Real.exp (β*(inside x s+∑ i : A,sign (s i)*field x i))) :=
    ((h s).add (Finset.measurable_sum _ fun i _=>(q i).const_mul _)).const_mul β |>.exp
  exact (Finset.measurable_sum _ fun s _=>(H s).mul_const (f s)).div (Finset.measurable_sum _ fun s _=>H s)

lemma infiniteInsideEnergy_measurable (A : Finset ℤ) (s : Spin A) :
    Measurable (fun J=>infiniteInsideEnergy A J s) := by
  apply Finset.measurable_sum _; intro i _
  apply Finset.measurable_sum _; intro j _
  split
  · exact ((measurable_pi_apply _).mul_const _).mul_const _
  · exact measurable_const

lemma infiniteBlockExpected_measurable (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) :
    Measurable (infiniteBlockExpected A β f) :=
  blockExpectation_measurable β _ (fun s=>(infiniteInsideEnergy_measurable A s).comp measurable_fst)
    _ (boundaryField_measurable A) f

lemma cutoffBlockExpected_measurable (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) (n : ℕ) :
    Measurable (cutoffBlockExpected A β f n) :=
  blockExpectation_measurable β _ (fun s=>(infiniteInsideEnergy_measurable A s).comp measurable_fst)
    _ (fun i=>boundaryField_measurable_cutoff A i.val n) f

lemma infiniteBlockExpected_exterior_only (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) {p q : Joint}
    (hJ : p.1=q.1) (hspin : ∀ j∉A,p.2 j=q.2 j) :
    infiniteBlockExpected A β f p=infiniteBlockExpected A β f q := by
  unfold infiniteBlockExpected
  rw [hJ,show boundaryField A p=boundaryField A q from
     funext fun i=>boundaryField_exterior_only A i hJ hspin]

lemma blockExpected_abs {A : Finset ℤ} (β : ℝ) (a : Spin A→ℝ) (h : A→ℝ)
    {f : Spin A→ℝ} {C : ℝ} (hf : ∀ s, |f s|≤C) :
    |blockExpectation β a h f|≤C :=
  probGibbsMean_abs hf

lemma actual_boundary_expected_tendsto_ae {P : Measure Joint} (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (hG : P.map realGauge=disorderLaw α β) (A : Finset ℤ) (f : Spin A→ℝ) :
    ∀ᵐ p ∂P,Tendsto (fun n=>cutoffBlockExpected A β f n p) atTop (𝓝 (infiniteBlockExpected A β f p)) := by
  obtain ⟨C,_,hC⟩ := Finset.exists_max_image (Finset.univ : Finset (Spin A)) (fun s=>|f s|) Finset.univ_nonempty
  have hnorm (s : Spin A) : |f s|≤|f C| := hC s (Finset.mem_univ s)
  filter_upwards [real_actual_boundary_field_ae α β ha hG A] with p hp
  have H (i : A) : Tendsto (fun n=>|boundaryFieldCutoff A i.val p n-boundaryField A p i|)
    atTop (𝓝 0) := by simpa using ((hp i).sub_const (boundaryField A p i)).abs
  have HT : Tendsto (fun n=>2*β * |f C| *∑ i : A, |boundaryFieldCutoff A i.val p n-boundaryField A p i|)
    atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun i (_ : i∈Finset.univ)=>H i)).const_mul (2*β*|f C|)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ HT
  intro n
  rw [Real.norm_eq_abs]
  exact actual_finite_field_lipschitz hb (abs_nonneg _) _ f hnorm _ _

lemma actual_boundary_expected_weak {P : Measure Joint} [IsProbabilityMeasure P]
    (α β : ℝ) (ha : 1<α) (hb : 0≤β)
    (hG : P.map realGauge=disorderLaw α β) (A : Finset ℤ) (f : Spin A→ℝ)
    {g : Joint→ℝ} (hg : Measurable g) {D C : ℝ}
    (hD : ∀ p, |g p|≤D) (hD0 : 0≤D) (hC : ∀ s, |f s|≤C) :
    Tendsto (fun n=>∫ p,g p*cutoffBlockExpected A β f n p ∂P)
      atTop (𝓝 (∫ p,g p*infiniteBlockExpected A β f p ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _=>D*C)
    (fun n=>(hg.mul (cutoffBlockExpected_measurable A β f n)).aestronglyMeasurable) (integrable_const _)
    (fun n=>Eventually.of_forall fun p=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hD p) (blockExpected_abs _ _ _ hC) (abs_nonneg _) hD0)
  exact (actual_boundary_expected_tendsto_ae α β ha hb hG A f).mono fun p H=>H.const_mul (g p)

#print axioms actual_boundary_expected_weak
end NishimoriCoexistence
