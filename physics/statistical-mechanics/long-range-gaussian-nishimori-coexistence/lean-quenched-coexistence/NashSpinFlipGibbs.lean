import NashPhaseConditioning
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def signedAdmissible (J : Disorder) (x : InfiniteSpin) : Prop :=
  ∀ i : ℤ, ∃ c : ℝ, Tendsto (spinExteriorCutoff i (J,x)) atTop (𝓝 c)

lemma spinExteriorCutoff_flip (J : Disorder) (x : InfiniteSpin) (i : ℤ) (r : ℕ) :
    spinExteriorCutoff i (J,spinFlip x) r = -spinExteriorCutoff i (J,x) r := by
  unfold spinExteriorCutoff spinFlip
  simp only [sign_flip,neg_mul,← neg_add,Finset.sum_neg_distrib]

lemma boundaryFieldCutoff_flip (J : Disorder) (x : InfiniteSpin) (A : Finset ℤ) (i : ℤ) (r : ℕ) :
    boundaryFieldCutoff A i (J,spinFlip x) r = -boundaryFieldCutoff A i (J,x) r := by
  unfold boundaryFieldCutoff
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold spinFlip
  split_ifs <;> (try simp only [sign_flip,neg_mul,add_zero,zero_add,neg_zero,neg_add]) <;> ring

lemma signedAdmissible_flip {J : Disorder} {x : InfiniteSpin} (hx : signedAdmissible J x) :
    signedAdmissible J (spinFlip x) := by
  intro i
  obtain ⟨c,hc⟩ := hx i
  refine ⟨-c,?_⟩
  change Tendsto (fun r=>spinExteriorCutoff i (J,spinFlip x) r) atTop _
  simp_rw [spinExteriorCutoff_flip]
  exact hc.neg

lemma boundaryField_flip {J : Disorder} {x : InfiniteSpin} (hx : signedAdmissible J x)
    (A : Finset ℤ) (i : A) :
    boundaryField A (J,spinFlip x) i = -boundaryField A (J,x) i := by
  obtain ⟨c,hc⟩ := hx i.val
  have H := boundaryField_tendsto_of_spinExterior (A:=A) hc
  have K : Tendsto (boundaryFieldCutoff A i.val (J,spinFlip x)) atTop
      (𝓝 (-(c-finiteDeletion A i.val (J,x)))) := by
    change Tendsto (fun r=>boundaryFieldCutoff A i.val (J,spinFlip x) r) atTop _
    simp_rw [boundaryFieldCutoff_flip]
    exact H.neg
  change limUnder atTop _ = -limUnder atTop _
  rw [K.limUnder_eq,H.limUnder_eq]

def blockFlip (A : Finset ℤ) : Spin A ≃ Spin A where
  toFun s := fun i=> !(s i)
  invFun s := fun i=> !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

lemma infiniteInsideEnergy_flip (A : Finset ℤ) (J : Disorder) (s : Spin A) :
    infiniteInsideEnergy A J (blockFlip A s)=infiniteInsideEnergy A J s := by
  unfold infiniteInsideEnergy
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  split
  · simp only [blockFlip,Equiv.coe_fn_mk,sign_flip,mul_neg,neg_mul,neg_neg]
  · rfl

set_option maxHeartbeats 450000 in
lemma kernelBlockDensity_flip {J : Disorder} {x : InfiniteSpin} (hx : signedAdmissible J x)
    (A : Finset ℤ) (β : ℝ) (s : Spin A) :
    kernelBlockDensity A β s (J,spinFlip x)=kernelBlockDensity A β (blockFlip A s) (J,x) := by
  let e := blockFlip A
  let U (z : Spin A) := β*(infiniteInsideEnergy A J z+
      ∑ i : A,sign (z i)*boundaryField A (J,spinFlip x) i)
  let V (z : Spin A) := β*(infiniteInsideEnergy A J z+
      ∑ i : A,sign (z i)*boundaryField A (J,x) i)
  have H (z : Spin A) : U (e z)=V z := by
    unfold U V
    rw [show infiniteInsideEnergy A J (e z)=_ from infiniteInsideEnergy_flip A J z]
    simp only [e,boundaryField_flip hx,blockFlip,Equiv.coe_fn_mk,sign_flip,neg_mul_neg]
  have F (z : Spin A) : atomTest s (e z)=atomTest (e s) z := by
    have H' : e z=s ↔ z=e s := by
      constructor
      · intro t
        apply e.injective
        rw [t]
        exact (e.apply_symm_apply s).symm
      · intro t
        rw [t]
        exact e.apply_symm_apply s
    simp only [atomTest,H']
  change ENNReal.ofReal (probGibbsMean U (atomTest s)) =
    ENNReal.ofReal (probGibbsMean V (atomTest (e s)))
  have N : (∑ z, Real.exp (U z)*atomTest s z) = ∑ z, Real.exp (V z)*atomTest (e s) z := by
    symm
    apply Fintype.sum_equiv e
    intro z
    rw [H,F]
  have Den : (∑ z,Real.exp (U z)) = ∑ z,Real.exp (V z) := by
    symm
    apply Fintype.sum_equiv e
    intro z
    rw [H]
  rw [probGibbsMean,probGibbsMean,N,Den]

lemma spinBlockDensity_flip (J : Disorder) (x : InfiniteSpin) (A : Finset ℤ) (s : Spin A) :
    spinBlockDensity A s (J,spinFlip x)=spinBlockDensity A (blockFlip A s) (J,x) := by
  let e := blockFlip A
  have H' : e (A.restrict x) = s ↔ A.restrict x=e s := by
    constructor
    · intro H
      apply e.injective
      rw [H]
      exact (e.apply_symm_apply s).symm
    · intro H
      rw [H]
      exact e.apply_symm_apply s
  change ENNReal.ofReal (if e (A.restrict x)=s then 1 else 0) =
    ENNReal.ofReal (if A.restrict x=e s then 1 else 0)
  simp only [H']

private lemma map_withDensity_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) {T : X→Y} (hT : Measurable T) {d : Y→ℝ≥0∞} (hd : Measurable d) :
    (ρ.map T).withDensity d=(ρ.withDensity (d ∘ T)).map T := by
  ext A hA
  rw [withDensity_apply _ hA,Measure.map_apply hT hA,withDensity_apply _ (hT hA),
    Measure.restrict_map hT hA,lintegral_map hd hT]
  rfl

lemma GibbsSigned_flip {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin}
    (h : GibbsSigned β J ρ) (hA : ∀ᵐ x ∂ρ,signedAdmissible J x) :
    GibbsSigned β J (ρ.map spinFlip) := by
  intro A s
  let e := blockFlip A
  let F : Spin (Outside A)→Spin (Outside A) := fun v i=> !(v i)
  have hF : Measurable F := measurable_pi_lambda _ fun i=>(measurable_of_finite Bool.not).comp (measurable_pi_apply i)
  have hm1 : Measurable (fun x=>spinBlockDensity A s (J,x)) :=
    (spinBlockDensity_measurable A s).comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun x=>kernelBlockDensity A β s (J,x)) :=
    (kernelBlockDensity_measurable A β s).comp (measurable_const.prodMk measurable_id)
  rw [map_withDensity_pullback ρ spinFlip_measurable hm1,map_withDensity_pullback ρ spinFlip_measurable hm2]
  have E1 : ((fun x=>spinBlockDensity A s (J,x)) ∘ spinFlip) =
      (fun x=>spinBlockDensity A (e s) (J,x)) := funext fun x=>spinBlockDensity_flip J x A s
  have E2 : ((fun x=>kernelBlockDensity A β s (J,x)) ∘ spinFlip) =ᵐ[ρ]
      (fun x=>kernelBlockDensity A β (e s) (J,x)) :=
    hA.mono fun x hx=>kernelBlockDensity_flip hx A β s
  rw [E1,withDensity_congr_ae E2]
  have C : outsideSpin A ∘ spinFlip = F ∘ outsideSpin A := rfl
  rw [Measure.map_map (outsideSpin_measurable A) spinFlip_measurable,
      Measure.map_map (outsideSpin_measurable A) spinFlip_measurable,C,
      ← Measure.map_map hF (outsideSpin_measurable A),← Measure.map_map hF (outsideSpin_measurable A),
      h A (e s)]

#print axioms GibbsSigned_flip
end NishimoriCoexistence
