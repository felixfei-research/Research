import NashRealCylinderLimit
import NashInfiniteSpecification
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma boundaryFieldCutoff_continuous (A : Finset ℤ) (i : ℤ) (r : ℕ) :
    Continuous (fun p : Joint=>boundaryFieldCutoff A i p r) := by
  unfold boundaryFieldCutoff
  apply continuous_finset_sum _; intro j _
  apply Continuous.add
  · split
    · exact continuous_const
    · exact (((continuous_of_discreteTopology : Continuous sign).comp
        ((continuous_apply _).comp continuous_snd))).mul ((continuous_apply _).comp continuous_fst)
  · split
    · exact continuous_const
    · exact (((continuous_of_discreteTopology : Continuous sign).comp
        ((continuous_apply _).comp continuous_snd))).mul ((continuous_apply _).comp continuous_fst)

lemma infiniteInsideEnergy_continuous (A : Finset ℤ) (s : Spin A) :
    Continuous (fun J=>infiniteInsideEnergy A J s) := by
  unfold infiniteInsideEnergy
  apply continuous_finset_sum _; intro i _
  apply continuous_finset_sum _; intro j _
  split
  · exact ((continuous_apply _).mul continuous_const).mul continuous_const
  · exact continuous_const

lemma cutoffBlockExpected_continuous (A : Finset ℤ) (β : ℝ) (f : Spin A→ℝ) (r : ℕ) :
    Continuous (cutoffBlockExpected A β f r) := by
  let L (s : Spin A) (p : Joint) := β*(infiniteInsideEnergy A p.1 s+
    ∑ i : A,sign (s i)*boundaryFieldCutoff A i.val p r)
  have HL (s : Spin A) : Continuous (L s) :=
    continuous_const.mul (((infiniteInsideEnergy_continuous A s).comp continuous_fst).add
      (continuous_finset_sum _ fun (i : A) _ => continuous_const.mul (boundaryFieldCutoff_continuous A i.val r)))
  have HZ (p : Joint) : (∑ s, Real.exp (L s p)) ≠ 0 :=
    (Finset.sum_pos (fun s _=>Real.exp_pos (L s p)) Finset.univ_nonempty).ne'
  change Continuous (fun p : Joint=>(∑ s,Real.exp (L s p)*f s)/(∑ s,Real.exp (L s p)))
  exact (continuous_finset_sum _ fun s _=>(Real.continuous_exp.comp (HL s)).mul continuous_const).div
    (continuous_finset_sum _ fun s _=>Real.continuous_exp.comp (HL s)) HZ

lemma cutoffBlockExpected_finite_support (A : Finset ℤ) (β : ℝ) (f : Spin A → ℝ) (r : ℕ) :
    ∃ (S : Finset LineEdge) (B : Finset ℤ), ∀ p q : Joint,
      (∀ e∈S, p.1 e=q.1 e) → (∀ i∈B,p.2 i=q.2 i) →
      cutoffBlockExpected A β f r p=cutoffBlockExpected A β f r q := by
  classical
  let E := (Finset.univ : Finset (A×A)).filter (fun x=>x.1.val<x.2.val)
  let U := (Finset.univ : Finset (A×Fin (r+1)))
  let IL := E.attach.image (fun q=>insideEdge q.val.1 q.val.2 (Finset.mem_filter.mp (show q.val∈Finset.univ.filter (fun x : A×A=>x.1.val<x.2.val) from q.property)).2)
  let PL := U.image (fun q=>positiveRay q.1.val q.2.val)
  let NL := U.image (fun q=>negativeRay q.1.val q.2.val)
  let PS := U.image (fun q=>q.1.val+(q.2.val:ℤ)+1)
  let NS := U.image (fun q=>q.1.val-(q.2.val:ℤ)-1)
  refine ⟨(IL∪PL)∪NL, PS∪NS, ?_⟩
  intro p q hE hS
  unfold cutoffBlockExpected
  congr 1
  · funext s
    unfold infiniteInsideEnergy
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split
    · rename_i H
      have M : insideEdge i j H∈IL := by
        exact Finset.mem_image.mpr ⟨⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩,
          Finset.mem_attach _ _,rfl⟩
      rw [hE _ (Finset.mem_union_left _ (Finset.mem_union_left _ M))]
    · rfl
  · funext i
    unfold boundaryFieldCutoff
    apply Finset.sum_congr rfl; intro j hj
    let z : Fin (r+1) := ⟨j,Finset.mem_range.mp hj⟩
    have pu : positiveRay i.val j∈PL := Finset.mem_image.mpr ⟨(i,z),Finset.mem_univ _,rfl⟩
    have nu : negativeRay i.val j∈NL := Finset.mem_image.mpr ⟨(i,z),Finset.mem_univ _,rfl⟩
    have pv : i.val+(j:ℤ)+1∈PS := Finset.mem_image.mpr ⟨(i,z),Finset.mem_univ _,rfl⟩
    have nv : i.val-(j:ℤ)-1∈NS := Finset.mem_image.mpr ⟨(i,z),Finset.mem_univ _,rfl⟩
    rw [hE _ (Finset.mem_union_left _ (Finset.mem_union_right _ pu)),
      hE _ (Finset.mem_union_right _ nu), hS _ (Finset.mem_union_left _ pv), hS _ (Finset.mem_union_right _ nv)]

end NishimoriCoexistence
