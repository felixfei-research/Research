import CDBipTwoClass

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

theorem few_density_sep (hP : Fintype.card P≤1) (A : MultiMat Y) (hA : density A) :
    A∈multiSep Y := by
  classical
  let fd : Fintype (MultiIndex Y) := inferInstance
  have hSpect := spectral_convex_rank_one hA
  haveI : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hP
  apply convexHull_mono _ hSpect
  rintro B ⟨v,hv,rfl⟩
  rcases isEmpty_or_nonempty P with hE|hN
  · letI : IsEmpty P := hE
    haveI : Subsingleton (MultiIndex Y) := ⟨fun x y=>funext fun i=>isEmptyElim i⟩
    let u : (i : P)→Y i→ℂ := fun i=>isEmptyElim i
    refine ⟨u,fun i=>isEmptyElim i,?_⟩
    ext x y
    have he : y=x := Subsingleton.elim _ _
    subst y
    have hh : normSq (v x)=1 := by
      have hs : @normSum _ fd v = normSq (v x) := by
        letI : Fintype (MultiIndex Y) := fd
        exact Fintype.sum_subsingleton (fun j=>normSq (v j)) x
      exact hs.symm.trans hv
    change v x * star (v x) = tensorCoordinates24 u x * star (tensorCoordinates24 u x)
    rw [Complex.star_def,Complex.mul_conj,hh]
    simp [tensorCoordinates24]
  · letI : Nonempty P := hN
    let i₀ : P := Classical.choice hN
    letI : Unique P := uniqueOfSubsingleton i₀
    let u (i : P) (x : Y i) : ℂ := v ((Equiv.piUnique Y).symm (cast (congrArg Y (Subsingleton.elim i default)) x))
    have hu (i : P) : normSum (u i)=1 := by
      have h : i=default := Subsingleton.elim _ _
      subst i
      exact (normSum_equiv _ _ (Equiv.piUnique Y).symm v).trans hv
    refine ⟨u,hu,?_⟩
    have he (x : MultiIndex Y) : tensorCoordinates24 u x=v x := by
      unfold tensorCoordinates24
      rw [Fintype.prod_unique]
      change v ((Equiv.piUnique Y).symm (x default))=v x
      exact congrArg v ((Equiv.piUnique Y).symm_apply_apply x)
    ext x y
    change v x*star (v y)=tensorCoordinates24 u x*star (tensorCoordinates24 u y)
    rw [he,he]

theorem multiTensor_unitary (U : LocalOps Y) (hU : LocalUnitary Y U) :
    (multiTensorMatrix Y U).conjTranspose*(multiTensorMatrix Y U)=1 := by
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply]
  change (∑ z : MultiIndex Y,(star (∏ i,U i (z i) (x i)))*(∏ i,U i (z i) (y i))) = _
  simp_rw [star_prod,←Finset.prod_mul_distrib]
  have hSum := (Fintype.prod_sum (fun i z=>star (U i z (x i))*U i z (y i))).symm
  change (∑ x₁ : MultiIndex Y,∏ i,star (U i (x₁ i) (x i))*U i (x₁ i) (y i)) = _ at hSum ⊢
  rw [hSum]
  have he (i : P) : (∑ z : Y i,star (U i z (x i))*U i z (y i)) =
      (1 : Matrix (Y i) (Y i) ℂ) (x i) (y i) := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply]
      using congrArg (fun M : Matrix (Y i) (Y i) ℂ=>M (x i) (y i)) (hU i)
  simp_rw [he,Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp
  · have hn : ∃ i,x i≠y i := by
      by_contra! hu
      exact h (funext hu)
    obtain ⟨i,hi⟩ := hn
    have he' : (∏ j,if x j=y j then (1:ℂ) else 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simpa only [he',if_neg h]

#print axioms few_density_sep
#print axioms multiTensor_unitary
end CDBipartite
