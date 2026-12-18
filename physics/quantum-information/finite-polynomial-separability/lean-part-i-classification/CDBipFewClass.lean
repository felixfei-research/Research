import CDBipFewSites

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

theorem few_cone_psd (hP : Fintype.card P≤1) (A : MultiMat Y) :
    A∈coneOfMultiSep Y ↔ A.PosSemidef := by
  constructor
  · rintro ⟨t,ht,B,hB,rfl⟩
    exact (multiSep_density Y hB).1.smul ht
  · intro hA
    by_cases h0 : A=0
    · obtain ⟨B,hB⟩ := multiUnitProducts_nonempty Y
      subst A
      exact ⟨0,le_rfl,B,subset_convexHull ℝ _ hB,by simp⟩
    let d := A.trace.re
    obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp hA.trace_nonneg
    have ht : (d:ℂ)=A.trace := by
      apply Complex.ext
      · rfl
      · exact hi
    have hd : 0<d := by
      apply lt_of_le_of_ne hn
      intro he
      apply h0
      apply hA.trace_eq_zero_iff.mp
      rw [←ht]
      change (A.trace.re:ℂ)=0
      rw [←he,Complex.ofReal_zero]
    let B := d⁻¹ • A
    have hB : density B := by
      refine ⟨hA.smul (inv_nonneg.mpr hd.le),?_⟩
      rw [show B=d⁻¹ • A by rfl,Matrix.trace_smul,←ht,Complex.real_smul,Complex.ofReal_inv,
        inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
    exact ⟨d,hd.le,B,few_density_sep Y hP B hB,by simp [B,smul_smul,hd.ne']⟩

def multiPSDTest (j : ℕ) : MultiPoly Y :=
  MvPolynomial.rename (coordsToMulti id) (psdTest j)

theorem multiPSDTest_eval (j : ℕ) (A : MultiMat Y) :
    MvPolynomial.eval (multiEntryCoord24 A) (multiPSDTest Y j) =
      MvPolynomial.eval (coords A) (psdTest j) :=
  eval_coordsToMulti id A (psdTest j)

theorem few_cone_tests (hP : Fintype.card P≤1) :
    HasMultiHomogeneousInvariantTests Y := by
  classical
  let S : Finset (MultiPoly Y) := (Finset.range (Fintype.card (MultiIndex Y))).image (multiPSDTest Y)
  refine ⟨S,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hj' := Finset.mem_range.mp hj
    have hm : (psdTest j : MvPolynomial (MatrixCoord (MultiIndex Y)) ℝ).IsHomogeneous
        (Fintype.card (MultiIndex Y)-j) :=
      psdTest_homogeneous j _ (by omega)
    refine ⟨⟨_,hm.rename_isHomogeneous⟩,?_⟩
    intro U hU A
    rw [multiPSDTest_eval,multiPSDTest_eval]
    exact psdTest_conj_invariant A _ (multiTensor_unitary Y U hU) j
  · intro A hA
    rw [few_cone_psd Y hP,hermitian_psd_charpoly_criterion A hA]
    constructor
    · intro h p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      rw [multiPSDTest_eval,eval_psdTest]
      exact h j (Finset.mem_range.mp hj)
    · intro h j hj
      rw [←eval_psdTest,←multiPSDTest_eval Y]
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

#print axioms few_cone_tests
end CDBipartite
