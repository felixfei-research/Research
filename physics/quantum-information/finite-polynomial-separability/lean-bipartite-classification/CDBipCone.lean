import CDBipTraceClassification

open Set Matrix Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

def sepCone (r s : ℕ) : Set (Matrix (PairIdx r s) (PairIdx r s) ℂ) :=
  {A | ∃ d : ℝ, 0≤d ∧ ∃ B∈sep r s, A=d • B}

theorem pureProduct_nonempty (r s : ℕ) : (pureProducts r s).Nonempty := by
  classical
  let a : Fin (r+1)→ℂ := Pi.single 0 1
  let b : Fin (s+1)→ℂ := Pi.single 0 1
  exact ⟨outer (fun ij : PairIdx r s=>a ij.1*b ij.2),a,b,
    by simp [normSum,a,Pi.single_apply],by simp [normSum,b,Pi.single_apply],rfl⟩

theorem zero_sepCone (r s : ℕ) :
    (0 : Matrix (PairIdx r s) (PairIdx r s) ℂ)∈sepCone r s := by
  obtain ⟨B,hB⟩ := pureProduct_nonempty r s
  exact ⟨0,le_rfl,B,subset_convexHull ℝ _ hB,by simp⟩

theorem density_sepCone_iff {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ}
    (hA : density A) : A∈sepCone r s ↔ A∈sep r s := by
  constructor
  · rintro ⟨d,hd,B,hB,rfl⟩
    have ht := (sep_is_density hB).2
    have hr : (d:ℂ)=1 := by
      have hh := hA.2
      rw [Matrix.trace_smul,ht,Complex.real_smul,mul_one] at hh
      exact hh
    have hr' : d=1 := by exact_mod_cast hr
    simpa [hr'] using hB
  · intro h
    exact ⟨1,zero_le_one,A,h,by simp⟩

theorem cone_PPT_necessary {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ}
    (hA : A∈sepCone r s) : A.PosSemidef ∧ (ptr A).PosSemidef := by
  obtain ⟨d,hd,B,hB,rfl⟩ := hA
  exact ⟨(sep_is_density hB).1.smul hd,(sep_ptr_psd hB).smul hd⟩

theorem lowdim_cone_PPT_sufficient {s : ℕ} (hPH : LowDimTransposeSufficiency s)
    {A : Matrix (PairIdx 1 s) (PairIdx 1 s) ℂ} (ha : A.PosSemidef)
    (hptr : (ptr A).PosSemidef) : A∈sepCone 1 s := by
  by_cases h0 : A=0
  · rw [h0]; exact zero_sepCone 1 s
  have ht : A.trace≠0 := fun hT=>h0 ((ha.trace_eq_zero_iff).mp hT)
  obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp ha.trace_nonneg
  let d := A.trace.re
  have ht' : (d:ℂ)=A.trace := by
    apply Complex.ext
    · rfl
    · simpa [hi]
  have hd : 0<d := by
    refine lt_of_le_of_ne hn ?_
    intro h
    exact ht (by rw [←ht',←h,Complex.ofReal_zero])
  let B := d⁻¹ • A
  have hB : density B := by
    refine ⟨ha.smul (inv_nonneg.mpr hd.le),?_⟩
    rw [show B=d⁻¹ • A by rfl,Matrix.trace_smul,←ht',Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
  have hBp : (ptr B).PosSemidef := hptr.smul (inv_nonneg.mpr hd.le)
  exact ⟨d,hd.le,B,hPH B hB hBp,by simp [B,smul_smul,hd.ne']⟩

theorem lowdim_cone_ppt_tests (s : ℕ) (_hs : s=1 ∨ s=2) (hPH : LowDimTransposeSufficiency s)
    (A : Matrix (PairIdx 1 s) (PairIdx 1 s) ℂ) (ha : A.IsHermitian) :
    A∈sepCone 1 s ↔ ∀ p∈pptTests 1 s,0≤MvPolynomial.eval (coords A) p := by
  rw [pptTests_exact ha]
  exact ⟨cone_PPT_necessary,fun ⟨hA,hp⟩=>lowdim_cone_PPT_sufficient hPH hA hp⟩

#print axioms lowdim_cone_ppt_tests
end CDBipartite
