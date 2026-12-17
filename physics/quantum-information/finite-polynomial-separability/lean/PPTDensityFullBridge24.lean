import PPTLowDimFull24
import GroupedAtoms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def vectorNormSquare24 (x : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

theorem vectorNormSquare24_pos (x : ι → ℂ) (hx : x ≠ 0) :
    0 < vectorNormSquare24 x := by
  have hnonneg : 0 ≤ vectorNormSquare24 x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hh
  apply hx
  funext i
  have hle : Complex.normSq (x i) ≤ vectorNormSquare24 x :=
    Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (le_antisymm (hh ▸ hle) (Complex.normSq_nonneg _))

theorem vectorNormSquare24_normalize (x : ι → ℂ) (hx : x ≠ 0) :
    ∃ (u : ι → ℂ) (s : ℝ), 0<s ∧ UnitVector u ∧ x=(s:ℂ) • u := by
  let d := vectorNormSquare24 x
  have hd : 0 < d := vectorNormSquare24_pos x hx
  let s := Real.sqrt d
  let q : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hs : 0<s := Real.sqrt_pos.mpr hd
  refine ⟨q • x,s,hs,?_,?_⟩
  · have hq : Complex.normSq q = d⁻¹ := by
      dsimp [q,s]
      rw [Complex.normSq_ofReal,← pow_two,inv_pow,Real.sq_sqrt hd.le]
    unfold UnitVector
    simp_rw [Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,hq,← Finset.mul_sum]
    change d⁻¹*d=1
    exact inv_mul_cancel₀ hd.ne'
  · rw [smul_smul]
    change x = ((s:ℂ)*((s⁻¹:ℝ):ℂ)) • x
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hs.ne',Complex.ofReal_one,one_smul]

theorem rankOne_real_smul_phys24 (x : ι → ℂ) (t : ℝ) :
    rankOne ((t:ℂ) • x) = t^2 • rankOne x := by
  ext i j
  simp [rankOne,Matrix.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,
    pow_two,Complex.star_def]
  ring

theorem productRay24_normalize (u : ι → ℂ) (v : κ → ℂ) :
    rankOne (productVector u v) = 0 ∨
    ∃ (r : ℝ) (P : Matrix (ι × κ) (ι × κ) ℂ),
      0<r ∧ P ∈ productProjectors ι κ ∧ rankOne (productVector u v) = r • P := by
  by_cases hu : u=0
  · left
    ext i j
    simp [hu,rankOne,productVector]
  by_cases hv : v=0
  · left
    ext i j
    simp [hv,rankOne,productVector]
  right
  obtain ⟨u',s,hs,hu',heu⟩ := vectorNormSquare24_normalize u hu
  obtain ⟨v',t,ht,hv',hev⟩ := vectorNormSquare24_normalize v hv
  refine ⟨(s*t)^2,rankOne (productVector u' v'),by positivity,⟨u',v',hu',hv',rfl⟩,?_⟩
  have he : productVector u v = ((s*t : ℝ):ℂ) • productVector u' v' := by
    funext i
    rw [heu,hev]
    simp [productVector,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    ring
  rw [he,rankOne_real_smul_phys24]

theorem unit_productProjector_trace24 (P : Matrix (ι × κ) (ι × κ) ℂ)
    (hp : P ∈ productProjectors ι κ) : P.trace = 1 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  simp only [UnitVector] at hu hv
  change (∑ i : ι × κ, (u i.1*v i.2) * star (u i.1*v i.2)) = 1
  simp_rw [Complex.star_def,Complex.mul_conj,Complex.normSq_mul]
  rw [← Complex.ofReal_sum,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,hv,mul_one]
  rw [hu,Complex.ofReal_one]

#print axioms productRay24_normalize
#print axioms unit_productProjector_trace24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

def aliceSumToProd24 (ι : Type*) : (ι ⊕ ι) ≃ (Fin 2 × ι) where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by intro i; cases i <;> simp
  right_inv := by rintro ⟨a,i⟩; fin_cases a <;> simp

noncomputable def blockToProduct24 {ι : Type*} (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  M.submatrix (aliceSumToProd24 ι).symm (aliceSumToProd24 ι).symm

theorem blockToProduct24_ray {ι : Type*} (a b : ℂ) (v : ι → ℂ) :
    blockToProduct24 (rankOne (Sum.elim (fun i => a*v i) (fun i => b*v i))) =
      rankOne (productVector (![a,b] : Fin 2 → ℂ) v) := by
  ext i j
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  fin_cases i <;> fin_cases j <;> rfl

theorem separableStates_point_exists24 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ, P ∈ productProjectors (Fin 2) ι := by
  let i : ι := Classical.choice inferInstance
  let u : Fin 2 → ℂ := Pi.single 0 1
  let v : ι → ℂ := Pi.single i 1
  have hV : UnitVector v := by
    unfold UnitVector v
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  refine ⟨rankOne (productVector u v),u,v,?_,hV,rfl⟩
  simp [u,UnitVector,Fin.sum_univ_two]

theorem unit_separable_trace24 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix (ι × κ) (ι × κ) ℂ) (hP : P ∈ separableStates ι κ) :
    Matrix.trace P = 1 := by
  obtain ⟨σ,_,w,Z,hw,hs,hz,hP'⟩ := mem_convexHull_iff_exists_fintype.mp hP
  rw [← hP',Matrix.trace_sum]
  simp_rw [Matrix.trace_smul,unit_productProjector_trace24 _ (hz _),Complex.real_smul,mul_one]
  rw [← Complex.ofReal_sum,hs,Complex.ofReal_one]

#print axioms unit_separable_trace24
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

theorem AliceProductCone_positive_hull24 {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (h : AliceProductCone24 M) :
    ∃ (r : ℝ) (P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ),
      0 ≤ r ∧ P ∈ separableStates (Fin 2) ι ∧ blockToProduct24 M = r • P := by
  induction h with
  | zero =>
    obtain ⟨P,hP⟩ := separableStates_point_exists24 (ι := ι)
    exact ⟨0,P,le_rfl,subset_convexHull ℝ _ hP,by simp [blockToProduct24]⟩
  | add_ray M a b v t ht h ih =>
    obtain ⟨r,P,hr,hP,he⟩ := ih
    let Q := rankOne (productVector (![a,b] : Fin 2 → ℂ) v)
    have hf : blockToProduct24 (M+t • rankOne (aliceProductVec24 a b v)) =
        r • P + t • Q := by
      have h₀ : blockToProduct24 (M+t • rankOne (aliceProductVec24 a b v)) =
          blockToProduct24 M + t • blockToProduct24 (rankOne (aliceProductVec24 a b v)) := by
        rfl
      rw [h₀,he]
      change r • P + t • blockToProduct24 (rankOne (Sum.elim (fun i => a*v i) (fun i => b*v i))) = _
      rw [blockToProduct24_ray]
    rcases productRay24_normalize (![a,b] : Fin 2 → ℂ) v with hz | ⟨s,R,hs,hR,hQR⟩
    · rw [show Q=0 from hz,smul_zero,add_zero] at hf
      exact ⟨r,P,hr,hP,hf⟩
    by_cases ht0 : t=0
    · exact ⟨r,P,hr,hP,by simpa [ht0] using hf⟩
    have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
    let c := r+t*s
    have hc : 0<c := add_pos_of_nonneg_of_pos hr (mul_pos ht' hs)
    have hRc : R ∈ separableStates (Fin 2) ι := subset_convexHull ℝ _ hR
    refine ⟨c,(r/c) • P + ((t*s)/c) • R,hc.le,?_,?_⟩
    · apply (convex_convexHull ℝ _) hP hRc
      · exact div_nonneg hr hc.le
      · exact div_nonneg (mul_nonneg ht hs.le) hc.le
      · rw [← add_div,show r+t*s=c by rfl,div_self hc.ne']
    · rw [hf,show Q=s • R from hQR,smul_add,smul_smul,smul_smul,smul_smul]
      rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne']

theorem AliceProductCone_traceOne_separable24 {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : AliceProductCone24 M) (ht : M.trace=1) :
    blockToProduct24 M ∈ separableStates (Fin 2) ι := by
  obtain ⟨r,P,hr,hP,he⟩ := AliceProductCone_positive_hull24 M h
  have ht' : (blockToProduct24 M).trace=1 := by
    show (∑ i, M ((aliceSumToProd24 ι).symm i) ((aliceSumToProd24 ι).symm i))=1
    exact (Fintype.sum_equiv (aliceSumToProd24 ι).symm
      (fun i => M ((aliceSumToProd24 ι).symm i) ((aliceSumToProd24 ι).symm i))
      (fun i => M i i) (fun _ => rfl)).trans ht
  rw [he,Matrix.trace_smul,unit_separable_trace24 P hP,Complex.real_smul,mul_one] at ht'
  have heq : r=1 := by exact_mod_cast ht'
  rw [he,heq,one_smul]
  exact hP

#print axioms AliceProductCone_traceOne_separable24
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

def productToBlock24 {ι : Type*} (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  M.submatrix (aliceSumToProd24 ι) (aliceSumToProd24 ι)

theorem blockToProduct24_productToBlock24 {ι : Type*}
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    blockToProduct24 (productToBlock24 M) = M := by
  ext i j
  simp [blockToProduct24,productToBlock24,Matrix.submatrix]

theorem productToBlock24_atom {ι : Type*} (u : Fin 2 → ℂ) (v : ι → ℂ) :
    productToBlock24 (rankOne (productVector u v)) =
      rankOne (aliceProductVec24 (u 0) (u 1) v) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem productToBlock24_trace {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (productToBlock24 M).trace = M.trace :=
  Fintype.sum_equiv (aliceSumToProd24 ι) (fun i => M (aliceSumToProd24 ι i) (aliceSumToProd24 ι i))
    (fun i => M i i) (fun _ => rfl)

theorem separableStates_to_aliceBlockPPT24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) (h : M ∈ separableStates (Fin 2) ι) :
    (alicePTBlocks24 (productToBlock24 M)).PosSemidef := by
  obtain ⟨σ,_,w,Z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hf : alicePTBlocks24 (productToBlock24 M) =
      ∑ k, w k • alicePTBlocks24 (productToBlock24 (Z k)) := by
    rw [← he]
    ext i j
    cases i <;> cases j <;> simp [alicePTBlocks24,productToBlock24,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.submatrix,Matrix.sum_apply]
  rw [hf]
  have hterm (k : σ) : (w k • alicePTBlocks24 (productToBlock24 (Z k))).PosSemidef := by
    obtain ⟨u,v,_,_,heq⟩ := hz k
    rw [heq,productToBlock24_atom,alicePTBlocks_product24]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (hw k)
  classical
  suffices ∀ s : Finset σ, (∑ k ∈ s, w k • alicePTBlocks24 (productToBlock24 (Z k))).PosSemidef from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).PosSemidef)
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact (hterm k).add ih

theorem separable_iff_ppt_phys_2xn24 {n : ℕ} [NeZero n] (hn : n ≤ 3)
    (M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (hm : M.PosSemidef) (ht : M.trace=1) :
    M ∈ separableStates (Fin 2) (Fin n) ↔
      (alicePTBlocks24 (productToBlock24 M)).PosSemidef := by
  refine ⟨separableStates_to_aliceBlockPPT24 M,?_⟩
  intro hp
  have h := ppt_Fin_le_three_separable24 n hn (productToBlock24 M) (hm.submatrix _) hp
  have hh := AliceProductCone_traceOne_separable24 _ h ((productToBlock24_trace M).trans ht)
  rwa [blockToProduct24_productToBlock24] at hh

#print axioms separable_iff_ppt_phys_2xn24
end ChenDokovic
