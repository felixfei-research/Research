import Mathlib.Analysis.Matrix.Order
import Mathlib.Logic.Relation

namespace SignedTFIM
open scoped BigOperators Matrix

def flipSite {N : Type*} [DecidableEq N] (i : N) (x : N → Bool) : N → Bool :=
  Function.update x i (!x i)

theorem flipSite_ne {N : Type*} [DecidableEq N] (i : N) (x : N → Bool) :
    flipSite i x ≠ x := by
  intro h
  have h' := congrFun h i
  cases hx : x i <;> simp [flipSite,hx] at h'

def spinZ {N : Type*} (x : N → Bool) (i : N) : ℝ := if x i then 1 else -1

/-- Exact matrix of the paper in the Pauli Z basis; X acts by a one-site flip. -/
noncomputable def tfimMatrix {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) : Matrix (N → Bool) (N → Bool) ℝ :=
  fun x y => (if x=y then
      -(∑ i, h i*spinZ x i)-1/2*(∑ i, ∑ j, J i j*spinZ x i*spinZ x j)
    else 0) - ∑ i, if flipSite i x=y then B i else 0

theorem tfim_offdiag_nonpos {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i)
    (x y : N → Bool) (hxy : x ≠ y) : tfimMatrix J h B x y ≤ 0 := by
  unfold tfimMatrix
  rw [if_neg hxy, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => by split; exact (hB i).le; exact le_rfl)

theorem tfim_flip_neg {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i)
    (x : N → Bool) (i : N) : tfimMatrix J h B x (flipSite i x) < 0 := by
  unfold tfimMatrix
  rw [if_neg (flipSite_ne i x).symm,zero_sub]
  apply neg_neg_of_pos
  have hs : ∀ j ∈ (Finset.univ : Finset N),
    0 ≤ (if flipSite j x=flipSite i x then B j else 0) := fun j _ => by split; exact (hB j).le; exact le_rfl
  have hf := Finset.single_le_sum hs (Finset.mem_univ i)
  rw [if_pos rfl] at hf
  exact (hB i).trans_le hf

theorem flipPath {N : Type*} [Fintype N] [DecidableEq N] (x y : N → Bool) :
    Relation.ReflTransGen (fun u v : N → Bool => ∃ i, flipSite i u = v) x y := by
  classical
  suffices H : ∀ s : Finset N, ∀ u v : N → Bool,
      (∀ j, j ∉ s → u j = v j) →
      Relation.ReflTransGen (fun u v : N → Bool => ∃ i, flipSite i u = v) u v from
    H Finset.univ x y (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u v h
    have : u=v := funext fun i => h i (by simp)
    subst v
    exact .refl
  | insert i s hi ih =>
    intro u v huv
    by_cases h : u i = v i
    · apply ih u v
      intro j hj
      by_cases he : j=i
      · simpa [he] using h
      · exact huv j (by simp [he,hj])
    · have hrest : ∀ j, j ∉ s → flipSite i u j = v j := by
        intro j hj
        by_cases he : j=i
        · subst j
          cases hu : u i <;> cases hv : v i <;> simp [hu,hv,flipSite] at h ⊢
        · simpa [flipSite,he] using huv j (by simp [he,hj])
      exact (Relation.ReflTransGen.single ⟨i,rfl⟩).trans (ih _ _ hrest)

theorem tfim_zero_propagates {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) (ψ : (N → Bool) → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (E : ℝ) (he : (tfimMatrix J h B) *ᵥ ψ = E • ψ)
    (x : N → Bool) (hx : ψ x = 0) (i : N) : ψ (flipSite i x) = 0 := by
  classical
  have H : ∀ y ∈ (Finset.univ : Finset (N → Bool)), tfimMatrix J h B x y*ψ y ≤ 0 := by
    intro y _
    by_cases hh : x=y
    · subst y; simp [hx]
    · exact mul_nonpos_of_nonpos_of_nonneg (tfim_offdiag_nonpos J h B hB x y hh) (hψ y)
  have hz : (∑ y, tfimMatrix J h B x y*ψ y)=0 := by
    have hx' := congrFun he x
    simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,hx] using hx'
  have hterm := Finset.single_le_sum (f := fun y => -(tfimMatrix J h B x y*ψ y))
    (fun y hy => neg_nonneg.mpr (H y hy)) (Finset.mem_univ (flipSite i x))
  rw [Finset.sum_neg_distrib,hz,neg_zero] at hterm
  have hterm := neg_nonpos.mp hterm
  by_contra hn
  exact (not_lt_of_ge hterm) (mul_neg_of_neg_of_pos (tfim_flip_neg J h B hB x i)
    (lt_of_le_of_ne (hψ _) (Ne.symm hn)))

theorem tfim_nonnegative_eigenvector_positive {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) (ψ : (N → Bool) → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) (E : ℝ)
    (he : (tfimMatrix J h B) *ᵥ ψ = E • ψ) : ∀ x, 0 < ψ x := by
  intro x
  refine lt_of_le_of_ne (hψ x) ?_
  intro hz
  apply hne
  funext y
  have P := flipPath x y
  have hy : ψ y=0 := by
    induction P with
    | refl => exact hz.symm
    | tail _ hv ih =>
      obtain ⟨i,rfl⟩ := hv
      exact tfim_zero_propagates J h B hB ψ hψ E he _ ih i
  exact hy


/-- The ground ray is unique once its positive representative is constructed. -/
theorem tfim_positive_eigenline {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i)
    (ψ φ : (N → Bool) → ℝ) (hψ : ∀ x, 0 < ψ x) (E : ℝ)
    (he : (tfimMatrix J h B) *ᵥ ψ = E • ψ)
    (hf : (tfimMatrix J h B) *ᵥ φ = E • φ) :
    ∃ a : ℝ, φ = a • ψ := by
  classical
  let S := Finset.univ.image (fun x : N → Bool => φ x / ψ x)
  have hn : S.Nonempty := ⟨_,Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,rfl⟩⟩
  let a := S.max' hn
  have ha (x : N → Bool) : φ x/ψ x ≤ a :=
    Finset.le_max' S _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.max'_mem S hn)
  let w := a • ψ-φ
  have hw (y : N → Bool) : 0 ≤ w y := by
    change 0 ≤ a*ψ y-φ y
    exact sub_nonneg.mpr ((div_le_iff₀ (hψ y)).mp (ha y))
  have hx' : w x=0 := by
    change a*ψ x-φ x=0
    have H := (div_eq_iff (hψ x).ne').mp hx
    linarith
  have hew : (tfimMatrix J h B) *ᵥ w = E • w := by
    dsimp [w]
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,he,hf,smul_sub,smul_comm a E ψ]
  have hwz : w=0 := by
    by_contra hne
    exact (tfim_nonnegative_eigenvector_positive J h B hB w hw hne E hew x).ne' hx'
  exact ⟨a,(sub_eq_zero.mp hwz).symm⟩


theorem quadraticForm_abs_le_of_offdiag {σ : Type*} [Fintype σ]
    (A : Matrix σ σ ℝ) (hA : ∀ x y, x ≠ y → A x y ≤ 0) (v : σ → ℝ) :
    (fun x => |v x|) ⬝ᵥ (A *ᵥ (fun x => |v x|)) ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  by_cases h : x=y
  · subst y
    rw [show |v x| * (A x x * |v x|) = A x x * (|v x| * |v x|) by ring,
      ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    exact le_of_eq (by ring)
  · have he := le_abs_self (v x * v y)
    rw [abs_mul] at he
    have ht := mul_le_mul_of_nonpos_left he (hA x y h)
    calc
      _ = A x y*(|v x| * |v y|) := by ring
      _ ≤ A x y*(v x*v y) := ht
      _ = _ := by ring


theorem flipSite_involutive {N : Type*} [DecidableEq N] (i : N) (x : N → Bool) :
    flipSite i (flipSite i x)=x := by
  funext j
  by_cases h : j=i
  · subst j; simp [flipSite]
  · simp [flipSite,h]

theorem tfimMatrix_hermitian {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) : (tfimMatrix J h B).IsHermitian := by
  ext x y
  change star (tfimMatrix J h B y x) = tfimMatrix J h B x y
  simp only [star_trivial,tfimMatrix]
  have H (i : N) : (flipSite i y=x) ↔ (flipSite i x=y) :=
    ⟨fun h => by rw [← h,flipSite_involutive], fun h => by rw [← h,flipSite_involutive]⟩
  simp only [H]
  by_cases he : x=y
  · subst y; rfl
  · simp [he,Ne.symm he]

theorem realMatrix_shift_psd {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (ha : A.IsHermitian) (E : ℝ) (hmin : ∀ i, E ≤ ha.eigenvalues i) :
    (A-E • (1 : Matrix σ σ ℝ)).PosSemidef := by
  let U : Matrix σ σ ℝ := ha.eigenvectorUnitary
  have hU : U*Uᴴ=1 := (Matrix.mem_unitaryGroup_iff.mp ha.eigenvectorUnitary.property)
  have hspec : A=U*Matrix.diagonal ha.eigenvalues*Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using ha.spectral_theorem
  have he : E • (1 : Matrix σ σ ℝ)=U*Matrix.diagonal (fun _ => E)*Uᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
  rw [hspec,he,← sub_mul,← mul_sub,Matrix.diagonal_sub]
  exact (Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hmin i))).mul_mul_conjTranspose_same U

theorem tfim_minimum_eigenvector_exists_pos {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) :
    ∃ E : ℝ, ∃ ψ : (N → Bool) → ℝ,
      (∀ x, 0 < ψ x) ∧ (tfimMatrix J h B)*ᵥψ=E • ψ ∧
      ∀ i, E ≤ (tfimMatrix_hermitian J h B).eigenvalues i := by
  classical
  let A := tfimMatrix J h B
  let ha : A.IsHermitian := tfimMatrix_hermitian J h B
  let S := Finset.univ.image ha.eigenvalues
  have hn : S.Nonempty := ⟨_,Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,rfl⟩⟩
  let E := S.min' hn
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
  have hmin (j : N → Bool) : E ≤ ha.eigenvalues j :=
    Finset.min'_le S _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let v : (N → Bool) → ℝ := ⇑(ha.eigenvectorBasis i)
  let ψ : (N → Bool) → ℝ := fun x => |v x|
  have hiE : ha.eigenvalues i = E := hi
  have hv : A *ᵥ v = E • v := by rw [← hiE]; exact ha.mulVec_eigenvectorBasis i
  let M := A-E • (1 : Matrix (N → Bool) (N → Bool) ℝ)
  have hp : M.PosSemidef := realMatrix_shift_psd A ha E hmin
  have hMv : M *ᵥ v = 0 := by dsimp [M]; rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hv,sub_self]
  have hMoff (x y : N → Bool) (hxy : x ≠ y) : M x y ≤ 0 := by
    simpa [M, Matrix.one_apply_ne hxy] using tfim_offdiag_nonpos J h B hB x y hxy
  have h0 : ψ ⬝ᵥ M *ᵥ ψ = 0 := by
    have h1 := quadraticForm_abs_le_of_offdiag M hMoff v
    rw [hMv,dotProduct_zero] at h1
    have h2 := hp.2 ψ
    simpa only [star_trivial] using le_antisymm h1 (by simpa only [star_trivial] using h2)
  have hzero : M *ᵥ ψ=0 := hp.dotProduct_mulVec_zero_iff ψ |>.mp (by simpa only [star_trivial] using h0)
  have hE : A*ᵥψ=E • ψ := by
    dsimp [M] at hzero
    rwa [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hzero
  have hne : ψ ≠ 0 := by
    intro he
    apply (ha.eigenvectorBasis.orthonormal.ne_zero i)
    ext x
    change v x=0
    exact abs_eq_zero.mp (congrFun he x)
  exact ⟨E,ψ,tfim_nonnegative_eigenvector_positive J h B hB ψ (fun x => abs_nonneg _) hne E hE,hE,hmin⟩


theorem tfim_unique_lowest_full_support {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (hB : ∀ i, 0 < B i) :
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, (∀ x, ha.eigenvectorBasis i₀ x ≠ 0) ∧
      ∀ j ≠ i₀, ha.eigenvalues i₀ < ha.eigenvalues j := by
  classical
  let A := tfimMatrix J h B
  let ha : A.IsHermitian := tfimMatrix_hermitian J h B
  obtain ⟨E,ψ,hψ,he,hmin⟩ := tfim_minimum_eigenvector_exists_pos J h B hB
  let S := Finset.univ.image ha.eigenvalues
  have hn : S.Nonempty := ⟨_,Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨i₀,_,hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
  have hmin' (i : N → Bool) : ha.eigenvalues i₀ ≤ ha.eigenvalues i := by
    rw [hi₀]
    exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)
  have hE : E = ha.eigenvalues i₀ := by
    apply (hmin i₀).antisymm
    have heM : (A-(ha.eigenvalues i₀) • (1 : Matrix (N → Bool) (N → Bool) ℝ)) *ᵥ ψ =
        (E-ha.eigenvalues i₀) • ψ := by
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,sub_smul]
    have hs := (realMatrix_shift_psd A ha (ha.eigenvalues i₀) hmin').2 ψ
    rw [heM,dotProduct_smul] at hs
    have hp : 0 < star ψ ⬝ᵥ ψ := by
      simp only [star_trivial,dotProduct]
      exact (mul_pos (hψ (fun _ => false)) (hψ (fun _ => false))).trans_le
        (Finset.single_le_sum (f := fun x => ψ x*ψ x)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ _))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hs hp)
  let v : (N → Bool) → ℝ := ⇑(ha.eigenvectorBasis i₀)
  have hv : A*ᵥv=E • v := by rw [hE]; exact ha.mulVec_eigenvectorBasis i₀
  obtain ⟨a,haψ⟩ := tfim_positive_eigenline J h B hB ψ v hψ E he hv
  have ha0 : a ≠ 0 := by
    intro hz
    apply (ha.eigenvectorBasis.orthonormal.ne_zero i₀)
    ext x
    change v x=0
    simp [haψ,hz]
  refine ⟨i₀,fun x => ?_, fun j hj => lt_of_le_of_ne (hmin' j) ?_⟩
  · change v x ≠ 0
    rw [haψ]
    exact mul_ne_zero ha0 (hψ x).ne'
  · intro hEq
    let z : (N → Bool) → ℝ := ⇑(ha.eigenvectorBasis j)
    have hz : A*ᵥz=E • z := by rw [hE,hEq]; exact ha.mulVec_eigenvectorBasis j
    obtain ⟨b,hb⟩ := tfim_positive_eigenline J h B hB ψ z hψ E he hz
    have hb0 : b ≠ 0 := by
      intro hzero
      apply (ha.eigenvectorBasis.orthonormal.ne_zero j)
      ext x
      change z x=0
      simp [hb,hzero]
    have H : ha.eigenvectorBasis j = (b/a) • ha.eigenvectorBasis i₀ := by
      ext x
      change z x = (b/a)*v x
      rw [hb,haψ]
      change b*ψ x = b/a * (a*ψ x)
      field_simp
    have HH := ha.eigenvectorBasis.orthonormal.inner_eq_zero hj
    rw [H,real_inner_smul_left,real_inner_self_eq_norm_sq,
      ha.eigenvectorBasis.orthonormal.norm_eq_one i₀,one_pow,mul_one] at HH
    exact (div_ne_zero hb0 ha0) HH

#print axioms tfim_unique_lowest_full_support
#print axioms tfim_minimum_eigenvector_exists_pos
#print axioms quadraticForm_abs_le_of_offdiag
#print axioms tfim_nonnegative_eigenvector_positive
#print axioms tfim_positive_eigenline
end SignedTFIM
