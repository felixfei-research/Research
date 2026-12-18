import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace ChenDokovic
open scoped BigOperators
open Function
attribute [local instance] Classical.propDecidable

variable {P : Type*} [Fintype P] {X Y : P → Type*}

noncomputable def tensorCoordinates24 (u : (i : P) → X i → ℂ) (x : (i : P) → X i) : ℂ :=
  ∏ i, u i (x i)

noncomputable def multiProductRankOne24 (u : (i : P) → X i → ℂ) :
    Matrix ((i : P) → X i) ((i : P) → X i) ℂ :=
  fun x y => tensorCoordinates24 u x * star (tensorCoordinates24 u y)

def multiSeparableGenerators24 (X : P → Type*) :
    Set (Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :=
  { M | ∃ (u : (i : P) → X i → ℂ) (t : ℝ), 0 ≤ t ∧ M = (t : ℂ) • multiProductRankOne24 u }

def multiSeparableCone24 (X : P → Type*) :
    AddSubmonoid (Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :=
  AddSubmonoid.closure (multiSeparableGenerators24 X)

def localIndexMap24 (e : (i : P) → X i ↪ Y i) (x : (i : P) → X i) :
    (i : P) → Y i := fun i => e i (x i)

theorem localIndexMap24_injective (e : (i : P) → X i ↪ Y i) :
    Injective (localIndexMap24 e) := by
  intro a b h
  funext i
  exact (e i).injective (congrFun h i)

def localCompress24 (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ) :
    Matrix ((i : P) → X i) ((i : P) → X i) ℂ :=
  M.submatrix (localIndexMap24 e) (localIndexMap24 e)

theorem localCompress_product24 (e : (i : P) → X i ↪ Y i) (u : (i : P) → Y i → ℂ) :
    localCompress24 e (multiProductRankOne24 u) =
       multiProductRankOne24 (fun i x => u i (e i x)) := rfl

theorem localCompress_cone24 (e : (i : P) → X i ↪ Y i)
    {M : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ}
    (hM : M ∈ multiSeparableCone24 Y) : localCompress24 e M ∈ multiSeparableCone24 X := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 Y) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem N hN =>
    obtain ⟨u,t,ht,rfl⟩ := hN
    apply AddSubmonoid.subset_closure
    exact ⟨fun i x => u i (e i x),t,ht,rfl⟩
  | zero => exact (multiSeparableCone24 X).zero_mem
  | add A B _ _ hA hB => exact (multiSeparableCone24 X).add_mem hA hB

theorem multiSeparableCone24_smul (t : ℝ) (ht : 0 ≤ t)
    {M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ}
    (hM : M ∈ multiSeparableCone24 X) : (t : ℂ) • M ∈ multiSeparableCone24 X := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem N hN =>
    obtain ⟨u,s,hs,rfl⟩ := hN
    apply AddSubmonoid.subset_closure
    exact ⟨u,t*s,mul_nonneg ht hs,by rw [smul_smul, Complex.ofReal_mul]⟩
  | zero => simpa using (multiSeparableCone24 X).zero_mem
  | add A B _ _ hA hB => simpa only [smul_add] using (multiSeparableCone24 X).add_mem hA hB

noncomputable def localExtend24 [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    (u : (i : P) → X i → ℂ) (i : P) (y : Y i) : ℂ := by
  classical
  exact if y ∈ Set.range (e i) then u i (invFun (e i) y) else 0

noncomputable def localEmbed24 [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ := by
  classical
  exact fun x y => if x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e)
    then M (invFun (localIndexMap24 e) x) (invFun (localIndexMap24 e) y) else 0

theorem localCompress_embed24 [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    localCompress24 e (localEmbed24 e M) = M := by
  classical
  ext x y
  simp only [localCompress24, Matrix.submatrix_apply, localEmbed24]
  rw [if_pos ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩,leftInverse_invFun (localIndexMap24_injective e),
    leftInverse_invFun (localIndexMap24_injective e)]

theorem localIndexMap24_range (e : (i : P) → X i ↪ Y i) (x : (i : P) → Y i) :
    x ∈ Set.range (localIndexMap24 e) ↔ ∀ i, x i ∈ Set.range (e i) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y i,rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y,funext hy⟩

theorem tensorCoordinates24_extend [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    (u : (i : P) → X i → ℂ) (x : (i : P) → Y i) :
    tensorCoordinates24 (localExtend24 e u) x =
      if x ∈ Set.range (localIndexMap24 e) then tensorCoordinates24 u (invFun (localIndexMap24 e) x) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨y,rfl⟩ := h
    rw [leftInverse_invFun (localIndexMap24_injective e)]
    unfold tensorCoordinates24
    apply Finset.prod_congr rfl
    intro i _
    simp only [localExtend24, localIndexMap24]
    rw [if_pos ⟨y i,rfl⟩,leftInverse_invFun (e i).injective]
  · have hx : ∃ i, x i ∉ Set.range (e i) := by
      simpa only [localIndexMap24_range,not_forall] using h
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localExtend24,hi])

theorem localEmbed_product24 [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    (u : (i : P) → X i → ℂ) :
    localEmbed24 e (multiProductRankOne24 u) = multiProductRankOne24 (localExtend24 e u) := by
  classical
  ext x y
  simp only [localEmbed24, multiProductRankOne24, tensorCoordinates24_extend]
  by_cases hx : x ∈ Set.range (localIndexMap24 e) <;>
    by_cases hy : y ∈ Set.range (localIndexMap24 e) <;> simp [hx,hy]

theorem localEmbed_cone24 [∀ i, Nonempty (X i)] (e : (i : P) → X i ↪ Y i)
    {M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ}
    (hM : M ∈ multiSeparableCone24 X) : localEmbed24 e M ∈ multiSeparableCone24 Y := by
  classical
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem N hN =>
    obtain ⟨u,t,ht,rfl⟩ := hN
    apply AddSubmonoid.subset_closure
    refine ⟨localExtend24 e u,t,ht,?_⟩
    rw [← localEmbed_product24]
    ext x y
    by_cases h : x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e) <;>
      simp only [localEmbed24, Matrix.smul_apply, h, true_and, if_true, if_false, smul_zero]
  | zero =>
    convert (multiSeparableCone24 Y).zero_mem using 1
    ext x y
    simp [localEmbed24]
  | add A B _ _ hA hB =>
    convert (multiSeparableCone24 Y).add_mem hA hB using 1
    ext x y
    by_cases h : x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e) <;>
      simp only [localEmbed24, Matrix.add_apply, h, true_and, if_true, if_false, zero_add]

#print axioms localCompress_cone24
#print axioms localEmbed_cone24
#print axioms localCompress_embed24
end ChenDokovic
namespace ChenDokovic
open scoped BigOperators
open Function
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] {X Y : P → Type*}

noncomputable def multiBasisLocal24 [∀ i, DecidableEq (Y i)]
    (a : (i : P) → Y i) (i : P) (y : Y i) : ℂ := if y=a i then 1 else 0

theorem tensorCoordinates24_basis [∀ i, DecidableEq (Y i)] (a x : (i : P) → Y i) :
    tensorCoordinates24 (multiBasisLocal24 a) x = if x=a then 1 else 0 := by
  classical
  by_cases h : x=a
  · subst x
    simp [tensorCoordinates24,multiBasisLocal24]
  · have h' : ∃ i, x i≠a i := by
      by_contra! H
      exact h (funext H)
    obtain ⟨i,hi⟩ := h'
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [multiBasisLocal24,hi])

noncomputable def localComplement24 [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (e : (i : P) → X i ↪ Y i) : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => a ∉ Set.range (localIndexMap24 e)),
    multiProductRankOne24 (multiBasisLocal24 a)

theorem localComplement_cone24 [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (e : (i : P) → X i ↪ Y i) : localComplement24 e ∈ multiSeparableCone24 Y := by
  classical
  unfold localComplement24
  apply AddSubmonoid.sum_mem
  intro a _
  apply AddSubmonoid.subset_closure
  exact ⟨multiBasisLocal24 a,1,zero_le_one,by simp⟩

theorem localCompress_complement24 [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (e : (i : P) → X i ↪ Y i) : localCompress24 e (localComplement24 e) = 0 := by
  classical
  ext x y
  unfold localCompress24 localComplement24
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hr := (Finset.mem_filter.mp ha).2
  have hx : localIndexMap24 e x ≠ a := fun h => hr ⟨x,h⟩
  simp [multiProductRankOne24,tensorCoordinates24_basis,hx]

theorem localAffineEmbedding_cone_iff24 [∀ i, Nonempty (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (e : (i : P) → X i ↪ Y i)
    (t c : ℝ) (ht : 0<t) (hc : 0≤c)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    (t : ℂ) • localEmbed24 e M + (c : ℂ) • localComplement24 e ∈ multiSeparableCone24 Y
      ↔ M ∈ multiSeparableCone24 X := by
  constructor
  · intro h
    have hC := localCompress_cone24 e h
    have he :
        localCompress24 e ((t : ℂ) • localEmbed24 e M + (c : ℂ) • localComplement24 e) =
          (t : ℂ) • M := by
      calc
        _ = (t : ℂ) • localCompress24 e (localEmbed24 e M) +
            (c : ℂ) • localCompress24 e (localComplement24 e) := rfl
        _ = _ := by rw [localCompress_embed24, localCompress_complement24, smul_zero, add_zero]
    rw [he] at hC
    have hscaled := multiSeparableCone24_smul t⁻¹ (inv_nonneg.mpr ht.le) hC
    have h1 : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ ht.ne'
    simpa only [smul_smul,h1,one_smul] using hscaled
  · intro h
    exact (multiSeparableCone24 Y).add_mem
      (multiSeparableCone24_smul t ht.le (localEmbed_cone24 e h))
      (multiSeparableCone24_smul c hc (localComplement_cone24 e))

#print axioms localAffineEmbedding_cone_iff24
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
open Function
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] {X Y : P → Type*}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (Y i)]

theorem localComplement24_entry (e : (i : P) → X i ↪ Y i) (x y : (i : P) → Y i) :
    localComplement24 e x y = if x=y ∧ x ∉ Set.range (localIndexMap24 e) then 1 else 0 := by
  classical
  simp only [localComplement24, Matrix.sum_apply, Finset.sum_filter, multiProductRankOne24,
    tensorCoordinates24_basis]
  by_cases h : x=y
  · subst y
    rw [Finset.sum_eq_single x]
    · by_cases hx : x ∈ Set.range (localIndexMap24 e) <;> simp [hx]
    · intro a ha hax
      simp [hax.symm]
    · simp
  · rw [if_neg (fun he => h he.1)]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hx : x=a
    · have hy : y≠a := fun hh => h (hx.trans hh.symm)
      simp [hy]
    · simp [hx]

theorem localComplement24_identity_sub (e : (i : P) → X i ↪ Y i) :
    localComplement24 e = 1 - localEmbed24 e 1 := by
  classical
  ext x y
  rw [localComplement24_entry,Matrix.sub_apply]
  by_cases h : x=y
  · subst y
    rw [Matrix.one_apply_eq]
    by_cases hx : x ∈ Set.range (localIndexMap24 e)
    · unfold localEmbed24
      rw [if_pos (show x ∈ Set.range (localIndexMap24 e) ∧ x ∈ Set.range (localIndexMap24 e) from ⟨hx,hx⟩)]
      simp [hx]
    · unfold localEmbed24
      rw [if_neg (show ¬(x ∈ Set.range (localIndexMap24 e) ∧ x ∈ Set.range (localIndexMap24 e)) from fun he => hx he.1)]
      simp [hx]
  · rw [if_neg (fun he => h he.1), Matrix.one_apply_ne h]
    unfold localEmbed24
    split_ifs with hh
    · have hi : invFun (localIndexMap24 e) x ≠ invFun (localIndexMap24 e) y := by
        intro hi
        obtain ⟨a,rfl⟩ := hh.1
        obtain ⟨b,hb⟩ := hh.2
        subst y
        rw [leftInverse_invFun (localIndexMap24_injective e) a,
          leftInverse_invFun (localIndexMap24_injective e) b] at hi
        exact h (congrArg (localIndexMap24 e) hi)
      rw [Matrix.one_apply_ne hi,sub_zero]
    · rw [sub_zero]

theorem localEmbed24_trace (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    (localEmbed24 e M).trace = M.trace := by
  classical
  unfold Matrix.trace
  let E := localIndexMap24 e
  have hcard : ∑ x : ((i : P) → Y i), (if x ∈ Set.range E then M (invFun E x) (invFun E x) else 0) =
      ∑ x : ((i : P) → X i), M x x := by
    rw [← Finset.sum_filter]
    have hF : Finset.univ.filter (fun x => x ∈ Set.range E) = Finset.univ.image E := by
      ext a
      simp
    rw [hF,Finset.sum_image (fun x _ y _ h => localIndexMap24_injective e h)]
    apply Finset.sum_congr rfl
    intro x _
    rw [leftInverse_invFun (localIndexMap24_injective e) x]
  simpa only [Matrix.diag_apply, localEmbed24, and_self, E] using hcard

noncomputable def localTraceFill24 (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ :=
  let n : ℝ := Fintype.card ((i : P) → X i)
  let N : ℝ := Fintype.card ((i : P) → Y i)
  ((n/N : ℝ) : ℂ) • localEmbed24 e M + ((1/N : ℝ) : ℂ) • localComplement24 e

theorem localTraceFill24_cone_iff (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    localTraceFill24 e M ∈ multiSeparableCone24 Y ↔ M ∈ multiSeparableCone24 X := by
  classical
  have hX : 0 < Fintype.card ((i : P) → X i) := Fintype.card_pos
  have hY := hX.trans_le (Fintype.card_le_of_injective _ (localIndexMap24_injective e))
  exact localAffineEmbedding_cone_iff24 e _ _ (div_pos (by exact_mod_cast hX) (by exact_mod_cast hY))
    (div_nonneg zero_le_one (by positivity)) M

theorem localTraceFill24_trace (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) (hM : M.trace=1) :
    (localTraceFill24 e M).trace=1 := by
  classical
  have hX : 0 < Fintype.card ((i : P) → X i) := Fintype.card_pos
  have hY := hX.trans_le (Fintype.card_le_of_injective _ (localIndexMap24_injective e))
  have hn : (Fintype.card ((i : P) → Y i) : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  simp only [localTraceFill24, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    localComplement24_identity_sub, Matrix.trace_sub, localEmbed24_trace, Matrix.trace_one,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,hM,mul_one]
  field_simp
  <;> ring

#print axioms localTraceFill24_trace
#print axioms localTraceFill24_cone_iff
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
open Function
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] {X Y : P → Type*}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (Y i)]

theorem localEmbed24_hermitian (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (hM : M.IsHermitian) : (localEmbed24 e M).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro x y
  by_cases hx : x ∈ Set.range (localIndexMap24 e) <;> by_cases hy : y ∈ Set.range (localIndexMap24 e)
  · unfold localEmbed24
    rw [if_pos (show y ∈ Set.range (localIndexMap24 e) ∧ x ∈ Set.range (localIndexMap24 e) from ⟨hy,hx⟩),
      if_pos (show x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e) from ⟨hx,hy⟩)]
    exact hM.apply _ _
  all_goals simp [localEmbed24,hx,hy]

theorem localTraceFill24_hermitian (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (hM : M.IsHermitian) : (localTraceFill24 e M).IsHermitian := by
  classical
  have hE := localEmbed24_hermitian e M hM
  have hC : (localComplement24 e).IsHermitian := by
    rw [localComplement24_identity_sub]
    exact Matrix.isHermitian_one.sub (localEmbed24_hermitian e _ Matrix.isHermitian_one)
  apply Matrix.IsHermitian.ext
  intro x y
  have hre (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [localTraceFill24, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,star_add,star_mul,
    hre, hE.apply x y, hC.apply x y]
  ring

abbrev MultipartiteEntryIndex24 (A : Type*) := Bool × (A × A)
noncomputable def multiEntryCoord24 {A : Type*} (M : Matrix A A ℂ)
    (p : MultipartiteEntryIndex24 A) : ℝ :=
  if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im

noncomputable def localTraceFill24_entryPolynomial (e : (i : P) → X i ↪ Y i)
    (p : MultipartiteEntryIndex24 ((i : P) → Y i)) :
    MvPolynomial (MultipartiteEntryIndex24 ((i : P) → X i)) ℝ := by
  classical
  let n : ℝ := Fintype.card ((i : P) → X i)
  let N : ℝ := Fintype.card ((i : P) → Y i)
  exact (if p.2.1 ∈ Set.range (localIndexMap24 e) ∧ p.2.2 ∈ Set.range (localIndexMap24 e)
    then MvPolynomial.C (n/N) *
      MvPolynomial.X (p.1,invFun (localIndexMap24 e) p.2.1,invFun (localIndexMap24 e) p.2.2)
    else 0) + MvPolynomial.C ((1/N) * multiEntryCoord24 (localComplement24 e) p)

theorem localTraceFill24_entryPolynomial_eval (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (p : MultipartiteEntryIndex24 ((i : P) → Y i)) :
    MvPolynomial.eval (multiEntryCoord24 M) (localTraceFill24_entryPolynomial e p) =
      multiEntryCoord24 (localTraceFill24 e M) p := by
  classical
  dsimp only [localTraceFill24_entryPolynomial, localTraceFill24]
  by_cases hx : p.2.1 ∈ Set.range (localIndexMap24 e) ∧ p.2.2 ∈ Set.range (localIndexMap24 e)
  · rw [if_pos hx]
    simp only [map_add,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,multiEntryCoord24,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,zero_add,sub_zero,
      localEmbed24]
    rw [if_pos hx]
    split_ifs <;> rfl
  · rw [if_neg hx]
    simp only [map_add,map_zero,MvPolynomial.eval_C,zero_add,multiEntryCoord24,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,
      zero_mul,mul_zero,add_zero,zero_add,sub_zero,localEmbed24]
    rw [if_neg hx]
    split_ifs <;> simp

noncomputable def localTraceFill24_pullback (e : (i : P) → X i ↪ Y i)
    (p : MvPolynomial (MultipartiteEntryIndex24 ((i : P) → Y i)) ℝ) :
    MvPolynomial (MultipartiteEntryIndex24 ((i : P) → X i)) ℝ :=
  MvPolynomial.bind₁ (localTraceFill24_entryPolynomial e) p

theorem localTraceFill24_pullback_eval (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (p : MvPolynomial (MultipartiteEntryIndex24 ((i : P) → Y i)) ℝ) :
    MvPolynomial.eval (multiEntryCoord24 M) (localTraceFill24_pullback e p) =
      MvPolynomial.eval (multiEntryCoord24 (localTraceFill24 e M)) p := by
  change MvPolynomial.aeval (multiEntryCoord24 M) (MvPolynomial.bind₁ (localTraceFill24_entryPolynomial e) p) =
    MvPolynomial.aeval (multiEntryCoord24 (localTraceFill24 e M)) p
  rw [MvPolynomial.aeval_bind₁]
  exact congrArg (fun f => MvPolynomial.aeval f p) (funext (localTraceFill24_entryPolynomial_eval e M))

def HasFiniteMultipartiteTraceTests24 (Z : P → Type*) [∀ i,Fintype (Z i)] : Prop :=
  ∃ (k : ℕ) (ps : Fin k → MvPolynomial (MultipartiteEntryIndex24 ((i : P) → Z i)) ℝ),
    ∀ (M : Matrix ((i : P) → Z i) ((i : P) → Z i) ℂ), M.IsHermitian → M.trace=1 →
      (M ∈ multiSeparableCone24 Z ↔ ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

theorem finiteMultipartiteTraceTests_descend24 (e : (i : P) → X i ↪ Y i) :
    HasFiniteMultipartiteTraceTests24 Y → HasFiniteMultipartiteTraceTests24 X := by
  rintro ⟨k,ps,h⟩
  refine ⟨k,fun j => localTraceFill24_pullback e (ps j),fun M hM ht => ?_⟩
  simp_rw [localTraceFill24_pullback_eval]
  exact (localTraceFill24_cone_iff e M).symm.trans
    (h (localTraceFill24 e M) (localTraceFill24_hermitian e M hM) (localTraceFill24_trace e M ht))

#print axioms finiteMultipartiteTraceTests_descend24
end ChenDokovic


namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev XQubitIndex24 := Fin 3 → Bool
abbrev QubitTheta24 := Fin 3 → ℝ

noncomputable def qphase24 (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

theorem qphase24_add (s t : ℝ) : qphase24 (s+t) = qphase24 s * qphase24 t := by
  apply Complex.ext <;> simp [qphase24, Complex.mul_re,Complex.mul_im,Real.cos_add,Real.sin_add] <;> ring

theorem qphase24_neg (t : ℝ) : qphase24 (-t) = star (qphase24 t) := by
  apply Complex.ext <;> simp [qphase24,Complex.star_def]

theorem qphase24_zero : qphase24 0 = 1 := by
  apply Complex.ext <;> simp [qphase24]

theorem qphase24_normSq (t : ℝ) : Complex.normSq (qphase24 t) = 1 := by
  simpa [Complex.normSq_apply,qphase24,pow_two] using Real.sin_sq_add_cos_sq t |> fun h =>
    (show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by linarith [Real.sin_sq_add_cos_sq t])

def qbit24 (b : Bool) : ℝ := if b then 1 else 0
def qmaskPhase24 (m x : Bool) : ℂ := if m && x then -1 else 1

theorem qmaskPhase24_star (m x : Bool) : star (qmaskPhase24 m x) = qmaskPhase24 m x := by
  cases m <;> cases x <;> simp [qmaskPhase24]

theorem qmaskPhase24_normSq (m x : Bool) : Complex.normSq (qmaskPhase24 m x) = 1 := by
  cases m <;> cases x <;> simp [qmaskPhase24,Complex.normSq_apply]

noncomputable def qamp24 : ℂ := (Real.sqrt (1/2) : ℝ)

theorem qamp24_star : star qamp24 = qamp24 := Complex.conj_ofReal _

theorem qamp24_sq : qamp24 * qamp24 = (1:ℂ)/2 := by
  unfold qamp24
  rw [← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

noncomputable def qLocal24 (θ : QubitTheta24) (m : XQubitIndex24)
    (i : Fin 3) (x : Bool) : ℂ :=
  qamp24 * qmaskPhase24 (m i) x * qphase24 (-qbit24 x * θ i)

theorem qLocal24_unit (θ : QubitTheta24) (m : XQubitIndex24) (i : Fin 3) :
    ∑ x : Bool, Complex.normSq (qLocal24 θ m i x) = 1 := by
  have ha : Complex.normSq qamp24 = 1/2 := by
    unfold qamp24
    rw [Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  simp only [qLocal24,Complex.normSq_mul,qmaskPhase24_normSq,qphase24_normSq,ha,mul_one,
    Fintype.sum_bool]
  norm_num

def qevenMask24 (m : Fin 4) : XQubitIndex24 :=
  ![if m = 2 ∨ m = 3 then true else false,
    if m = 1 ∨ m = 3 then true else false,
    if m = 1 ∨ m = 2 then true else false]

def qComplement24 (x : XQubitIndex24) : XQubitIndex24 := fun i => !(x i)

noncomputable def qWeight24 (m x y : XQubitIndex24) : ℂ :=
  ∏ i, qmaskPhase24 (m i) (x i) * qmaskPhase24 (m i) (y i)

noncomputable def qAngle24 (θ : QubitTheta24) (x y : XQubitIndex24) : ℝ :=
  ∑ i, ((qbit24 (y i)) - qbit24 (x i)) * θ i

theorem qLocal_cross24 (θ : QubitTheta24) (m : XQubitIndex24)
    (i : Fin 3) (x y : Bool) :
    qLocal24 θ m i x * star (qLocal24 θ m i y) =
      ((1:ℂ)/2) * (qmaskPhase24 (m i) x * qmaskPhase24 (m i) y) *
        qphase24 ((qbit24 y-qbit24 x)*θ i) := by
  unfold qLocal24
  simp only [star_mul,qamp24_star,qmaskPhase24_star,← qphase24_neg]
  have h : (-qbit24 x * θ i) + -(-qbit24 y * θ i) = (qbit24 y-qbit24 x)*θ i := by ring
  rw [← h, qphase24_add, ← qamp24_sq]
  ring

theorem qProduct_cross24 (θ : QubitTheta24) (m x y : XQubitIndex24) :
    multiProductRankOne24 (qLocal24 θ m) x y =
      ((1:ℂ)/8) * qWeight24 m x y * qphase24 (qAngle24 θ x y) := by
  unfold multiProductRankOne24 tensorCoordinates24 qWeight24 qAngle24
  simp only [Fin.prod_univ_three,Fin.sum_univ_three,star_mul]
  have h (i : Fin 3) :
      qLocal24 θ m i (x i) * star (qLocal24 θ m i (y i)) =
        ((1:ℂ)/2) * (qmaskPhase24 (m i) (x i) * qmaskPhase24 (m i) (y i)) *
          qphase24 ((qbit24 (y i)-qbit24 (x i))*θ i) := qLocal_cross24 θ m i _ _
  rw [qphase24_add,qphase24_add]
  calc
    _ = (qLocal24 θ m 0 (x 0) * star (qLocal24 θ m 0 (y 0))) *
        (qLocal24 θ m 1 (x 1) * star (qLocal24 θ m 1 (y 1))) *
        (qLocal24 θ m 2 (x 2) * star (qLocal24 θ m 2 (y 2))) := by ring
    _ = _ := by rw [h 0,h 1,h 2]; ring

noncomputable def qTwirled24 (θ : QubitTheta24) :
    Matrix XQubitIndex24 XQubitIndex24 ℂ :=
  ∑ m : Fin 4, ((1/8:ℝ) : ℂ) •
    (multiProductRankOne24 (qLocal24 θ (qevenMask24 m)) +
     multiProductRankOne24 (qLocal24 (-θ) (qevenMask24 m)))

theorem qTwirled24_cone (θ : QubitTheta24) :
    qTwirled24 θ ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  unfold qTwirled24
  apply AddSubmonoid.sum_mem
  intro m _
  apply multiSeparableCone24_smul (1/8) (by norm_num)
  apply AddSubmonoid.add_mem
  · apply AddSubmonoid.subset_closure
    exact ⟨qLocal24 θ (qevenMask24 m),1,zero_le_one,by simp⟩
  · apply AddSubmonoid.subset_closure
    exact ⟨qLocal24 (-θ) (qevenMask24 m),1,zero_le_one,by simp⟩

#print axioms qLocal24_unit
#print axioms qProduct_cross24
#print axioms qTwirled24_cone
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def qMaskInt24 (m x : Bool) : ℤ := if m && x then -1 else 1

theorem qEvenMask_int_character :
    ∀ x y : XQubitIndex24,
      (∑ m : Fin 4, ∏ i, qMaskInt24 (qevenMask24 m i) (x i) *
        qMaskInt24 (qevenMask24 m i) (y i)) =
      if x=y ∨ y=qComplement24 x then (4:ℤ) else 0 := by
  decide

theorem qEvenMask_character24 (x y : XQubitIndex24) :
    (∑ m : Fin 4, qWeight24 (qevenMask24 m) x y) =
      if x=y ∨ y=qComplement24 x then (4:ℂ) else 0 := by
  classical
  have h (m x : Bool) : ((qMaskInt24 m x : ℤ) : ℂ) = qmaskPhase24 m x := by
    cases m <;> cases x <;> norm_num [qMaskInt24,qmaskPhase24]
  have he := congrArg (fun z : ℤ => (z:ℂ)) (qEvenMask_int_character x y)
  dsimp only at he
  rw [Int.cast_sum] at he
  simp_rw [Int.cast_prod,Int.cast_mul,h] at he
  by_cases hc : x=y ∨ y=qComplement24 x <;> simpa [qWeight24,hc] using he

theorem qAngle24_neg (θ : QubitTheta24) (x y : XQubitIndex24) :
    qAngle24 (-θ) x y = -qAngle24 θ x y := by
  simp only [qAngle24,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem qphase24_realify (θ : ℝ) : qphase24 θ + qphase24 (-θ) = (2:ℂ)*(Real.cos θ : ℂ) := by
  apply Complex.ext
  · change Real.cos θ + Real.cos (-θ) = (2:ℝ)*Real.cos θ - 0*0
    rw [Real.cos_neg]
    ring
  · change Real.sin θ + Real.sin (-θ) = (2:ℝ)*0 + 0*Real.cos θ
    rw [Real.sin_neg]
    ring

theorem qTwirled24_entry (θ : QubitTheta24) (x y : XQubitIndex24) :
    qTwirled24 θ x y =
      if x=y ∨ y=qComplement24 x then ((1:ℂ)/8) * (Real.cos (qAngle24 θ x y) : ℂ)
      else 0 := by
  classical
  simp only [qTwirled24,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    qProduct_cross24,qAngle24_neg]
  have F (m : Fin 4) :
      ((1/8:ℝ) : ℂ)*(((1:ℂ)/8)*qWeight24 (qevenMask24 m) x y*qphase24 (qAngle24 θ x y) +
      ((1:ℂ)/8)*qWeight24 (qevenMask24 m) x y*qphase24 (-qAngle24 θ x y)) =
      (qWeight24 (qevenMask24 m) x y) * ((((1/8:ℝ):ℂ)*((1:ℂ)/8))*
        (qphase24 (qAngle24 θ x y)+qphase24 (-qAngle24 θ x y))) := by ring
  simp_rw [F,← Finset.sum_mul,qEvenMask_character24,qphase24_realify]
  split_ifs <;> push_cast <;> ring

#print axioms qEvenMask_character24
#print axioms qTwirled24_entry
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def qRep24 (x : XQubitIndex24) : XQubitIndex24 :=
  if x 0 then qComplement24 x else x

def qPairIndex24 (x : XQubitIndex24) : Fin 4 :=
  if qRep24 x 1 then (if qRep24 x 2 then 3 else 2)
  else (if qRep24 x 2 then 1 else 0)

noncomputable def qTheta24 (α β γ : ℝ) : QubitTheta24 := ![(α+γ)/2,(α-γ)/2,β]

noncomputable def qCosineAngle24 (α β γ : ℝ) : Fin 4 → ℝ := ![α+β,α-β,γ+β,γ-β]

noncomputable def qCosineGenerator24 (α β γ : ℝ) : Fin 4 → ℝ :=
  fun j => Real.cos (qCosineAngle24 α β γ j)

noncomputable def qXState24 (c : Fin 4 → ℝ) :
    Matrix XQubitIndex24 XQubitIndex24 ℂ :=
  fun x y => if x=y then (1:ℂ)/8
    else if y=qComplement24 x then ((1:ℂ)/8)*(c (qPairIndex24 x) : ℂ)
    else 0

theorem qComplement24_ne (x : XQubitIndex24) : x ≠ qComplement24 x := by
  intro h
  have he : x 0 = !(x 0) := congrFun h 0
  cases hx : x 0 <;> simp [hx] at he

theorem qAngle24_diag (θ : QubitTheta24) (x : XQubitIndex24) : qAngle24 θ x x = 0 := by
  simp [qAngle24]

theorem qAngle24_complement (α β γ : ℝ) (x : XQubitIndex24) :
    qAngle24 (qTheta24 α β γ) x (qComplement24 x) =
      if x 0 then -(qCosineAngle24 α β γ (qPairIndex24 x))
      else qCosineAngle24 α β γ (qPairIndex24 x) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [qAngle24, Fin.sum_univ_three,qTheta24,qbit24,qComplement24,
      qPairIndex24,qRep24,qCosineAngle24,h0,h1,h2] <;> ring

theorem qTwirled24_exact_XState (α β γ : ℝ) :
    qTwirled24 (qTheta24 α β γ) = qXState24 (qCosineGenerator24 α β γ) := by
  classical
  ext x y
  rw [qTwirled24_entry]
  unfold qXState24
  by_cases h : x=y
  · subst y
    simp [qAngle24_diag]
  · by_cases hy : y=qComplement24 x
    · subst y
      simp only [if_neg h,or_true,if_true,qAngle24_complement,qCosineGenerator24]
      cases hx : x 0 <;> simp [hx,Real.cos_neg]
    · simp [h,hy]

theorem qXState24_cosineGenerator_mem (α β γ : ℝ) :
    qXState24 (qCosineGenerator24 α β γ) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  rw [← qTwirled24_exact_XState]
  exact qTwirled24_cone _

theorem qXState24_trace (c : Fin 4 → ℝ) : (qXState24 c).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,qXState24,if_pos rfl,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  norm_num

#print axioms qTwirled24_exact_XState
#print axioms qXState24_cosineGenerator_mem
#print axioms qXState24_trace
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def qCosineHull24 : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range fun t : ℝ × ℝ × ℝ => qCosineGenerator24 t.1 t.2.1 t.2.2)

theorem qXState24_affine (c d : Fin 4 → ℝ) (a b : ℝ) (hab : a+b=1) :
    qXState24 (a • c + b • d) = (a : ℂ) • qXState24 c + (b : ℂ) • qXState24 d := by
  classical
  ext x y
  by_cases h : x=y
  · have hab' : (a : ℂ)+(b : ℂ)=1 := by exact_mod_cast hab
    simp only [qXState24,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,if_pos h]
    rw [← add_mul,hab',one_mul]
  by_cases hc : y=qComplement24 x
  · simp only [qXState24,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,if_neg h,if_pos hc,
      Pi.add_apply,Pi.smul_apply,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  · simp [qXState24,h,hc]

theorem qXState24_mem_of_cosineHull (c : Fin 4 → ℝ) (hc : c ∈ qCosineHull24) :
    qXState24 c ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  let S : Set (Fin 4 → ℝ) := {d | qXState24 d ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)}
  have hS : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    change qXState24 (u • a+v • b) ∈ multiSeparableCone24 _
    rw [qXState24_affine a b u v huv]
    exact (multiSeparableCone24 _).add_mem
      (multiSeparableCone24_smul u hu ha) (multiSeparableCone24_smul v hv hb)
  have hgen : Set.range (fun t : ℝ × ℝ × ℝ => qCosineGenerator24 t.1 t.2.1 t.2.2) ⊆ S := by
    rintro _ ⟨⟨α,β,γ⟩,rfl⟩
    exact qXState24_cosineGenerator_mem α β γ
  exact convexHull_min hgen hS hc

#print axioms qXState24_mem_of_cosineHull
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def qLowerIndex24 (j : Fin 4) : XQubitIndex24 :=
  ![false,decide (2 ≤ j.val),decide (j.val % 2 = 1)]

theorem qPairIndex24_lower (j : Fin 4) : qPairIndex24 (qLowerIndex24 j) = j := by
  fin_cases j <;> decide

noncomputable def qExtract24 (M : Matrix XQubitIndex24 XQubitIndex24 ℂ) (j : Fin 4) : ℝ :=
  8*(M (qLowerIndex24 j) (qComplement24 (qLowerIndex24 j))).re

theorem qExtract24_XState (c : Fin 4 → ℝ) : qExtract24 (qXState24 c) = c := by
  funext j
  have hne := qComplement24_ne (qLowerIndex24 j)
  simp only [qExtract24,qXState24,if_neg hne,if_pos rfl,qPairIndex24_lower]
  norm_num [Complex.mul_re,Complex.div_re] <;> ring
  
theorem qphase24_arg (z : ℂ) : (‖z‖ : ℂ) * qphase24 (Complex.arg z) = z := by
  have h (θ : ℝ) : qphase24 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [qphase24,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
      zero_mul,sub_zero,add_zero,zero_add]
  rw [h]
  simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I z

noncomputable def qLocalBilinear24 (u : (i : Fin 3) → Bool → ℂ) (i : Fin 3) : ℂ :=
  u i false * star (u i true)

noncomputable def qArg24 (u : (i : Fin 3) → Bool → ℂ) : QubitTheta24 :=
  fun i => Complex.arg (qLocalBilinear24 u i)

noncomputable def qProdRadius24 (u : (i : Fin 3) → Bool → ℂ) : ℝ :=
  ∏ i, ‖qLocalBilinear24 u i‖

noncomputable def qProductMass24 (u : (i : Fin 3) → Bool → ℂ) : ℝ :=
  ∏ i, (Complex.normSq (u i false)+Complex.normSq (u i true))

theorem qArbitraryLocal_cross24 (u : (i : Fin 3) → Bool → ℂ) (i : Fin 3) (b : Bool) :
    u i b * star (u i (!b)) =
      (‖qLocalBilinear24 u i‖ : ℂ) * qphase24 ((if b then -1 else 1)*qArg24 u i) := by
  cases b
  · simp only [Bool.not_false,Bool.false_eq_true,if_false,one_mul,qArg24]
    exact (qphase24_arg _).symm
  · simp only [Bool.not_true,if_true,neg_mul,one_mul, qArg24,qphase24_neg]
    have h := congrArg star (qphase24_arg (qLocalBilinear24 u i))
    have hre (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simpa only [star_mul, hre, star_star, qLocalBilinear24,
      mul_comm (star (qphase24 (Complex.arg (u i false * star (u i true))))) _] using h.symm

theorem qAngle24_bitComplement (θ : QubitTheta24) (x : XQubitIndex24) :
    qAngle24 θ x (qComplement24 x) = ∑ i, (if x i then -1 else 1)*θ i := by
  unfold qAngle24 qComplement24
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> norm_num [h,qbit24]

theorem qProduct24_complement_entry (u : (i : Fin 3) → Bool → ℂ) (x : XQubitIndex24) :
    multiProductRankOne24 u x (qComplement24 x) =
      (qProdRadius24 u : ℂ) * qphase24 (qAngle24 (qArg24 u) x (qComplement24 x)) := by
  rw [qAngle24_bitComplement]
  unfold multiProductRankOne24 tensorCoordinates24 qProdRadius24 qComplement24
  simp only [Fin.prod_univ_three,Fin.sum_univ_three,star_mul,Complex.ofReal_mul,qphase24_add]
  calc
    _ = (u 0 (x 0) * star (u 0 (!(x 0)))) * (u 1 (x 1) * star (u 1 (!(x 1)))) *
        (u 2 (x 2) * star (u 2 (!(x 2)))) := by ring
    _ = _ := by
      rw [qArbitraryLocal_cross24 u 0,qArbitraryLocal_cross24 u 1,qArbitraryLocal_cross24 u 2]
      ring

theorem qArg24_theta (u : (i : Fin 3) → Bool → ℂ) :
    qArg24 u = qTheta24 (qArg24 u 0+qArg24 u 1) (qArg24 u 2) (qArg24 u 0-qArg24 u 1) := by
  funext i
  fin_cases i <;> simp [qTheta24] <;> ring

theorem qLowerIndex24_zero (j : Fin 4) : qLowerIndex24 j 0 = false := by rfl

theorem qExtract24_product (u : (i : Fin 3) → Bool → ℂ) :
    qExtract24 (multiProductRankOne24 u) =
      (8*qProdRadius24 u) • qCosineGenerator24
        (qArg24 u 0+qArg24 u 1) (qArg24 u 2) (qArg24 u 0-qArg24 u 1) := by
  ext j
  unfold qExtract24
  rw [qProduct24_complement_entry]
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    arg 1
    arg 1
    rw [qArg24_theta u]
  rw [qAngle24_complement]
  simp only [qLowerIndex24_zero,Bool.false_eq_true,if_false,qPairIndex24_lower,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,qphase24,qCosineGenerator24,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem qProductMass24_trace (u : (i : Fin 3) → Bool → ℂ) :
    (multiProductRankOne24 u).trace.re = qProductMass24 u := by
  have hdiag (x : XQubitIndex24) : (multiProductRankOne24 u x x).re =
      ∏ i, Complex.normSq (u i (x i)) := by
    change (tensorCoordinates24 u x * star (tensorCoordinates24 u x)).re = _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    unfold tensorCoordinates24
    exact map_prod Complex.normSq _ _
  unfold Matrix.trace qProductMass24
  simp only [Matrix.diag_apply,Complex.re_sum,hdiag]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => Complex.normSq (u i b))]
  simp only [Fintype.sum_bool,add_comm]

theorem qProdRadius24_le (u : (i : Fin 3) → Bool → ℂ) : 8*qProdRadius24 u ≤ qProductMass24 u := by
  have hi (i : Fin 3) :
      2*‖qLocalBilinear24 u i‖ ≤ Complex.normSq (u i false)+Complex.normSq (u i true) := by
    unfold qLocalBilinear24
    rw [norm_mul,norm_star,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖u i false‖-‖u i true‖)]
  have hpos (i : Fin 3) : 0 ≤ 2*‖qLocalBilinear24 u i‖ := by positivity
  have h := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hpos i) (fun i _ => hi i)
  rw [Finset.prod_mul_distrib] at h
  norm_num [qProdRadius24,qProductMass24,Finset.prod_const,Fintype.card_fin] at h ⊢
  exact h

#print axioms qExtract24_product
#print axioms qProductMass24_trace
#print axioms qProdRadius24_le
end ChenDokovic
namespace ChenDokovic
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem qCosineGenerator24_mem_hull (α β γ : ℝ) :
    qCosineGenerator24 α β γ ∈ qCosineHull24 :=
  subset_convexHull ℝ _ ⟨(α,β,γ),rfl⟩

theorem qCosineHull24_zero : (0 : Fin 4 → ℝ) ∈ qCosineHull24 := by
  have h := qCosineGenerator24_mem_hull (Real.pi/2) 0 (Real.pi/2)
  have he : qCosineGenerator24 (Real.pi/2) 0 (Real.pi/2) = 0 := by
    funext j
    fin_cases j <;> simp [qCosineGenerator24,qCosineAngle24,Real.cos_pi_div_two]
  rwa [he] at h

theorem qCosineHull24_scale {v : Fin 4 → ℝ} (hv : v ∈ qCosineHull24) (r : ℝ)
    (hr : 0≤r) (hr' : r≤1) : r • v ∈ qCosineHull24 := by
  have hc := convex_convexHull ℝ (Set.range fun t : ℝ × ℝ × ℝ => qCosineGenerator24 t.1 t.2.1 t.2.2)
  have h := hc hv qCosineHull24_zero hr (sub_nonneg.mpr hr') (show r+(1-r)=1 by ring)
  simpa only [smul_zero,add_zero] using h

theorem qExtract24_add (M N : Matrix XQubitIndex24 XQubitIndex24 ℂ) :
    qExtract24 (M+N) = qExtract24 M+qExtract24 N := by
  funext j
  simp only [qExtract24,Pi.add_apply,Matrix.add_apply,Complex.add_re]
  ring

theorem qExtract24_smul (t : ℝ) (M : Matrix XQubitIndex24 XQubitIndex24 ℂ) :
    qExtract24 ((t : ℂ) • M) = t • qExtract24 M := by
  funext j
  simp only [qExtract24,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem qProdMass24_nonneg (u : (i : Fin 3) → Bool → ℂ) : 0≤qProductMass24 u := by
  unfold qProductMass24
  exact Finset.prod_nonneg (fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem qExtract24_product_scaled_hull (u : (i : Fin 3) → Bool → ℂ) :
    ∃ v ∈ qCosineHull24, qExtract24 (multiProductRankOne24 u) = qProductMass24 u • v := by
  let lam := 8*qProdRadius24 u
  let V := qCosineGenerator24 (qArg24 u 0+qArg24 u 1) (qArg24 u 2) (qArg24 u 0-qArg24 u 1)
  have hV : V ∈ qCosineHull24 := qCosineGenerator24_mem_hull _ _ _
  have hlam : 0≤lam := by unfold lam qProdRadius24; positivity
  have hle : lam ≤ qProductMass24 u := qProdRadius24_le u
  have h := qExtract24_product u
  change qExtract24 (multiProductRankOne24 u) = lam • V at h
  by_cases hz : qProductMass24 u = 0
  · have h0 : lam = 0 := le_antisymm (hle.trans (le_of_eq hz)) hlam
    exact ⟨0,qCosineHull24_zero,by simp [h,h0,hz]⟩
  · have hm : 0<qProductMass24 u := lt_of_le_of_ne (qProdMass24_nonneg u) (Ne.symm hz)
    refine ⟨(lam/qProductMass24 u) • V,
      qCosineHull24_scale hV _ (div_nonneg hlam hm.le) ((div_le_one hm).2 hle),?_⟩
    rw [h,smul_smul]
    have he : qProductMass24 u * (lam/qProductMass24 u) = lam := by field_simp
    rw [he]

theorem qCosineHull24_combine {x y : Fin 4 → ℝ} (hx : x ∈ qCosineHull24) (hy : y ∈ qCosineHull24)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    ∃ v ∈ qCosineHull24, a • x + b • y = (a+b) • v := by
  by_cases he : a+b=0
  · have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    exact ⟨0,qCosineHull24_zero,by simp [ha0,hb0]⟩
  · have hp : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm he)
    have hnorm : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self he]
    have hc := convex_convexHull ℝ (Set.range fun t : ℝ × ℝ × ℝ => qCosineGenerator24 t.1 t.2.1 t.2.2)
    refine ⟨(a/(a+b)) • x+(b/(a+b)) • y,hc hx hy (div_nonneg ha hp.le) (div_nonneg hb hp.le) hnorm,?_⟩
    rw [smul_add,smul_smul,smul_smul]
    have ha' : (a+b)*(a/(a+b))=a := by field_simp
    have hb' : (a+b)*(b/(a+b))=b := by field_simp
    rw [ha',hb']

theorem qExtract24_scaled_hull_of_cone {M : Matrix XQubitIndex24 XQubitIndex24 ℂ}
    (hM : M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)) :
    0 ≤ M.trace.re ∧ ∃ v ∈ qCosineHull24, qExtract24 M = M.trace.re • v := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 (fun _ : Fin 3 => Bool)) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨u,t,ht,rfl⟩ := hM
    obtain ⟨v,hv,he⟩ := qExtract24_product_scaled_hull u
    have hm : (((t : ℂ) • multiProductRankOne24 u).trace).re = t*qProductMass24 u := by
      simp only [Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,qProductMass24_trace]
    rw [hm,qExtract24_smul,he,smul_smul]
    exact ⟨mul_nonneg ht (qProdMass24_nonneg u),v,hv,rfl⟩
  | zero =>
    refine ⟨by simp,0,qCosineHull24_zero,?_⟩
    funext j
    simp [qExtract24]
  | add A B _ _ hA hB =>
    obtain ⟨hAa,x,hx,he⟩ := hA
    obtain ⟨hBb,y,hy,hf⟩ := hB
    simpa only [Matrix.trace_add,Complex.add_re,qExtract24_add,he,hf] using
      And.intro (add_nonneg hAa hBb) (qCosineHull24_combine hx hy A.trace.re B.trace.re hAa hBb)

theorem qXState24_mem_iff_cosineHull (c : Fin 4 → ℝ) :
    qXState24 c ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔ c ∈ qCosineHull24 := by
  constructor
  · intro h
    obtain ⟨_,v,hv,he⟩ := qExtract24_scaled_hull_of_cone h
    rw [qExtract24_XState,qXState24_trace,Complex.one_re,one_smul] at he
    exact he ▸ hv
  · exact qXState24_mem_of_cosineHull c

#print axioms qExtract24_scaled_hull_of_cone
#print axioms qXState24_mem_iff_cosineHull
end ChenDokovic


namespace ChenDokovic
open scoped BigOperators

def expectReal24 {ι : Type*} [Fintype ι] (w f : ι → ℝ) := ∑ i, w i * f i

theorem expectReal24_cs {ι : Type*} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (expectReal24 w (fun i => f i*g i))^2 ≤
      expectReal24 w (fun i => (f i)^2) * expectReal24 w (fun i => (g i)^2) := by
  unfold expectReal24
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i)*f i)
    (fun i => Real.sqrt (w i)*g i)
  have h1 (i : ι) : (Real.sqrt (w i)*f i)*(Real.sqrt (w i)*g i)=w i*(f i*g i) := by
    calc
      _ = (Real.sqrt (w i))^2*(f i*g i) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i)]
  have h2 (q : ι → ℝ) (i : ι) : (Real.sqrt (w i)*q i)^2=w i*(q i)^2 := by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simpa only [h1,h2] using h

theorem expectCosSquare24_nonneg_le_one {ι : Type*} [Fintype ι] (w β : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    0 ≤ expectReal24 w (fun i => (Real.cos (β i))^2) ∧
    expectReal24 w (fun i => (Real.cos (β i))^2) ≤ 1 := by
  unfold expectReal24
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)),?_⟩
  rw [← hs]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (by
    nlinarith [Real.sin_sq_add_cos_sq (β i), sq_nonneg (Real.sin (β i))])

theorem expectSinCosSquare24_complement {ι : Type*} [Fintype ι] (w β : ι → ℝ)
    (hs : ∑ i, w i = 1) :
    expectReal24 w (fun i => (Real.sin (β i))^2) =
      1 - expectReal24 w (fun i => (Real.cos (β i))^2) := by
  unfold expectReal24
  rw [← hs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  nlinarith [congrArg (w i * ·) (Real.sin_sq_add_cos_sq (β i))]

theorem xPlaneCorrelationNecessary24 {ι : Type*} [Fintype ι]
    (w α β γ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (a b : ℝ)
    (ha : a = expectReal24 w (fun i => Real.cos (α i)*Real.cos (β i)))
    (hb₁ : b/2 = expectReal24 w (fun i => Real.cos (γ i)*Real.cos (β i)))
    (hb₂ : -(b/2) = expectReal24 w (fun i => Real.sin (γ i)*Real.sin (β i))) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ a^2 ≤ C ∧ b^2 ≤ 4*C*(1-C) := by
  let C := expectReal24 w (fun i => (Real.cos (β i))^2)
  let D := expectReal24 w (fun i => (Real.cos (γ i))^2)
  obtain ⟨hc,hc'⟩ := expectCosSquare24_nonneg_le_one w β hw hs
  obtain ⟨hd,hd'⟩ := expectCosSquare24_nonneg_le_one w γ hw hs
  refine ⟨C,hc,hc',?_,?_⟩
  · have h := expectReal24_cs w (fun i => Real.cos (α i)) (fun i => Real.cos (β i)) hw
    rw [← ha] at h
    exact h.trans (mul_le_of_le_one_left hc (expectCosSquare24_nonneg_le_one w α hw hs).2)
  · have h := expectReal24_cs w (fun i => Real.cos (γ i)) (fun i => Real.cos (β i)) hw
    rw [← hb₁] at h
    change (b/2)^2 ≤ D*C at h
    have h' := expectReal24_cs w (fun i => Real.sin (γ i)) (fun i => Real.sin (β i)) hw
    rw [← hb₂,expectSinCosSquare24_complement w γ hs,expectSinCosSquare24_complement w β hs] at h'
    change (-(b/2))^2 ≤ (1-D)*(1-C) at h'
    by_cases hd₀ : D ≤ 1-C
    · have hDC := mul_le_mul_of_nonneg_right hd₀ hc
      change D*C ≤ (1-C)*C at hDC
      nlinarith
    · have hDC : (1-D)*(1-C) ≤ C*(1-C) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith


noncomputable def xCorrelation24 (a b c : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (a+b), Real.cos (a-b), Real.cos (c+b), Real.cos (c-b)]

def xCorrelationBody24 : Set (Fin 4 → ℝ) :=
  convexHull ℝ {v | ∃ a b c, v = xCorrelation24 a b c}

theorem xPlaneCorrelationBody24_necessary (a b : ℝ)
    (h : (![a,a,b,0] : Fin 4 → ℝ) ∈ xCorrelationBody24) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ a^2 ≤ C ∧ b^2 ≤ 4*C*(1-C) := by
  classical
  obtain ⟨ι,_,w,z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  let α : ι → ℝ := fun i => Classical.choose (hz i)
  let β : ι → ℝ := fun i => Classical.choose (Classical.choose_spec (hz i))
  let γ : ι → ℝ := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hz i)))
  have hh (i : ι) : z i = xCorrelation24 (α i) (β i) (γ i) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hz i)))
  have H (j : Fin 4) :
      (∑ i, w i * xCorrelation24 (α i) (β i) (γ i) j) = (![a,a,b,0] : Fin 4 → ℝ) j := by
    have hh' := congrFun he j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hh] using hh'
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  have H3 := H 3
  simp [xCorrelation24] at H0 H1 H2 H3
  simp only [Real.cos_add,Real.cos_sub,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at H0 H1 H2 H3
  apply xPlaneCorrelationNecessary24 w α β γ hw hs a b <;> unfold expectReal24 <;> linarith


theorem xCorrelation_mem24 (a b c : ℝ) : xCorrelation24 a b c ∈ xCorrelationBody24 :=
  subset_convexHull ℝ _ ⟨a,b,c,rfl⟩

theorem xCorrelation_corner24 (C : ℝ) (hc : 0 ≤ C) (hc' : C ≤ 1)
    (e f : Bool) :
    (![if e then -Real.sqrt C else Real.sqrt C,
       if e then -Real.sqrt C else Real.sqrt C,
       if f then -(2*Real.sqrt C*Real.sqrt (1-C)) else 2*Real.sqrt C*Real.sqrt (1-C),0]
       : Fin 4 → ℝ) ∈ xCorrelationBody24 := by
  let β := Real.arccos (Real.sqrt C)
  let γ := β-Real.pi/2
  have hβ : Real.cos β = Real.sqrt C := Real.cos_arccos (by linarith [Real.sqrt_nonneg C])
    (by nlinarith [Real.sq_sqrt hc,Real.sqrt_nonneg C])
  have hβ' : Real.sin β = Real.sqrt (1-C) := by
    rw [show β = Real.arccos (Real.sqrt C) by rfl,Real.sin_arccos,Real.sq_sqrt hc]
  have hγ : Real.cos γ = Real.sqrt (1-C) := (Real.cos_sub_pi_div_two β).trans hβ'
  have hγ' : Real.sin γ = -Real.sqrt C := by rw [show γ = β-Real.pi/2 by rfl,Real.sin_sub_pi_div_two,hβ]
  have he : Real.cos (if e then Real.pi else 0) = if e then -1 else 1 := by cases e <;> simp
  have he' : Real.sin (if e then Real.pi else 0) = 0 := by cases e <;> simp
  have hf : Real.cos (if f then γ+Real.pi else γ) =
      (if f then -1 else 1)*Real.sqrt (1-C) := by cases f <;> simp [hγ]
  have hf' : Real.sin (if f then γ+Real.pi else γ) =
      (if f then -1 else 1)*(-Real.sqrt C) := by cases f <;> simp [hγ']
  convert xCorrelation_mem24 (if e then Real.pi else 0) β (if f then γ+Real.pi else γ) using 1
  ext j
  fin_cases j <;> simp [xCorrelation24,Real.cos_add,Real.cos_sub,he,he',hf,hf',hβ,hβ'] <;>
    cases e <;> cases f <;> simp <;> ring

theorem realInterval_barycentric24 (a q : ℝ) (hq : 0 ≤ q) (ha : -q ≤ a) (hb : a ≤ q) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ u*q+v*(-q)=a := by
  rcases hq.eq_or_lt with hz | hp
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith⟩
  · let u := (a+q)/(2*q)
    have hD : 0 < 2*q := by linarith
    refine ⟨u,1-u,div_nonneg (by linarith) hD.le,sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith)),by ring,?_⟩
    dsimp [u]
    field_simp
    ring


theorem xCorrelation_segment24 (a b c d u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (h₁ : (![a,a,b,0] : Fin 4 → ℝ) ∈ xCorrelationBody24)
    (h₂ : (![c,c,d,0] : Fin 4 → ℝ) ∈ xCorrelationBody24) :
    (![u*a+v*c,u*a+v*c,u*b+v*d,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := by
  have h := (convex_convexHull ℝ _ : Convex ℝ xCorrelationBody24) h₁ h₂ hu hv hs
  convert h using 1
  ext i
  fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul]

theorem xPlaneCorrelationBody24_sufficient (a b C : ℝ) (hc : 0 ≤ C) (hc' : C ≤ 1)
    (ha : a^2 ≤ C) (hb : b^2 ≤ 4*C*(1-C)) :
    (![a,a,b,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := by
  let p := Real.sqrt C
  let q := 2*Real.sqrt C*Real.sqrt (1-C)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpp : p^2=C := Real.sq_sqrt hc
  have hqq : q^2=4*C*(1-C) := by
    dsimp [q]
    rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt (by linarith : 0 ≤ 1-C)]
    ring
  obtain ⟨u,v,hu,hv,huv,hav⟩ := realInterval_barycentric24 a p hp (by nlinarith) (by nlinarith)
  obtain ⟨s,t,hs,ht,hst,hbt⟩ := realInterval_barycentric24 b q hq (by nlinarith) (by nlinarith)
  have hpq : (![p,p,q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := xCorrelation_corner24 C hc hc' false false
  have hnq : (![-p,-p,q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := xCorrelation_corner24 C hc hc' true false
  have hpn : (![p,p,-q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := xCorrelation_corner24 C hc hc' false true
  have hnn : (![-p,-p,-q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := xCorrelation_corner24 C hc hc' true true
  have h₁ := xCorrelation_segment24 p q (-p) q u v hu hv huv hpq hnq
  have h₂ := xCorrelation_segment24 p (-q) (-p) (-q) u v hu hv huv hpn hnn
  have h₃ : (![a,a,q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := by rwa [hav, ← add_mul, huv, one_mul] at h₁
  have h₄ : (![a,a,-q,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 := by rwa [hav, ← add_mul, huv, one_mul] at h₂
  have h₅ := xCorrelation_segment24 a q a (-q) s t hs ht hst h₃ h₄
  rwa [hbt, ← add_mul, hst, one_mul] at h₅

theorem xPlaneCorrelationBody24_iff (a b : ℝ) :
    (![a,a,b,0] : Fin 4 → ℝ) ∈ xCorrelationBody24 ↔
      ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ a^2 ≤ C ∧ b^2 ≤ 4*C*(1-C) := by
  refine ⟨xPlaneCorrelationBody24_necessary a b, ?_⟩
  rintro ⟨C,h₀,h₁,h₂,h₃⟩
  exact xPlaneCorrelationBody24_sufficient a b C h₀ h₁ h₂ h₃

#print axioms xPlaneCorrelationBody24_iff
#print axioms xCorrelation_corner24
#print axioms xPlaneCorrelationNecessary24
#print axioms xPlaneCorrelationBody24_necessary
end ChenDokovic

namespace ChenDokovic
open Filter
open scoped Topology

theorem qCosineGenerator24_eq_old (a b c : ℝ) :
    qCosineGenerator24 a b c = xCorrelation24 a b c := by
  funext j
  fin_cases j <;> rfl

theorem qCosineHull24_eq_old : qCosineHull24 = xCorrelationBody24 := by
  unfold qCosineHull24 xCorrelationBody24
  congr 1
  ext v
  constructor
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    exact ⟨a,b,c,qCosineGenerator24_eq_old a b c⟩
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨(a,b,c),qCosineGenerator24_eq_old a b c⟩

abbrev QPlane24 := Fin 3 → Bool
noncomputable def qPlaneState24 (a b : ℝ) : Matrix QPlane24 QPlane24 ℂ :=
  qXState24 ![a,a,b,0]

theorem qPlaneState24_cone_iff (a b : ℝ) :
    qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔
      ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ a^2 ≤ C ∧ b^2 ≤ 4*C*(1-C) := by
  unfold qPlaneState24
  rw [qXState24_mem_iff_cosineHull,qCosineHull24_eq_old]
  exact xPlaneCorrelationBody24_iff a b

noncomputable def cdArcA24 (u : ℝ) : ℝ := 2*u/(1+u^2)
noncomputable def cdArcB24 (u : ℝ) : ℝ := 4*u*(1-u^2)/(1+u^2)^2

theorem cdArcA24_small (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) (1/4)) :
    cdArcA24 u ^ 2 < 1/2 := by
  have hp : 0 < 1+u^2 := by positivity
  have ha : cdArcA24 u < 1/2 := by
    unfold cdArcA24
    apply (div_lt_iff₀ hp).2
    nlinarith [hu.2,sq_nonneg u]
  have hz : 0 ≤ cdArcA24 u := by
    have h0 := hu.1
    unfold cdArcA24
    positivity
  have hh := (sq_lt_sq₀ hz (by norm_num : (0:ℝ)≤1/2)).2 ha
  nlinarith

theorem cdArcA24_large (u : ℝ) (hu : u ∈ Set.Ioo (1/2:ℝ) (3/4)) :
    1/2 < cdArcA24 u ^ 2 := by
  have hp : 0 < 1+u^2 := by positivity
  have ha : (4:ℝ)/5 < cdArcA24 u := by
    unfold cdArcA24
    apply (lt_div_iff₀ hp).2
    have hh : 0 < (2*u-1)*(2-u) := mul_pos (by linarith [hu.1]) (by linarith [hu.2])
    nlinarith
  have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤4/5) (by linarith : 0≤cdArcA24 u)).2 ha
  nlinarith

theorem cdArcA24_sq_lt_one (u : ℝ) (hu0 : 0<u) (hu1 : u<1) :
    cdArcA24 u ^ 2 < 1 := by
  have hp : 0 < 1+u^2 := by positivity
  have ha : cdArcA24 u < 1 := by
    unfold cdArcA24
    apply (div_lt_iff₀ hp).2
    nlinarith [sq_pos_of_ne_zero (show u-1≠0 by linarith)]
  have hz : 0 ≤ cdArcA24 u := by unfold cdArcA24; positivity
  exact (sq_lt_sq₀ hz zero_le_one).2 ha |>.trans_eq (by norm_num)

theorem cdArcB24_identity (u : ℝ) :
    cdArcB24 u ^ 2 = 4*cdArcA24 u ^ 2*(1-cdArcA24 u ^ 2) := by
  have h : (1+u^2)≠0 := (by positivity : 0<1+u^2).ne'
  unfold cdArcA24 cdArcB24
  field_simp
  <;> ring

theorem cdArcB24_pos (u : ℝ) (hu0 : 0<u) (hu1 : u<1) : 0<cdArcB24 u := by
  unfold cdArcB24
  exact div_pos (mul_pos (by positivity) (by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)])) (by positivity)

theorem cdArcB24_small_lt_one (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) (1/4)) :
    cdArcB24 u < 1 := by
  have hu1 : u<1 := by linarith [hu.2]
  have hb0 := cdArcB24_pos u hu.1 hu1
  have hb2 : cdArcB24 u ^ 2 < 1 := by
    rw [cdArcB24_identity]
    have h := sq_pos_of_ne_zero (show cdArcA24 u ^ 2-(1/2:ℝ)≠0 by
      linarith [cdArcA24_small u hu])
    nlinarith
  exact (sq_lt_sq₀ hb0.le zero_le_one).1 (by simpa using hb2)

theorem cdPlane_arc_left24 (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) (1/4)) :
    ∀ᶠ t in 𝓝 (0:ℝ), qPlaneState24 (cdArcA24 u) (cdArcB24 u+t) ∈
      multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  have hb1 := cdArcB24_small_lt_one u hu
  have hb0 := cdArcB24_pos u hu.1 (by linarith [hu.2])
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), cdArcB24 u+t < 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hb1)
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), -1 < cdArcB24 u+t :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt (by simpa using (show -1<cdArcB24 u by linarith))
  filter_upwards [h1,h2] with t ht ht'
  apply (qPlaneState24_cone_iff _ _).2
  refine ⟨1/2,by norm_num,by norm_num,(cdArcA24_small u hu).le,?_⟩
  have hsq : (cdArcB24 u+t)^2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤1+(cdArcB24 u+t) by linarith)
    nlinarith
  linarith only [hsq]

theorem cdPlane_arc_right24 (u : ℝ) (hu : u ∈ Set.Ioo (1/2:ℝ) (3/4)) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔ t<0) := by
  let a := cdArcA24 u
  let b := cdArcB24 u
  have hb : 0<b := cdArcB24_pos u (by linarith [hu.1]) (by linarith [hu.2])
  have ha : 1/2<a^2 := cdArcA24_large u hu
  have ha1 : a^2<1 := cdArcA24_sq_lt_one u (by linarith [hu.1]) (by linarith [hu.2])
  have hbi : b^2=4*a^2*(1-a^2) := cdArcB24_identity u
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 0<b+t :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt (by simpa using hb)
  filter_upwards [h] with t hbt hne
  rw [qPlaneState24_cone_iff]
  change (∃ C : ℝ, 0≤C ∧ C≤1 ∧ a^2≤C ∧ (b+t)^2≤4*C*(1-C)) ↔ t<0
  constructor
  · rintro ⟨C,hC0,hC1,hCa,hCb⟩
    by_contra! ht
    have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm hne)
    have hp := mul_nonneg (sub_nonneg.mpr hCa) (show 0≤C+a^2-1 by linarith)
    have hsq := (sq_lt_sq₀ hb.le hbt.le).2 (show b<b+t by linarith)
    nlinarith
  · intro ht
    refine ⟨a^2,sq_nonneg _,ha1.le,le_rfl,?_⟩
    rw [← hbi]
    exact (sq_le_sq₀ hbt.le hb.le).2 (by linarith)

#print axioms qPlaneState24_cone_iff
#print axioms cdPlane_arc_left24
#print axioms cdPlane_arc_right24
end ChenDokovic
namespace ChenDokovic
open Polynomial

abbrev CDArcPoly24 := Polynomial (Polynomial ℝ)

noncomputable def cdArcEval24 (u t : ℝ) : CDArcPoly24 →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom u) t

def CDArcRat24 (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (D : Polynomial ℝ) (P : CDArcPoly24),
    (∀ u, 0 < D.eval u) ∧ ∀ u t, cdArcEval24 u t P = D.eval u * f u t

theorem cdArcRat_const24 (z : ℝ) : CDArcRat24 (fun _ _ => z) := by
  refine ⟨1,C (C z),by simp,?_⟩
  intro u t
  simp [cdArcEval24]

theorem cdArcRat_add24 {f g : ℝ → ℝ → ℝ} (hf : CDArcRat24 f) (hg : CDArcRat24 g) :
    CDArcRat24 (fun u t => f u t+g u t) := by
  obtain ⟨D,P,hD,hP⟩ := hf
  obtain ⟨E,Q,hE,hQ⟩ := hg
  refine ⟨D*E, C E*P+C D*Q, fun u => by simpa using mul_pos (hD u) (hE u),?_⟩
  intro u t
  have hC (B : Polynomial ℝ) : cdArcEval24 u t (C B) = B.eval u := by simp [cdArcEval24]
  simp only [map_add,map_mul,hC,hP,hQ,eval_mul]
  ring

theorem cdArcRat_mul24 {f g : ℝ → ℝ → ℝ} (hf : CDArcRat24 f) (hg : CDArcRat24 g) :
    CDArcRat24 (fun u t => f u t*g u t) := by
  obtain ⟨D,P,hD,hP⟩ := hf
  obtain ⟨E,Q,hE,hQ⟩ := hg
  refine ⟨D*E, P*Q, fun u => by simpa using mul_pos (hD u) (hE u),?_⟩
  intro u t
  simp only [map_mul,eval_mul,hP,hQ]
  ring

theorem cdArcRat_A24 : CDArcRat24 (fun u _ => cdArcA24 u) := by
  refine ⟨1+X^2,C (C 2*X),fun u => by simp; positivity,?_⟩
  intro u t
  have h : 1+u^2 ≠ 0 := (by positivity : 0<1+u^2).ne'
  simp [cdArcEval24,cdArcA24]
  field_simp

theorem cdArcRat_Badd24 : CDArcRat24 (fun u t => cdArcB24 u+t) := by
  refine ⟨(1+X^2)^2,C (C 4*X*(1-X^2))+C ((1+X^2)^2)*X,
    fun u => by simp; positivity,?_⟩
  intro u t
  have h : 1+u^2 ≠ 0 := (by positivity : 0<1+u^2).ne'
  have hC (B : Polynomial ℝ) : cdArcEval24 u t (C B) = B.eval u := by simp [cdArcEval24]
  have hX : cdArcEval24 u t X = t := by simp [cdArcEval24]
  simp only [map_add,map_mul,hC,hX,eval_pow,eval_add,eval_one,eval_X,eval_sub,eval_C,eval_mul,cdArcB24]
  field_simp
  <;> ring

theorem cdArcRat_planeEntry24 (p : MultipartiteEntryIndex24 QPlane24) :
    CDArcRat24 (fun u t => multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)) p) := by
  classical
  rcases p with ⟨b,x,y⟩
  have hRe (z : ℝ) : (((1:ℂ)/8)*(z : ℂ)).re = (1/8)*z := by norm_num [Complex.mul_re,Complex.div_re]
  have hIm (z : ℝ) : (((1:ℂ)/8)*(z : ℂ)).im = 0 := by norm_num [Complex.mul_im,Complex.div_im]
  have hre : ((1:ℂ)/8).re = 1/8 := by norm_num [Complex.div_re]
  have him : ((1:ℂ)/8).im = 0 := by norm_num [Complex.div_im]
  by_cases hxy : x=y
  · cases b
    · simpa only [multiEntryCoord24,Bool.false_eq_true,if_false,qPlaneState24,qXState24,if_pos hxy,him] using
        cdArcRat_const24 0
    · simpa only [multiEntryCoord24,if_pos rfl,qPlaneState24,qXState24,if_pos hxy,hre] using
        cdArcRat_const24 (1/8)
  · by_cases hc : y=qComplement24 x
    · cases b
      · simpa only [multiEntryCoord24,Bool.false_eq_true,if_false,qPlaneState24,qXState24,if_neg hxy,if_pos hc,hIm] using
          cdArcRat_const24 0
      · simp only [multiEntryCoord24,if_pos rfl,qPlaneState24,qXState24,if_neg hxy,if_pos hc,hRe]
        generalize hj : qPairIndex24 x = j
        fin_cases j
        · exact cdArcRat_mul24 (cdArcRat_const24 (1/8)) cdArcRat_A24
        · exact cdArcRat_mul24 (cdArcRat_const24 (1/8)) cdArcRat_A24
        · exact cdArcRat_mul24 (cdArcRat_const24 (1/8)) cdArcRat_Badd24
        · simpa using cdArcRat_const24 0
    · cases b <;> simpa [multiEntryCoord24,qPlaneState24,qXState24,hxy,hc] using cdArcRat_const24 0

theorem cdArcRat_evalPoly24 {I : Type*} (f : I → ℝ → ℝ → ℝ)
    (hf : ∀ i, CDArcRat24 (f i)) (p : MvPolynomial I ℝ) :
    CDArcRat24 (fun u t => MvPolynomial.eval (fun i => f i u t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using cdArcRat_const24 a
  | add p q hp hq => simpa using cdArcRat_add24 hp hq
  | mul_X p i hp => simpa using cdArcRat_mul24 hp (hf i)

theorem cdArcRat_actual24 (p : MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ) :
    CDArcRat24 (fun u t => MvPolynomial.eval
      (multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))) p) :=
  cdArcRat_evalPoly24 _ cdArcRat_planeEntry24 p

#print axioms cdArcRat_actual24
end ChenDokovic

namespace ChenDokovic
open Polynomial

theorem splitLowest {R : Type*} [Semiring R] (p : Polynomial R) (hp : p ≠ 0) :
    ∃ q : Polynomial R, p = X ^ p.natTrailingDegree * q ∧
      q.coeff 0 = p.trailingCoeff ∧ q.coeff 0 ≠ 0 := by
  have hd : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.mpr fun d h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨q, hq⟩ := hd
  have hcoeff : q.coeff 0 = p.trailingCoeff := by
    unfold trailingCoeff
    have he := congrArg (fun r : Polynomial R => r.coeff (0 + p.natTrailingDegree)) hq
    change p.coeff (0 + p.natTrailingDegree) = (X ^ p.natTrailingDegree * q).coeff (0 + p.natTrailingDegree) at he
    rw [coeff_X_pow_mul] at he
    simpa only [zero_add] using he.symm
  exact ⟨q, hq, hcoeff, fun h => hp (trailingCoeff_eq_zero.mp (hcoeff.symm.trans h))⟩


open Filter
open scoped Topology
theorem signOfQuotient (q : Polynomial ℝ) (h : q.coeff 0 ≠ 0) :
    ∀ᶠ x in 𝓝 0, 0 < q.eval x * q.coeff 0 := by
  have h0 : q.eval 0 = q.coeff 0 := by simp [coeff_zero_eq_eval_zero]
  rcases lt_or_gt_of_ne h with hn | hp
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), q.eval x < 0 :=
      q.continuous.continuousAt.eventually_lt continuousAt_const (h0 ▸ hn)
    filter_upwards [hc] with x hx using mul_pos_of_neg_of_neg hx hn
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < q.eval x :=
      continuousAt_const.eventually_lt q.continuous.continuousAt (h0 ▸ hp)
    filter_upwards [hc] with x hx using mul_pos hx hp


end ChenDokovic
namespace ChenDokovic
open Polynomial
theorem avoid_all_roots {ι : Type*} [Finite ι] (A : ι → ℝ[X])
    (hA : ∀ i, A i ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i, (A i).eval t ≠ 0 := by
  classical
  have hf : (⋃ i, {t | IsRoot (A i) t}).Finite :=
    Set.finite_iUnion (fun i => finite_setOf_isRoot (hA i))
  have hi : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t, ht, hnot⟩ := hi.exists_notMem_finite hf
  refine ⟨t, ht, fun i h => hnot ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, h⟩


end ChenDokovic
namespace ChenDokovic
open Polynomial Filter
open scoped Topology

noncomputable def cdArcLead24 (P : CDArcPoly24) : Polynomial ℝ :=
  if P=0 then 1 else P.trailingCoeff

theorem cdArcLead24_ne (P : CDArcPoly24) : cdArcLead24 P ≠ 0 := by
  classical
  by_cases h : P=0 <;> simp [cdArcLead24,h,Polynomial.trailingCoeff_eq_zero]

theorem cdArcLead24_sign (P : CDArcPoly24) (u : ℝ) (hP : P≠0)
    (hu : (cdArcLead24 P).eval u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      0 < cdArcEval24 u t P * (t ^ P.natTrailingDegree * (cdArcLead24 P).eval u) := by
  classical
  obtain ⟨Q,hPQ,hQ,_⟩ := splitLowest P hP
  let q := Q.map (Polynomial.evalRingHom u)
  have hc : q.coeff 0 = (cdArcLead24 P).eval u := by simp [q,hQ,cdArcLead24,hP]
  have he (t : ℝ) : cdArcEval24 u t P = t^P.natTrailingDegree*q.eval t := by
    conv_lhs => rw [hPQ]
    simp [q,cdArcEval24,Polynomial.eval_map]
  filter_upwards [signOfQuotient q (by rwa [hc])] with t ht ht0
  rw [he,←hc]
  calc
    0 < (t^P.natTrailingDegree)^2*(q.eval t*q.coeff 0) :=
      mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ ht0)) ht
    _ = _ := by ring

theorem cdArcPolynomial_sign24 (f : ℝ → ℝ → ℝ) (D : Polynomial ℝ) (P : CDArcPoly24)
    (hD : ∀ u, 0 < D.eval u) (hf : ∀ u t, cdArcEval24 u t P = D.eval u*f u t)
    (u : ℝ) (hP : P≠0) (hu : (cdArcLead24 P).eval u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      0 < f u t * (t ^ P.natTrailingDegree * (cdArcLead24 P).eval u) := by
  filter_upwards [cdArcLead24_sign P u hP hu] with t ht ht0
  have hh := ht ht0
  rw [hf,mul_assoc] at hh
  exact (mul_pos_iff.mp hh).resolve_right (fun h => not_lt_of_ge (hD u).le h.1) |>.2

private theorem cdArc_nhds_both24 {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ x>0, p x ∧ p (-x) := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,by linarith, hb ?_, hb ?_⟩
  · rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<ε/2)]
    linarith
  · rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by linarith : 0<ε/2)]
    linarith

theorem cdNoFiniteOnArc24 {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ j, CDArcRat24 (f j))
    (hL : ∀ u ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ t in 𝓝 0, ∀ j, 0 ≤ f j u t)
    (hR : ∀ u ∈ Set.Ioo (1/2:ℝ) (3/4), ∀ᶠ t in 𝓝 0, t≠0 →
      ((∀ j, 0 ≤ f j u t) ↔ t<0)) : False := by
  classical
  choose D P hD hP using hf
  let A (j : ι) := cdArcLead24 (P j)
  obtain ⟨u,hu,huroot⟩ := avoid_all_roots A (fun j => cdArcLead24_ne (P j))
    (show (0:ℝ)<1/4 by norm_num)
  have hsign (w : ℝ) (hw : ∀ j, (A j).eval w ≠ 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, P j≠0 → t≠0 →
        0 < f j w t * (t^(P j).natTrailingDegree*(A j).eval w) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hz : P j=0
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hz))
    · filter_upwards [cdArcPolynomial_sign24 (f j) (D j) (P j) (hD j) (hP j) w hz (hw j)]
        with t ht _ hne using ht hne
  have ha : ∀ j, P j≠0 → Even (P j).natTrailingDegree := by
    intro j hj
    have H := (hsign u huroot).and (hL u hu)
    obtain ⟨x,hx,hpos,hneg⟩ := cdArc_nhds_both24 H
    have hp := hpos.1 j hj hx.ne'
    have hn := hneg.1 j hj (neg_ne_zero.mpr hx.ne')
    have hst1 := (mul_pos_iff.mp hp).resolve_right (fun hh => not_lt_of_ge (hpos.2 j) hh.1) |>.2
    have hst2 := (mul_pos_iff.mp hn).resolve_right (fun hh => not_lt_of_ge (hneg.2 j) hh.1) |>.2
    have hpow : 0 < x^(P j).natTrailingDegree := pow_pos hx _
    have hA : 0 < (A j).eval u :=
      (mul_pos_iff.mp hst1).resolve_right (fun hh => not_lt_of_ge hpow.le hh.1) |>.2
    rcases Nat.even_or_odd (P j).natTrailingDegree with he|ho
    · exact he
    · rw [ho.neg_pow] at hst2
      exact False.elim (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow.le) hA.le) hst2)
  obtain ⟨w,hw,hwroot⟩ := avoid_all_roots A (fun j => cdArcLead24_ne (P j))
    (show (1/2:ℝ)<3/4 by norm_num)
  obtain ⟨x,hx,hpos,hneg⟩ := cdArc_nhds_both24 ((hsign w hwroot).and (hR w hw))
  have hpass_neg : ∀ j, 0≤f j w (-x) :=
    (hneg.2 (neg_ne_zero.mpr hx.ne')).2 (neg_neg_of_pos hx)
  have hpass_pos : ∀ j, 0≤f j w x := by
    intro j
    by_cases hj : P j=0
    · have hh := hP j w x
      rw [hj,map_zero] at hh
      have h0 := (mul_eq_zero.mp hh.symm).resolve_left (hD j w).ne'
      simp [h0]
    · have hp := hpos.1 j hj hx.ne'
      have hn := hneg.1 j hj (neg_ne_zero.mpr hx.ne')
      rw [(ha j hj).neg_pow] at hn
      have hst := (mul_pos_iff.mp hn).resolve_right (fun hh => not_lt_of_ge (hpass_neg j) hh.1) |>.2
      exact ((mul_pos_iff.mp hp).resolve_right (fun hh => not_lt_of_ge hst.le hh.2)).1.le
  exact not_lt_of_ge hx.le ((hpos.2 hx.ne').1 hpass_pos)

#print axioms cdNoFiniteOnArc24
end ChenDokovic
namespace ChenDokovic
open Filter
open scoped Topology

theorem qComplement24_involutive : Function.Involutive qComplement24 := by
  intro x
  funext i
  simp [qComplement24]

theorem qPairIndex24_complement (x : QPlane24) :
    qPairIndex24 (qComplement24 x) = qPairIndex24 x := by
  have hh : qRep24 (qComplement24 x) = qRep24 x := by
    unfold qRep24
    rw [qComplement24_involutive x]
    cases hx : x 0 <;> simp [qComplement24,hx]
  unfold qPairIndex24
  rw [hh]

theorem qPlaneState24_hermitian (a b : ℝ) : (qPlaneState24 a b).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro x y
  unfold qPlaneState24 qXState24
  by_cases h : x=y
  · subst y
    norm_num [star_div₀]
  · by_cases hc : y=qComplement24 x
    · subst y
      have hh := qComplement24_involutive x
      rw [if_neg (Ne.symm h),if_pos hh.symm,if_neg h,if_pos rfl,qPairIndex24_complement]
      simp [star_div₀, mul_comm]
    · have hn : x ≠ qComplement24 y := by
        intro he
        exact hc ((congrArg qComplement24 he).trans (qComplement24_involutive y)).symm
      simp [h,Ne.symm h,hc,hn]

theorem noFiniteWeakPolynomialConjunction_threeQubitTrace24 :
    ¬ HasFiniteMultipartiteTraceTests24 (fun _ : Fin 3 => Bool) := by
  intro h
  obtain ⟨N,ps,hP⟩ := h
  let f (j : Fin N) (u t : ℝ) : ℝ :=
    MvPolynomial.eval (multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))) (ps j)
  have htest (u t : ℝ) :
      qPlaneState24 (cdArcA24 u) (cdArcB24 u+t) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)
        ↔ ∀ j, 0 ≤ f j u t := by
    have htr : (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)).trace = 1 :=
      qXState24_trace (![cdArcA24 u,cdArcA24 u,cdArcB24 u+t,0])
    have htr' (I : Fintype QPlane24) :
        @Matrix.trace QPlane24 ℂ I _ (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)) = 1 := by
      let I0 : Fintype QPlane24 :=
        @Pi.instFintype (Fin 3) (fun _ => Bool) (instDecidableEqFin 3) (Fin.fintype 3) (fun _ => Bool.fintype)
      have hI : I=I0 := Subsingleton.elim _ _
      exact (congrArg (fun K : Fintype QPlane24 =>
        @Matrix.trace QPlane24 ℂ K _ (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))) hI).trans htr
    exact hP (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)) (qPlaneState24_hermitian _ _) (htr' _)
  apply cdNoFiniteOnArc24 f (fun j => cdArcRat_actual24 (ps j))
  · intro u hu
    filter_upwards [cdPlane_arc_left24 u hu] with t ht using (htest u t).1 ht
  · intro u hu
    filter_upwards [cdPlane_arc_right24 u hu] with t ht hne
    exact (htest u t).symm.trans (ht hne)

#print axioms qPlaneState24_hermitian
#print axioms noFiniteWeakPolynomialConjunction_threeQubitTrace24
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix ComplexOrder

theorem qXState24_hermitian (c : Fin 4 → ℝ) : (qXState24 c).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro x y
  unfold qXState24
  by_cases h : x=y
  · subst y
    norm_num [star_div₀]
  · by_cases hc : y=qComplement24 x
    · subst y
      have hh := qComplement24_involutive x
      rw [if_neg (Ne.symm h),if_pos hh.symm,if_neg h,if_pos rfl,qPairIndex24_complement]
      simp [star_div₀, mul_comm]
    · have hn : x ≠ qComplement24 y := by
        intro he
        exact hc ((congrArg qComplement24 he).trans (qComplement24_involutive y)).symm
      simp [h,Ne.symm h,hc,hn]

theorem qXState24_mulVec (c : Fin 4 → ℝ) (v : QPlane24 → ℂ) (x : QPlane24) :
    (qXState24 c *ᵥ v) x = ((1:ℂ)/8) * (v x + (c (qPairIndex24 x) : ℂ) * v (qComplement24 x)) := by
  classical
  unfold Matrix.mulVec dotProduct qXState24
  have hne := qComplement24_ne x
  have h (y : QPlane24) :
      (if x=y then (1:ℂ)/8 else if y=qComplement24 x then ((1:ℂ)/8)*(c (qPairIndex24 x) : ℂ) else 0) * v y =
      (if y=x then ((1:ℂ)/8)*v x else 0) +
      (if y=qComplement24 x then ((1:ℂ)/8)*(c (qPairIndex24 x) : ℂ)*v (qComplement24 x) else 0) := by
    by_cases hxy : y=x
    · subst y; simp [hne]
    · by_cases hy : y=qComplement24 x
      · subst y
        simp [hne,Ne.symm hne]
      · simp [hxy,Ne.symm hxy,hy]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem qXState24_quadratic_re (c : Fin 4 → ℝ) (v : QPlane24 → ℂ) :
    8*(star v ⬝ᵥ (qXState24 c *ᵥ v)).re =
      ∑ x, (‖v x‖^2 + c (qPairIndex24 x) * (star (v x)*v (qComplement24 x)).re) := by
  classical
  have hdiag (x : QPlane24) : (star (v x)*v x).re = ‖v x‖^2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h8 (z : ℂ) : (((1:ℂ)/8)*z).re = (1/8)*z.re := by
    norm_num [Complex.mul_re,Complex.div_re]
  unfold dotProduct
  rw [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.star_apply,qXState24_mulVec]
  rw [show star (v x)*(((1:ℂ)/8)*(v x+(c (qPairIndex24 x):ℂ)*v (qComplement24 x))) =
      ((1:ℂ)/8)*(star (v x)*v x+(c (qPairIndex24 x):ℂ)*(star (v x)*v (qComplement24 x))) by ring]
  rw [h8]
  simp only [Complex.add_re,hdiag,Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem qXState24_posDef (c : Fin 4 → ℝ) (hc : ∀ j, |c j|<1) : (qXState24 c).PosDef := by
  classical
  have hHerm := qXState24_hermitian c
  refine ⟨hHerm, fun v hv => ?_⟩
  apply RCLike.pos_iff.mpr
  refine ⟨?_, ?_⟩
  · let W (x : QPlane24) := |c (qPairIndex24 x)|
    let f (x : QPlane24) := ‖v x‖^2
    have hf (x : QPlane24) : 0≤f x := sq_nonneg _
    have hw (x : QPlane24) : 0≤W x := abs_nonneg _
    have hcomp (x : QPlane24) : W (qComplement24 x) = W x := by simp [W,qPairIndex24_complement]
    have h₁ (x : QPlane24) : -(W x*((f x+f (qComplement24 x))/2)) ≤
        c (qPairIndex24 x)*(star (v x)*v (qComplement24 x)).re := by
      let z : ℂ := star (v x)*v (qComplement24 x)
      have hnorm : ‖z‖ ≤ (f x+f (qComplement24 x))/2 := by
        dsimp only [z,f]
        rw [norm_mul,norm_star]
        nlinarith [sq_nonneg (‖v x‖-‖v (qComplement24 x)‖)]
      have ha : |c (qPairIndex24 x) * z.re| ≤ W x * ((f x+f (qComplement24 x))/2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm z).trans hnorm) (hw x)
      exact (neg_le_neg ha).trans (neg_abs_le _)
    have hCompSum : (∑ x, W x * f (qComplement24 x)) = ∑ x, W x*f x := by
      let E : QPlane24 ≃ QPlane24 := qComplement24_involutive.toPerm qComplement24
      simpa only [E, Function.Involutive.coe_toPerm, hcomp] using Equiv.sum_comp E (fun x => W x*f x)
    have hLower :
        (∑ x, (f x-W x*f x)) ≤
          ∑ x, (f x + c (qPairIndex24 x)*(star (v x)*v (qComplement24 x)).re) := by
      calc
        _ = ∑ x, (f x-W x*((f x+f (qComplement24 x))/2)) := by
          simp only [Finset.sum_sub_distrib, ← mul_div_assoc, mul_add, ← Finset.sum_div,
            Finset.sum_add_distrib,hCompSum]
          ring
        _ ≤ _ := Finset.sum_le_sum (fun x _ => by linarith [h₁ x])
    have hPos : 0 < ∑ x, (f x-W x*f x) := by
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
      apply Finset.sum_pos'
      · intro y _
        have hW : W y ≤ 1 := (hc _).le
        nlinarith only [mul_nonneg (sub_nonneg.mpr hW) (hf y)]
      · refine ⟨x,Finset.mem_univ _,?_⟩
        have hW : W x < 1 := hc _
        have hv' : 0<f x := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa using hx))
        nlinarith only [mul_pos (sub_pos.mpr hW) hv']
    have hFull := hPos.trans_le hLower
    have he := qXState24_quadratic_re c v
    change 0 < (star v ⬝ᵥ (qXState24 c *ᵥ v)).re
    change 0 < ∑ x,(‖v x‖^2+c (qPairIndex24 x)*(star (v x)*v (qComplement24 x)).re) at hFull
    linarith
  · exact hHerm.im_star_dotProduct_mulVec_self v

#print axioms qXState24_posDef
end ChenDokovic
namespace ChenDokovic
open scoped BigOperators Matrix ComplexOrder

def qFlipCut24 (S : Finset (Fin 3)) (x : QPlane24) : QPlane24 :=
  fun i => if i∈S then !(x i) else x i

theorem qFlipCut24_involutive (S : Finset (Fin 3)) : Function.Involutive (qFlipCut24 S) := by
  intro x
  funext i
  by_cases hi : i∈S <;> simp [qFlipCut24,hi]

theorem qFlipCut24_complement (S : Finset (Fin 3)) (x : QPlane24) :
    qFlipCut24 S (qComplement24 x) = qComplement24 (qFlipCut24 S x) := by
  funext i
  by_cases hi : i∈S <;> simp [qFlipCut24,qComplement24,hi]

theorem qLower24_pair_rep : ∀ x : QPlane24, qLowerIndex24 (qPairIndex24 x) = qRep24 x := by
  decide

def qPairCut24 (S : Finset (Fin 3)) (j : Fin 4) : Fin 4 :=
  qPairIndex24 (qFlipCut24 S (qLowerIndex24 j))

theorem qPairCut24_pair (S : Finset (Fin 3)) (x : QPlane24) :
    qPairCut24 S (qPairIndex24 x) = qPairIndex24 (qFlipCut24 S x) := by
  unfold qPairCut24
  rw [qLower24_pair_rep]
  unfold qRep24
  split_ifs
  · rw [qFlipCut24_complement,qPairIndex24_complement]
  · rfl

theorem qPairCut24_involutive (S : Finset (Fin 3)) : Function.Involutive (qPairCut24 S) := by
  intro j
  unfold qPairCut24 at *
  change qPairCut24 S (qPairIndex24 (qFlipCut24 S (qLowerIndex24 j))) = j
  rw [qPairCut24_pair,qFlipCut24_involutive,qPairIndex24_lower]

def qTransposeRow24 (S : Finset (Fin 3)) (x y : QPlane24) : QPlane24 :=
  fun i => if i∈S then y i else x i

def qPartialTranspose24 (S : Finset (Fin 3)) (M : Matrix QPlane24 QPlane24 ℂ) :
    Matrix QPlane24 QPlane24 ℂ :=
  fun x y => M (qTransposeRow24 S x y) (qTransposeRow24 S y x)

theorem qTransposeRow24_diag_iff (S : Finset (Fin 3)) (x y : QPlane24) :
    qTransposeRow24 S x y = qTransposeRow24 S y x ↔ x=y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    by_cases hb : i ∈ S
    · exact (by simpa [qTransposeRow24,hb] using hi : y i=x i).symm
    · simpa [qTransposeRow24,hb] using hi
  · rintro rfl
    rfl

theorem qTransposeRow24_complement_iff (S : Finset (Fin 3)) (x y : QPlane24) :
    qTransposeRow24 S y x = qComplement24 (qTransposeRow24 S x y) ↔ y=qComplement24 x := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    by_cases hb : i∈S
    · have he : x i = !(y i) := by simpa [qTransposeRow24,qComplement24,hb] using hi
      simpa [qComplement24,he]
    · simpa [qTransposeRow24,qComplement24,hb] using hi
  · rintro rfl
    funext i
    by_cases hb : i∈S <;> simp [qTransposeRow24,qComplement24,hb]

theorem qPartialTranspose24_XState (S : Finset (Fin 3)) (c : Fin 4 → ℝ) :
    qPartialTranspose24 S (qXState24 c) = qXState24 (fun j => c (qPairCut24 S j)) := by
  classical
  ext x y
  unfold qPartialTranspose24 qXState24
  simp only [qTransposeRow24_diag_iff,qTransposeRow24_complement_iff]
  by_cases he : x=y
  · simp [he]
  · by_cases hc : y=qComplement24 x
    · subst y
      simp only [if_neg he,if_pos rfl,qPairCut24_pair]
      rfl
    · simp [he,hc]

theorem qXState24_strictPPT (c : Fin 4 → ℝ) (hc : ∀ j, |c j|<1) :
    (qXState24 c).PosDef ∧ ∀ S : Finset (Fin 3), (qPartialTranspose24 S (qXState24 c)).PosDef := by
  refine ⟨qXState24_posDef c hc,fun S => ?_⟩
  rw [qPartialTranspose24_XState]
  exact qXState24_posDef _ (fun j => hc _)

#print axioms qPairCut24_involutive
#print axioms qPartialTranspose24_XState
#print axioms qXState24_strictPPT
end ChenDokovic
namespace ChenDokovic
open Filter
open scoped Topology Matrix ComplexOrder

theorem cdArcB24_lt_one_of_off_center (u : ℝ) (hu0 : 0<u) (hu1 : u<1)
    (hc : cdArcA24 u ^ 2 ≠ 1/2) : cdArcB24 u < 1 := by
  have hb0 := cdArcB24_pos u hu0 hu1
  have hb2 : cdArcB24 u ^ 2 < 1 := by
    rw [cdArcB24_identity]
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
    nlinarith
  exact (sq_lt_sq₀ hb0.le zero_le_one).1 (by simpa using hb2)

theorem qPlaneState24_strictPPT (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) :
    (qPlaneState24 a b).PosDef ∧
    ∀ S : Finset (Fin 3), (qPartialTranspose24 S (qPlaneState24 a b)).PosDef := by
  unfold qPlaneState24
  apply qXState24_strictPPT
  intro j
  fin_cases j <;> simpa

theorem cdPlane_arc_strictPPT24 (u : ℝ) (hu0 : 0<u) (hu1 : u<1)
    (hc : cdArcA24 u^2 ≠ 1/2) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)).PosDef ∧
      ∀ S : Finset (Fin 3), (qPartialTranspose24 S (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))).PosDef := by
  have ha0 : 0 ≤ cdArcA24 u := by unfold cdArcA24; positivity
  have ha : |cdArcA24 u|<1 := by
    rw [abs_of_nonneg ha0]
    exact (sq_lt_sq₀ ha0 zero_le_one).1 (by simpa using cdArcA24_sq_lt_one u hu0 hu1)
  have hb1 := cdArcB24_lt_one_of_off_center u hu0 hu1 hc
  have hb0 := cdArcB24_pos u hu0 hu1
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), cdArcB24 u+t < 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hb1)
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), -1 < cdArcB24 u+t :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt (by simpa using (show -1<cdArcB24 u by linarith))
  filter_upwards [h1,h2] with t ht ht'
  exact qPlaneState24_strictPPT _ _ ha (abs_lt.mpr ⟨ht',ht⟩)

def HasFiniteThreeQubitStrictPPTTests24 : Prop :=
  ∃ (N : ℕ) (ps : Fin N → MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ),
    ∀ (M : Matrix QPlane24 QPlane24 ℂ), M.trace=1 → M.PosDef →
      (∀ S : Finset (Fin 3), (qPartialTranspose24 S M).PosDef) →
      (M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔
        ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

theorem noFiniteWeakPolynomialConjunction_threeQubitStrictPPT24 :
    ¬ HasFiniteThreeQubitStrictPPTTests24 := by
  rintro ⟨N,ps,hP⟩
  let f (j : Fin N) (u t : ℝ) : ℝ :=
    MvPolynomial.eval (multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))) (ps j)
  have htest (u t : ℝ) (hp : (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)).PosDef)
      (hpt : ∀ S : Finset (Fin 3),
        (qPartialTranspose24 S (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))).PosDef) :
      qPlaneState24 (cdArcA24 u) (cdArcB24 u+t) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)
        ↔ ∀ j, 0 ≤ f j u t :=
    hP _ (qXState24_trace _) hp hpt
  apply cdNoFiniteOnArc24 f (fun j => cdArcRat_actual24 (ps j))
  · intro u hu
    have hpos := cdPlane_arc_strictPPT24 u hu.1 (by linarith [hu.2])
      (cdArcA24_small u hu).ne
    filter_upwards [cdPlane_arc_left24 u hu,hpos] with t ht hp
    exact (htest u t hp.1 hp.2).1 ht
  · intro u hu
    have hpos := cdPlane_arc_strictPPT24 u (by linarith [hu.1]) (by linarith [hu.2])
      (cdArcA24_large u hu).ne'
    filter_upwards [cdPlane_arc_right24 u hu,hpos] with t ht hp hne
    exact (htest u t hp.1 hp.2).symm.trans (ht hne)

def HasFiniteThreeQubitPDTests24 : Prop :=
  ∃ (N : ℕ) (ps : Fin N → MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ),
    ∀ (M : Matrix QPlane24 QPlane24 ℂ), M.trace=1 → M.PosDef →
      (M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔
        ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

theorem noFiniteWeakPolynomialConjunction_threeQubitPD24 :
    ¬ HasFiniteThreeQubitPDTests24 := by
  rintro ⟨N,ps,h⟩
  exact noFiniteWeakPolynomialConjunction_threeQubitStrictPPT24 ⟨N,ps,fun M htr hp _ => h M htr hp⟩

#print axioms cdPlane_arc_strictPPT24
#print axioms noFiniteWeakPolynomialConjunction_threeQubitStrictPPT24
#print axioms noFiniteWeakPolynomialConjunction_threeQubitPD24
end ChenDokovic
