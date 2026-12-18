import ThreeQubitAllCut24
import MultipartiteDensity24

namespace ChenDokovic
open Function
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder Matrix

noncomputable section

local instance {Q : Type*} : DecidableEq Q := fun a b => Classical.propDecidable (a=b)

variable {P : Type*} [Fintype P] {X Y : P → Type*}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (Y i)] [∀ i, Nonempty (Y i)]

def multiCutSwap24 (S : Finset P) (x y : (i : P) → X i) : (i : P) → X i :=
  fun i => if i ∈ S then y i else x i

def multiPartialTranspose24 (S : Finset P)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    Matrix ((i : P) → X i) ((i : P) → X i) ℂ :=
  fun x y => M (multiCutSwap24 S x y) (multiCutSwap24 S y x)

lemma localIndexMap24_cutSwap (e : (i : P) → X i ↪ Y i)
    (S : Finset P) (x y : (i : P) → X i) :
    localIndexMap24 e (multiCutSwap24 S x y) =
      multiCutSwap24 S (localIndexMap24 e x) (localIndexMap24 e y) := by
  funext i
  by_cases h : i ∈ S <;> simp [localIndexMap24,multiCutSwap24,h]

lemma multiCutSwap24_twice (S : Finset P) (x y : (i : P) → X i) :
    multiCutSwap24 S (multiCutSwap24 S x y) (multiCutSwap24 S y x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [multiCutSwap24,h]

lemma multiCutSwap24_eq_iff (S : Finset P) (x y : (i : P) → X i) :
    multiCutSwap24 S x y = multiCutSwap24 S y x ↔ x=y := by
  constructor
  · intro h
    calc
      x = multiCutSwap24 S (multiCutSwap24 S x y) (multiCutSwap24 S y x) :=
        (multiCutSwap24_twice S x y).symm
      _ = multiCutSwap24 S (multiCutSwap24 S y x) (multiCutSwap24 S x y) := by rw [h]
      _ = y := multiCutSwap24_twice S y x
  · rintro rfl
    rfl

theorem localEmbed24_partialTranspose (e : (i : P) → X i ↪ Y i)
    (S : Finset P) (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    multiPartialTranspose24 S (localEmbed24 e M) =
      localEmbed24 e (multiPartialTranspose24 S M) := by
  classical
  apply Matrix.ext
  intro x y
  by_cases hx : x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e)
  · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := hx
    simp only [multiPartialTranspose24, ← localIndexMap24_cutSwap]
    rw [show localEmbed24 e M (localIndexMap24 e (multiCutSwap24 S u v))
        (localIndexMap24 e (multiCutSwap24 S v u)) =
        M (multiCutSwap24 S u v) (multiCutSwap24 S v u) by
      simp [localEmbed24,leftInverse_invFun (localIndexMap24_injective e) _]]
    simp [localEmbed24,multiPartialTranspose24,leftInverse_invFun (localIndexMap24_injective e) _]
  · have hn : ¬(multiCutSwap24 S x y ∈ Set.range (localIndexMap24 e) ∧
        multiCutSwap24 S y x ∈ Set.range (localIndexMap24 e)) := by
      rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      apply hx
      refine ⟨⟨multiCutSwap24 S u v,?_⟩,⟨multiCutSwap24 S v u,?_⟩⟩
      · rw [localIndexMap24_cutSwap,hu,hv,multiCutSwap24_twice]
      · rw [localIndexMap24_cutSwap,hu,hv,multiCutSwap24_twice]
    simp only [multiPartialTranspose24,localEmbed24,if_neg hx,if_neg hn]

theorem localComplement24_partialTranspose (e : (i : P) → X i ↪ Y i) (S : Finset P) :
    multiPartialTranspose24 S (localComplement24 e) = localComplement24 e := by
  classical
  apply Matrix.ext
  intro x y
  by_cases h : x=y
  · subst y
    have hh : multiCutSwap24 S x x = x := by funext i; simp [multiCutSwap24]
    simp [multiPartialTranspose24,hh]
  · simp [multiPartialTranspose24,localComplement24_entry,multiCutSwap24_eq_iff,h]

theorem localTraceFill24_partialTranspose (e : (i : P) → X i ↪ Y i) (S : Finset P)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) :
    multiPartialTranspose24 S (localTraceFill24 e M) =
      localTraceFill24 e (multiPartialTranspose24 S M) := by
  have hadd {A B : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ} :
      multiPartialTranspose24 S (A+B) = multiPartialTranspose24 S A + multiPartialTranspose24 S B := rfl
  have hsmul (r : ℂ) (A : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ) :
      multiPartialTranspose24 S (r • A) = r • multiPartialTranspose24 S A := rfl
  simp only [localTraceFill24,hadd,hsmul,
    localEmbed24_partialTranspose,localComplement24_partialTranspose]

lemma localEmbed24_mulVec_restrict (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (v : ((i : P) → Y i) → ℂ) (x : (i : P) → X i) :
    (localEmbed24 e M *ᵥ v) (localIndexMap24 e x) =
      (M *ᵥ (v ∘ localIndexMap24 e)) x := by
  classical
  let E := localIndexMap24 e
  unfold Matrix.mulVec dotProduct
  have himg : Finset.univ.filter (fun y => y ∈ Set.range E) = Finset.univ.image E := by
    ext y; simp
  change ∑ y, localEmbed24 e M (E x) y * v y = _
  simp only [localEmbed24,E, and_iff_right (show localIndexMap24 e x ∈ Set.range (localIndexMap24 e) from ⟨x,rfl⟩),
    leftInverse_invFun (localIndexMap24_injective e) _]
  simp_rw [ite_mul,zero_mul]
  change (∑ y, if y ∈ Set.range E then M x (invFun E y) * v y else 0) = _
  rw [← Finset.sum_filter,himg,Finset.sum_image (fun _ _ _ _ h => localIndexMap24_injective e h)]
  apply Finset.sum_congr rfl
  intro y _
  rw [leftInverse_invFun (localIndexMap24_injective e) _]
  rfl

lemma localEmbed24_quadratic (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (v : ((i : P) → Y i) → ℂ) :
    star v ⬝ᵥ (localEmbed24 e M *ᵥ v) =
      star (v ∘ localIndexMap24 e) ⬝ᵥ (M *ᵥ (v ∘ localIndexMap24 e)) := by
  classical
  let E := localIndexMap24 e
  have hz (y) (hy : y ∉ Set.range E) : (localEmbed24 e M *ᵥ v) y = 0 := by
    simp [Matrix.mulVec, dotProduct,localEmbed24,E,hy]
  have he (y) : (star v) y * (localEmbed24 e M *ᵥ v) y =
    if y ∈ Set.range E then (star v) y * (localEmbed24 e M *ᵥ v) y else 0 := by
    by_cases hy : y ∈ Set.range E <;> simp [hy,hz y]
  unfold dotProduct
  rw [Finset.sum_congr rfl (fun y _ => he y), ← Finset.sum_filter]
  have himg : Finset.univ.filter (fun y => y ∈ Set.range E) = Finset.univ.image E := by
    ext y; simp
  rw [himg,Finset.sum_image (fun _ _ _ _ h => localIndexMap24_injective e h)]
  apply Finset.sum_congr rfl
  intro y _
  rw [localEmbed24_mulVec_restrict]
  rfl

lemma localComplement24_diagonal (e : (i : P) → X i ↪ Y i) :
    localComplement24 e =
      Matrix.diagonal (fun y => if y ∈ Set.range (localIndexMap24 e) then 0 else 1) := by
  classical
  apply Matrix.ext
  intro x y
  by_cases h : x=y
  · subst y
    by_cases hy : x ∈ Set.range (localIndexMap24 e)
    · rw [localComplement24_entry,if_neg (fun h => h.2 hy),Matrix.diagonal_apply_eq,if_pos hy]
    · rw [localComplement24_entry,if_pos ⟨rfl,hy⟩,Matrix.diagonal_apply_eq,if_neg hy]
  · simp [localComplement24_entry,h]

lemma localComplement24_quadratic_re (e : (i : P) → X i ↪ Y i)
    (v : ((i : P) → Y i) → ℂ) :
    (star v ⬝ᵥ (localComplement24 e *ᵥ v)).re =
      ∑ y, if y ∈ Set.range (localIndexMap24 e) then 0 else ‖v y‖^2 := by
  classical
  rw [localComplement24_diagonal,dotProduct,Complex.re_sum]
  simp_rw [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ Set.range (localIndexMap24 e)
  · simp [hy]
  · simp [hy,Complex.normSq_eq_norm_sq,← Complex.normSq_eq_conj_mul_self]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem localAffineEmbedding_posDef24 (e : (i : P) → X i ↪ Y i)
    (t b : ℝ) (ht : 0 < t) (hb : 0 < b)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) (hM : M.PosDef) :
    ((t:ℂ) • localEmbed24 e M + (b:ℂ) • localComplement24 e).PosDef := by
  classical
  let A := (t:ℂ) • localEmbed24 e M + (b:ℂ) • localComplement24 e
  have hHerm : A.IsHermitian := by
    have hC : (localComplement24 e).IsHermitian := by
      rw [localComplement24_identity_sub]
      exact Matrix.isHermitian_one.sub (localEmbed24_hermitian e 1 Matrix.isHermitian_one)
    change Aᴴ = A
    have hE : (localEmbed24 e M)ᴴ = localEmbed24 e M := localEmbed24_hermitian e M hM.isHermitian
    have hC' : (localComplement24 e)ᴴ = localComplement24 e := hC
    simp [A,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hE,hC']
  refine ⟨hHerm,fun v hv => RCLike.pos_iff.mpr ⟨?_,hHerm.im_star_dotProduct_mulVec_self v⟩⟩
  change 0 < (star v ⬝ᵥ (A *ᵥ v)).re
  have hform :
      (star v ⬝ᵥ (A *ᵥ v)).re =
        t * (star (v ∘ localIndexMap24 e) ⬝ᵥ (M *ᵥ (v ∘ localIndexMap24 e))).re +
        b * (∑ y, if y ∈ Set.range (localIndexMap24 e) then 0 else ‖v y‖^2) := by
    simp [A,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      localEmbed24_quadratic,localComplement24_quadratic_re,Complex.mul_re]
  rw [hform]
  have hs : 0 ≤ ∑ y, if y ∈ Set.range (localIndexMap24 e) then (0:ℝ) else ‖v y‖^2 := by
    exact Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity)
  by_cases hV : v ∘ localIndexMap24 e = 0
  · rw [hV]
    simp only [star_zero,zero_dotProduct,Complex.zero_re,mul_zero,zero_add]
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hv
    have hyo : y ∉ Set.range (localIndexMap24 e) := by
      rintro ⟨x,rfl⟩
      exact hy (congrFun hV x)
    apply mul_pos hb
    have hs' := Finset.single_le_sum (fun j _ => by dsimp only; split_ifs <;> positivity)
      (Finset.mem_univ y) (f := fun y => if y ∈ Set.range (localIndexMap24 e) then (0:ℝ) else ‖v y‖^2)
    exact (show 0 < if y ∈ Set.range (localIndexMap24 e) then (0:ℝ) else ‖v y‖^2 by
      rw [if_neg hyo]; exact sq_pos_of_pos (norm_pos_iff.mpr hy)).trans_le hs'
  · exact add_pos_of_pos_of_nonneg (mul_pos ht (hM.re_dotProduct_pos hV)) (mul_nonneg hb.le hs)

theorem localTraceFill24_posDef (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) (hM : M.PosDef) :
    (localTraceFill24 e M).PosDef := by
  unfold localTraceFill24
  apply localAffineEmbedding_posDef24 e _ _ _ _ M hM
  · exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  · exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)


def groupedCutTensor24 (S : Finset P)
    (u : ((i : {i // i ∈ S}) → X i) → ℂ)
    (v : ((i : {i // i ∉ S}) → X i) → ℂ) (x : (i : P) → X i) : ℂ :=
  u (fun i => x i) * v (fun i => x i)

inductive groupedCutCone24 (S : Finset P) (X : P → Type*) :
    Matrix ((i : P) → X i) ((i : P) → X i) ℂ → Prop
  | zero : groupedCutCone24 S X 0
  | add {A B} : groupedCutCone24 S X A → groupedCutCone24 S X B → groupedCutCone24 S X (A+B)
  | scale {A} (r : ℝ) : 0 ≤ r → groupedCutCone24 S X A → groupedCutCone24 S X ((r:ℂ) • A)
  | product (u : ((i : {i // i ∈ S}) → X i) → ℂ) (v : ((i : {i // i ∉ S}) → X i) → ℂ) :
      groupedCutCone24 S X (cutRankOne (groupedCutTensor24 S u v))

theorem groupedCutCone24_full {S : Finset P} {M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ}
    (hM : M ∈ multiSeparableCone24 X) : groupedCutCone24 S X M := by
  classical
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem A hA =>
    obtain ⟨u,c,hc,rfl⟩ := hA
    apply groupedCutCone24.scale c hc
    letI FI : Fintype {i : P // i ∈ S} := Fintype.ofFinite _
    letI FJ : Fintype {i : P // i ∉ S} := Fintype.ofFinite _
    have hsplit : tensorCoordinates24 u =
        groupedCutTensor24 S (fun x => ∏ i : {i // i ∈ S}, u i (x i)) (fun x => ∏ i : {i // i ∉ S}, u i (x i)) := by
      funext x
      unfold groupedCutTensor24 tensorCoordinates24
      have hleft := Finset.prod_subtype (p := fun i => i ∈ S) (F := FI)
        (Finset.univ.filter (fun i => i ∈ S)) (fun i => by simp) (fun i => u i (x i))
      have hright := Finset.prod_subtype (p := fun i => i ∉ S) (F := FJ)
        (Finset.univ.filter (fun i => i ∉ S)) (fun i => by simp) (fun i => u i (x i))
      dsimp only
      rw [← hleft,← hright]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)
        (fun i => u i (x i))).symm
    change groupedCutCone24 S X (cutRankOne (tensorCoordinates24 u))
    rw [hsplit]
    exact .product _ _
  | zero => exact .zero
  | add A B _ _ hA hB => exact .add hA hB

def extendCutSide24 {W : Type*} {A B : W → Type*} [∀ i, Nonempty (A i)]
    (e : (i : W) → A i ↪ B i) (f : ((i : W) → A i) → ℂ) (y : (i : W) → B i) : ℂ :=
  if ∀ i, y i ∈ Set.range (e i) then f (fun i => invFun (e i) (y i)) else 0

theorem localEmbed24_rankOne_cut (e : (i : P) → X i ↪ Y i)
    (S : Finset P) (u : ((i : {i // i ∈ S}) → X i) → ℂ)
    (v : ((i : {i // i ∉ S}) → X i) → ℂ) :
    localEmbed24 e (cutRankOne (groupedCutTensor24 S u v)) =
    cutRankOne (groupedCutTensor24 S
      (extendCutSide24 (fun i : {i // i ∈ S} => e i) u)
      (extendCutSide24 (fun i : {i // i ∉ S} => e i) v)) := by
  classical
  let f := groupedCutTensor24 S (extendCutSide24 (fun i : {i // i ∈ S} => e i) u)
      (extendCutSide24 (fun i : {i // i ∉ S} => e i) v)
  have hval (x : (i:P) → X i) : f (localIndexMap24 e x) = groupedCutTensor24 S u v x := by
    have hleft : ∀ i : {i // i ∈ S}, (localIndexMap24 e x) i ∈ Set.range (e i) :=
      fun i => ⟨x i,rfl⟩
    have hright : ∀ i : {i // i ∉ S}, (localIndexMap24 e x) i ∈ Set.range (e i) :=
      fun i => ⟨x i,rfl⟩
    simp only [f,groupedCutTensor24,extendCutSide24,localIndexMap24,if_pos (show ∀ i : {i // i ∈ S}, e i (x i) ∈ Set.range (e i) from hleft),if_pos (show ∀ i : {i // i ∉ S}, e i (x i) ∈ Set.range (e i) from hright)]
    congr 1 <;> congr 1 <;> funext i <;> exact leftInverse_invFun (e i).injective (x i)
  have hzero (y : (i:P) → Y i) (hy : y ∉ Set.range (localIndexMap24 e)) : f y = 0 := by
    have hh : ¬ ∀ i, y i ∈ Set.range (e i) := fun h => hy ((localIndexMap24_range e y).2 h)
    push_neg at hh
    obtain ⟨i,hi⟩ := hh
    by_cases hS : i ∈ S
    · have hn : ¬ ∀ k : {k // k ∈ S}, y k ∈ Set.range (e k) := fun h => hi (h ⟨i,hS⟩)
      simp only [f,groupedCutTensor24,extendCutSide24,if_neg hn,zero_mul]
    · have hn : ¬ ∀ k : {k // k ∉ S}, y k ∈ Set.range (e k) := fun h => hi (h ⟨i,hS⟩)
      simp only [f,groupedCutTensor24,extendCutSide24,if_neg hn,mul_zero]
  change _ = cutRankOne f
  apply Matrix.ext
  intro x y
  by_cases h : x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e)
  · obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := h
    have hh : localIndexMap24 e p ∈ Set.range (localIndexMap24 e) ∧
        localIndexMap24 e q ∈ Set.range (localIndexMap24 e) := ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩
    simp only [localEmbed24,if_pos hh,cutRankOne,leftInverse_invFun (localIndexMap24_injective e) _,
      hval]
  · rw [localEmbed24,if_neg h]
    rcases not_and_or.mp h with hx | hy
    · simp [cutRankOne,hzero _ hx]
    · simp [cutRankOne,hzero _ hy]

theorem localEmbed24_groupedCone (e : (i : P) → X i ↪ Y i) (S : Finset P)
    {M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ}
    (hM : groupedCutCone24 S X M) : groupedCutCone24 S Y (localEmbed24 e M) := by
  classical
  induction hM with
  | zero =>
    convert groupedCutCone24.zero using 1
    apply Matrix.ext
    intro x y
    simp [localEmbed24]
  | @add A B hA hB ihA ihB =>
    have he : localEmbed24 e (A + B) = localEmbed24 e A + localEmbed24 e B := by
      apply Matrix.ext
      intro x y
      simp only [localEmbed24,Matrix.add_apply]
      split_ifs <;> simp
    rw [he]
    exact .add ihA ihB
  | @scale A r hr hA ih =>
    have he : localEmbed24 e ((r:ℂ) • A) = (r:ℂ) • localEmbed24 e A := by
      apply Matrix.ext
      intro x y
      simp only [localEmbed24,Matrix.smul_apply]
      split_ifs <;> simp
    rw [he]
    exact .scale r hr ih
  | product u v =>
    rw [localEmbed24_rankOne_cut]
    exact .product _ _

theorem localTraceFill24_groupedCone (e : (i : P) → X i ↪ Y i) (S : Finset P)
    {M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ}
    (hM : groupedCutCone24 S X M) : groupedCutCone24 S Y (localTraceFill24 e M) := by
  unfold localTraceFill24
  exact .add (.scale _ (by positivity) (localEmbed24_groupedCone e S hM))
    (.scale _ (by positivity) (groupedCutCone24_full (localComplement_cone24 e)))


section BaseAndAncillas

lemma qFixedCut_grouped_oriented24 {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {M : Matrix QPlane24 QPlane24 ℂ} (hM : qFixedCutCone σ M)
    (h : (σ 0 ∈ S ∧ σ 1 ∉ S ∧ σ 2 ∉ S) ∨ (σ 0 ∉ S ∧ σ 1 ∈ S ∧ σ 2 ∈ S)) :
    groupedCutCone24 S (fun _ => Bool) M := by
  induction hM with
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale r hr _ ih => exact .scale r hr ih
  | product u v =>
    rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · exact groupedCutCone24.product (X := fun _ : Fin 3 => Bool) (S := S)
        (fun x => u (x ⟨σ 0,h0⟩)) (fun y => v (y ⟨σ 1,h1⟩,y ⟨σ 2,h2⟩))
    · have hsplit : (fun x : QPlane24 => u (x (σ 0)) * v (x (σ 1),x (σ 2))) =
          groupedCutTensor24 (X := fun _ : Fin 3 => Bool) S (fun x => v (x ⟨σ 1,h1⟩,x ⟨σ 2,h2⟩))
            (fun y => u (y ⟨σ 0,h0⟩)) := by funext x; exact mul_comm _ _
      rw [hsplit]
      exact .product _ _

theorem qFixedCut_grouped_trivial24 {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {M : Matrix QPlane24 QPlane24 ℂ} (hM : qFixedCutCone σ M)
    (h : (∀ i, i ∈ S) ∨ (∀ i, i ∉ S)) :
    groupedCutCone24 S (fun _ => Bool) M := by
  induction hM with
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale r hr _ ih => exact .scale r hr ih
  | product u v =>
    rcases h with h | h
    · have hsplit : (fun x : QPlane24 => u (x (σ 0)) * v (x (σ 1),x (σ 2))) =
          groupedCutTensor24 S
            (fun x => u (x ⟨σ 0,h _⟩) * v (x ⟨σ 1,h _⟩,x ⟨σ 2,h _⟩))
            (fun _ => 1) := by funext x; simp [groupedCutTensor24]
      rw [hsplit]
      exact .product _ _
    · have hsplit : (fun x : QPlane24 => u (x (σ 0)) * v (x (σ 1),x (σ 2))) =
          groupedCutTensor24 (X := fun _ : Fin 3 => Bool) S (fun _ => 1)
            (fun x => u (x ⟨σ 0,h _⟩) * v (x ⟨σ 1,h _⟩,x ⟨σ 2,h _⟩)) := by
        funext x; simp [groupedCutTensor24]
      rw [hsplit]
      exact .product _ _

theorem qFixed_all_grouped24 (M : Matrix QPlane24 QPlane24 ℂ)
    (H : ∀ σ, qFixedCutCone σ M) (S : Finset (Fin 3)) : groupedCutCone24 S (fun _ => Bool) M := by
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S
  · exact qFixedCut_grouped_trivial24 (H (Equiv.refl _)) (Or.inl (by intro i; fin_cases i <;> assumption))
  · exact qFixedCut_grouped_oriented24 (H (Equiv.swap 0 2)) (Or.inr ⟨h2,h1,h0⟩)
  · exact qFixedCut_grouped_oriented24 (H (Equiv.swap 0 1)) (Or.inr ⟨h1,h0,h2⟩)
  · exact qFixedCut_grouped_oriented24 (H (Equiv.refl _)) (Or.inl ⟨h0,h1,h2⟩)
  · exact qFixedCut_grouped_oriented24 (H (Equiv.refl _)) (Or.inr ⟨h0,h1,h2⟩)
  · exact qFixedCut_grouped_oriented24 (H (Equiv.swap 0 1)) (Or.inl ⟨h1,h0,h2⟩)
  · exact qFixedCut_grouped_oriented24 (H (Equiv.swap 0 2)) (Or.inl ⟨h2,h1,h0⟩)
  · exact qFixedCut_grouped_trivial24 (H (Equiv.refl _)) (Or.inr (by intro i; fin_cases i <;> assumption))

variable {A : Type*} [Fintype A]

def baseCut24 (S : Finset (Fin 3 ⊕ A)) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => Sum.inl i ∈ S)

lemma baseCut_mem24 (S : Finset (Fin 3 ⊕ A)) (i : Fin 3) :
    i ∈ baseCut24 S ↔ Sum.inl i ∈ S := by simp [baseCut24]

lemma ancEmbed_partialTranspose24 (S : Finset (Fin 3 ⊕ A))
    (M : Matrix QPlane24 QPlane24 ℂ) :
    multiPartialTranspose24 S (ancEmbed24 (A:=A) M) =
      ancEmbed24 (A:=A) (qPartialTranspose24 (baseCut24 S) M) := by
  apply Matrix.ext
  intro x y
  have hh (u v : AncIndex24 A) :
      ancEquiv24 (multiCutSwap24 S u v) = qTransposeRow24 (baseCut24 S) (ancEquiv24 u) (ancEquiv24 v) := by
    funext i
    simp [multiCutSwap24,qTransposeRow24,ancEquiv24,baseCut_mem24]
  change M (ancEquiv24 (multiCutSwap24 S x y)) (ancEquiv24 (multiCutSwap24 S y x)) = _
  rw [hh,hh]
  rfl

lemma ancEmbed_groupedCone24 (S : Finset (Fin 3 ⊕ A)) {M : Matrix QPlane24 QPlane24 ℂ}
    (hM : groupedCutCone24 (baseCut24 S) (fun _ => Bool) M) :
    groupedCutCone24 S (AncQubit24 A) (ancEmbed24 (A:=A) M) := by
  induction hM with
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale r hr _ ih => exact .scale r hr ih
  | product u v =>
    let U (x : (i : {i // i ∈ S}) → AncQubit24 A i) := u (fun i => x ⟨.inl i, (baseCut_mem24 S i).1 i.2⟩)
    let V (x : (i : {i // i ∉ S}) → AncQubit24 A i) := v (fun i => x ⟨.inl i, (baseCut_mem24 S i).not.1 i.2⟩)
    exact .product U V


theorem matrixPosDef_submatrix_equiv24 {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) {M : Matrix I I ℂ} (hM : M.PosDef) :
    (M.submatrix e e).PosDef := by
  refine ⟨hM.isHermitian.submatrix _,fun v hv => ?_⟩
  have hve : v ∘ e.symm ≠ 0 := by
    intro h
    apply hv
    funext j
    simpa using congrFun h (e j)
  have hV : star v = (star (v ∘ e.symm)) ∘ e := by
    funext j
    simp [Function.comp_def]
  rw [Matrix.submatrix_mulVec_equiv, hV, comp_equiv_dotProduct_comp_equiv]
  exact hM.2 _ hve

def HasFiniteMultipartiteAllCutStrictPPTTests24 {P : Type*} [Fintype P]
    (Y : P → Type*) [∀ i,Fintype (Y i)] : Prop :=
  ∃ (N : ℕ) (ps : Fin N → MvPolynomial (MultipartiteEntryIndex24 ((i : P) → Y i)) ℝ),
    ∀ M : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ, M.trace=1 → M.PosDef →
      (∀ S : Finset P, (multiPartialTranspose24 S M).PosDef) →
      (∀ S : Finset P, groupedCutCone24 S Y M) →
      (M ∈ multiSeparableCone24 Y ↔ ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

set_option maxHeartbeats 1300000 in
/-- Arbitrarily many finite factors, with the three nontrivial factors singled
out. A trace-normalized positive product-diagonal fill preserves the promised
strict positivity on every cut after zero padding. -/
theorem noFiniteAllCutStrictPPT_ofThreeParties24
    (Y : Fin 3 ⊕ A → Type*) [∀ i, Fintype (Y i)]
    (e : (i : Fin 3) → Bool ↪ Y (Sum.inl i))
    (w : (a : A) → Y (Sum.inr a)) :
    ¬ HasFiniteMultipartiteAllCutStrictPPTTests24 Y := by
  classical
  let f : (i : Fin 3 ⊕ A) → AncQubit24 A i ↪ Y i := fun i =>
    match i with
    | .inl j => e j
    | .inr a => ⟨fun _ => w a,fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩
  letI : ∀ i, Nonempty (Y i) := fun i => ⟨f i (Classical.choice (ancNonempty24 i))⟩
  rintro ⟨N,ps,hP⟩
  apply noFiniteWeakPolynomialConjunction_threeQubitAllCutStrictPPT24
  refine ⟨N,fun j => ancPullback24 (localTraceFill24_pullback f (ps j)),fun M ht hp hpt hcut => ?_⟩
  simp_rw [ancPullback_eval24,localTraceFill24_pullback_eval]
  have hm (J : Fintype (AncIndex24 A)) (B : Matrix QPlane24 QPlane24 ℂ) (hB : B.PosDef) :
      @Matrix.PosDef (AncIndex24 A) ℂ J _ _ _ (ancEmbed24 (A := A) B) := by
    letI : Fintype (AncIndex24 A) := J
    exact matrixPosDef_submatrix_equiv24 ancEquiv24 hB
  have htr (J : Fintype (AncIndex24 A)) :
      @Matrix.trace (AncIndex24 A) ℂ J _ (ancEmbed24 (A := A) M) = 1 := by
    letI : Fintype (AncIndex24 A) := J
    change (∑ i, M (ancEquiv24 i) (ancEquiv24 i)) = 1
    exact (Equiv.sum_comp ancEquiv24 (fun i => M i i)).trans ht
  have hnewPT (S : Finset (Fin 3 ⊕ A)) (J : Fintype ((i : Fin 3 ⊕ A) → Y i)) :
      @Matrix.PosDef ((i : Fin 3 ⊕ A) → Y i) ℂ J _ _ _
        (multiPartialTranspose24 S (localTraceFill24 f (ancEmbed24 (A:=A) M))) := by
    rw [localTraceFill24_partialTranspose f,ancEmbed_partialTranspose24 S]
    have hh := localTraceFill24_posDef f (ancEmbed24 (A:=A) (qPartialTranspose24 (baseCut24 S) M))
      (hm _ _ (hpt (baseCut24 S)))
    convert hh using 1
  have hnewCut (S : Finset (Fin 3 ⊕ A)) :
      groupedCutCone24 S Y (localTraceFill24 f (ancEmbed24 (A:=A) M)) :=
    localTraceFill24_groupedCone _ _ (ancEmbed_groupedCone24 S (qFixed_all_grouped24 M hcut _))
  exact (ancEmbed_cone_iff24 (A := A) M).symm.trans
    ((localTraceFill24_cone_iff f (ancEmbed24 (A := A) M)).symm.trans
      (hP _ (localTraceFill24_trace f _ (htr _)) (localTraceFill24_posDef f _ (hm _ _ hp)) (fun S => hnewPT S _) hnewCut))

end BaseAndAncillas


section RelabelAllCut
variable {Q : Type*} [Fintype Q]

def relabelCut24 (e : Q ≃ P) (S : Finset P) : Finset Q :=
  Finset.univ.filter (fun i => e i ∈ S)

lemma relabelCut_mem24 (e : Q ≃ P) (S : Finset P) (i : Q) :
    i ∈ relabelCut24 e S ↔ e i ∈ S := by simp [relabelCut24]

lemma relabelCutSwap24 (Y : P → Type*) (e : Q ≃ P) (S : Finset P)
    (x y : (i : P) → Y i) :
    (Equiv.piCongrLeft Y e).symm (multiCutSwap24 S x y) =
      multiCutSwap24 (relabelCut24 e S) ((Equiv.piCongrLeft Y e).symm x)
        ((Equiv.piCongrLeft Y e).symm y) := by
  funext i
  by_cases hi : e i ∈ S <;> simp [multiCutSwap24,relabelCut_mem24,hi]

theorem unReindexGroupedCut24 (Y : P → Type*) (e : Q ≃ P) (S : Finset P)
    {M : Matrix ((i : Q) → Y (e i)) ((i : Q) → Y (e i)) ℂ}
    (h : groupedCutCone24 (relabelCut24 e S) (fun i => Y (e i)) M) :
    groupedCutCone24 S Y
      (M.submatrix (Equiv.piCongrLeft Y e).symm (Equiv.piCongrLeft Y e).symm) := by
  induction h with
  | zero => exact .zero
  | add _ _ ihA ihB => exact .add ihA ihB
  | scale r hr _ ih => exact .scale r hr ih
  | product u v =>
    let U : ((i : {i // i ∈ S}) → Y i) → ℂ :=
      fun x => u (fun i => x ⟨e i,(relabelCut_mem24 e S i).1 i.2⟩)
    let V : ((i : {i // i ∉ S}) → Y i) → ℂ :=
      fun x => v (fun i => x ⟨e i,(relabelCut_mem24 e S i).not.1 i.2⟩)
    exact .product U V

theorem allCutStrictPPTTests_reindex24 (Y : P → Type*) [∀ i,Fintype (Y i)] (e : Q ≃ P) :
    HasFiniteMultipartiteAllCutStrictPPTTests24 Y →
      HasFiniteMultipartiteAllCutStrictPPTTests24 (fun i => Y (e i)) := by
  classical
  rintro ⟨k,ps,h⟩
  let d := Equiv.piCongrLeft Y e
  let mapCoord : MultipartiteEntryIndex24 ((i : P) → Y i) →
      MultipartiteEntryIndex24 ((i : Q) → Y (e i)) :=
    fun p => (p.1,d.symm p.2.1,d.symm p.2.2)
  refine ⟨k,fun j => MvPolynomial.rename mapCoord (ps j),fun M ht hp hpt hc => ?_⟩
  let N := M.submatrix d.symm d.symm
  have hpN : N.PosDef := matrixPosDef_submatrix_equiv24 d.symm hp
  have htN : N.trace = 1 :=
    (Equiv.sum_comp d.symm (fun i => M i i)).trans ht
  have hptN (S : Finset P) : (multiPartialTranspose24 S N).PosDef := by
    have he : multiPartialTranspose24 S N =
        (multiPartialTranspose24 (relabelCut24 e S) M).submatrix d.symm d.symm := by
      apply Matrix.ext
      intro x y
      change M (d.symm (multiCutSwap24 S x y)) (d.symm (multiCutSwap24 S y x)) = _
      rw [relabelCutSwap24 Y e S,relabelCutSwap24 Y e S]
      rfl
    exact he ▸ matrixPosDef_submatrix_equiv24 d.symm (hpt _)
  have hcN (S : Finset P) : groupedCutCone24 S Y N := unReindexGroupedCut24 Y e S (hc _)
  have hcone : N ∈ multiSeparableCone24 Y ↔ M ∈ multiSeparableCone24 (fun i => Y (e i)) := by
    refine ⟨fun hc => ?_,unReindexCone24 Y e⟩
    have hh := reindexCone24 Y e hc
    have he : N.submatrix d d = M := by ext x y; simp [N,Matrix.submatrix]
    rwa [he] at hh
  simp_rw [MvPolynomial.eval_rename]
  exact hcone.symm.trans (h N htN hpN hptN hcN)

theorem noFiniteAllCutStrictPPT_ofThreeNontrivial24
    (Y : P → Type*) [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (j : Fin 3 ↪ P) (e : (i : Fin 3) → Bool ↪ Y (j i)) :
    ¬ HasFiniteMultipartiteAllCutStrictPPTTests24 Y := by
  classical
  let A := {p : P // p ∉ Set.range j}
  let d : Fin 3 ⊕ A ≃ P :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl A)).trans
      (Equiv.Set.sumCompl (Set.range j))
  have hd (i : Fin 3) : d (.inl i) = j i := rfl
  intro h
  apply noFiniteAllCutStrictPPT_ofThreeParties24 (A := A) (fun i => Y (d i))
    (fun i => by change Bool ↪ Y (d (.inl i)); rw [hd]; exact e i)
    (fun a => Classical.choice (inferInstance : Nonempty (Y (d (.inr a)))))
  exact allCutStrictPPTTests_reindex24 Y d h


theorem noFiniteAllCutStrictPPT_ofNontrivialFactors24
    (Y : P → Type*) [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (j : Fin 3 ↪ P) (h : ∀ i, Nontrivial (Y (j i))) :
    ¬ HasFiniteMultipartiteAllCutStrictPPTTests24 Y := by
  classical
  apply noFiniteAllCutStrictPPT_ofThreeNontrivial24 Y j
  intro i
  letI : Nontrivial (Y (j i)) := h i
  let hPair := exists_pair_ne (Y (j i))
  let u := Classical.choose hPair
  let v := Classical.choose (Classical.choose_spec hPair)
  have huv : u ≠ v := Classical.choose_spec (Classical.choose_spec hPair)
  exact ⟨(fun b => if b then u else v),by
    intro a b hab
    cases a <;> cases b <;> simp_all⟩

end RelabelAllCut

end
end ChenDokovic

