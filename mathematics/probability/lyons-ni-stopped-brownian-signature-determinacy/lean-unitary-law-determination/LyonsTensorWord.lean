import LyonsColoredShuffle
import Mathlib.LinearAlgebra.Matrix.Kronecker
noncomputable section
namespace LyonsTransport
open Matrix
open scoped BigOperators Kronecker
variable {A : Type*} {i j : Type*}
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

def paint : List A → List (List (A⊕A))
  | [] => [[]]
  | a::u => (paint u).map (Sum.inl a :: ·) ++ (paint u).map (Sum.inr a :: ·)

theorem paint_mem_iff (w : List A) (x : List (A⊕A)) :
    x ∈ paint w ↔ eraseColor x=w := by
  induction w generalizing x with
  | nil => cases x with
    | nil => simp [paint,eraseColor]
    | cons a u => cases a <;> simp [paint,eraseColor]
  | cons a w ih =>
    cases x with
    | nil => simp [paint,eraseColor]
    | cons b x =>
      cases b <;> simp [paint,List.mem_map,ih,eraseColor, eq_comm, and_comm]

theorem paint_nodup (w : List A) : (paint w).Nodup := by
  induction w with
  | nil => simp [paint]
  | cons a w ih =>
    simp only [paint,List.nodup_append]
    refine ⟨ih.map (fun _ _ H => List.cons.inj H |>.2), ih.map
      (fun _ _ H => List.cons.inj H |>.2),?_⟩
    simp only [List.mem_map]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    cases hn

def wordProd {ι : Type*} [Fintype ι] [DecidableEq ι] (B : A → Matrix ι ι ℂ)
    (w : List A) : Matrix ι ι ℂ := (w.map B).prod

theorem word_tensor_expansion (B : A → Matrix i i ℂ) (C : A → Matrix j j ℂ)
    (w : List A) :
    wordProd (fun a => B a ⊗ₖ (1 : Matrix j j ℂ) + (1 : Matrix i i ℂ) ⊗ₖ C a) w =
      ((paint w).map fun x => wordProd B (leftWord x) ⊗ₖ wordProd C (rightWord x)).sum := by
  induction w with
  | nil => simp [wordProd,paint,leftWord,rightWord]
  | cons a w ih =>
    change (_+_) * wordProd _ w = _
    rw [ih,add_mul]
    simp only [paint,List.map_append,List.map_map,List.sum_append]
    congr 1
    · rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      change (B a ⊗ₖ 1)*(wordProd B (leftWord x) ⊗ₖ wordProd C (rightWord x)) =
        (B a*wordProd B (leftWord x)) ⊗ₖ wordProd C (rightWord x)
      rw [← Matrix.mul_kronecker_mul,one_mul]
    · rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      change (1 ⊗ₖ C a)*(wordProd B (leftWord x) ⊗ₖ wordProd C (rightWord x)) =
        wordProd B (leftWord x) ⊗ₖ (C a*wordProd C (rightWord x))
      rw [← Matrix.mul_kronecker_mul,one_mul]

#print axioms word_tensor_expansion
end LyonsTransport
