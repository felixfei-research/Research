import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MZFeature
import WordRefresh
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace MZCompletion

noncomputable def massAt {W : Type} [Fintype W] {n d : ℕ}
    (w : W → Word n d) (p : W → ℝ) (i : Fin (n+1)) (a : Fin (d+1)) : ℝ :=
  ∑ x, p x * (if w x i = a then 1 else 0)

def Centered {d : ℕ} (π : Fin (d+1) → ℝ) (f : Fin (d+1) → ℝ) : Prop :=
  ∑ a, π a*f a = 0

theorem massAt_sum {W : Type} [Fintype W] {n d : ℕ}
    (w : W → Word n d) (p : W → ℝ) (i : Fin (n+1)) :
    ∑ a, massAt w p i a = ∑ x,p x := by
  simp only [massAt]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp

theorem moment_mark {W : Type} [Fintype W] {n d : ℕ}
    (w : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hp : ∑ x,p x=1) (i : Fin (n+1)) (a : Fin d) :
    (∑ x, p x * mark π a (w x i)) = massAt w p i a.castSucc - π a.castSucc := by
  simp only [mark,massAt,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]

theorem original_marginals {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (q : Word n d → ℝ)
    (π : Fin (d+1) → ℝ) (hp : ∑ w,p w=1) (hq : ∑ w,q w=1)
    (hm : ∀ i a, massAt id q i a = π a)
    (hmatch : ∑ w,p w • feature π (word w) = target q π) :
    ∀ i a, massAt word p i a = π a := by
  intro i
  have hsmall (j : Fin d) : massAt word p i j.castSucc = π j.castSucc := by
    have h := congrFun hmatch (.inl (i,j))
    simp only [target,Finset.sum_apply, Pi.smul_apply, smul_eq_mul,feature] at h
    have hs := moment_mark id q π hq i j
    change (∑ x, q x * mark π j (x i)) = _ at hs
    rw [moment_mark _ _ _ hp, hs,hm] at h
    linarith
  intro a
  refine Fin.lastCases ?_ hsmall a
  have h := massAt_sum word p i
  have h' := massAt_sum id q i
  rw [hp,Fin.sum_univ_castSucc] at h
  rw [hq,Fin.sum_univ_castSucc] at h'
  rw [Finset.sum_congr rfl (fun j _ => hsmall j)] at h
  simp_rw [hm] at h'
  linarith

theorem centered_mark_expansion {d : ℕ} (π : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (f : Fin (d+1) → ℝ) (hf : Centered π f)
    (a : Fin (d+1)) :
    f a = ∑ j : Fin d, (f j.castSucc - f (Fin.last d)) * mark π j a := by
  have hh : (∑ j : Fin d, (f j.castSucc - f (Fin.last d)) * π j.castSucc) = -f (Fin.last d) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [Fin.sum_univ_castSucc] at hπ
    unfold Centered at hf
    rw [Fin.sum_univ_castSucc] at hf
    have h := congrArg (fun x : ℝ => f (Fin.last d)*x) hπ
    nlinarith [Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ => mul_comm (f (Fin.castSucc j)) (π (Fin.castSucc j)))]
  simp only [mark,mul_sub,Finset.sum_sub_distrib,hh]
  refine Fin.lastCases ?_ ?_ a
  · simp [Ne.symm (Fin.castSucc_ne_last _)]
  · intro j
    simp only [mul_ite, mul_one, mul_zero, Fin.castSucc_inj]
    simp


theorem mean_as_mass {W : Type} [Fintype W] {n d : ℕ}
    (w : W → Word n d) (p : W → ℝ) (i : Fin (n+1)) (f : Fin (d+1) → ℝ) :
    (∑ x, p x*f (w x i)) = ∑ a,massAt w p i a*f a := by
  simp only [massAt,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mul_assoc,← Finset.mul_sum,ite_mul,one_mul,zero_mul]
  simp

noncomputable def extendLabel {W : Type} {n d : ℕ} (word : W → Word n d)
    (f : Fin (d+1) → ℝ) (w : W) (i : ℕ) : ℝ :=
  if hi : i<n+1 then f (word w ⟨i,hi⟩) else 0

theorem mean_label_centered {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π f : Fin (d+1) → ℝ)
    (hm : ∀ i a, massAt word p i a=π a) (hf : Centered π f) :
    ∀ i < n+1, MZ.mean p (extendLabel word f) i = 0 := by
  intro i hi
  simp only [MZ.mean,extendLabel,dif_pos hi]
  rw [mean_as_mass]
  simpa only [hm] using hf

noncomputable def within {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ)
    (f g : Fin (d+1) → ℝ) (k : Fin n) : ℝ :=
  ∑ w, p w * ∑ i : Fin (n-k.val), f (word w ⟨i.val,by have := i.isLt; omega⟩) *
    g (word w ⟨i.val+(k.val+1),by have := i.isLt; omega⟩)

theorem within_mark {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ) (k : Fin n)
    (a b : Fin d) :
    within word p (mark π a) (mark π b) k =
      (∑ w,p w • feature π (word w)) (.inr (k,a,b)) := by
  simp only [within,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,feature]

theorem within_linear_expand {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π f g : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (hf : Centered π f) (hg : Centered π g) (k : Fin n) :
    within word p f g k =
      ∑ a : Fin d, ∑ b : Fin d,
        (f a.castSucc-f (Fin.last d)) * (g b.castSucc-g (Fin.last d)) *
          within word p (mark π a) (mark π b) k := by
  let A (a : Fin d) := f a.castSucc-f (Fin.last d)
  let B (b : Fin d) := g b.castSucc-g (Fin.last d)
  have he (x y : Fin (d+1)) :
      f x*g y = ∑ a,∑ b,(A a*B b)*(mark π a x*mark π b y) := by
    conv_lhs => rw [centered_mark_expansion π hπ f hf x,
      centered_mark_expansion π hπ g hg y]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [A,B]
    ring
  let E (w : W) (i : Fin (n-k.val)) (a b : Fin d) :=
    p w*((A a*B b) *
      (mark π a (word w ⟨i.val,by have := i.isLt; omega⟩) *
       mark π b (word w ⟨i.val+(k.val+1),by have := i.isLt; omega⟩)))
  have horder :
      (∑ w, ∑ i, ∑ a, ∑ b, E w i a b) =
      ∑ a, ∑ b, ∑ w, ∑ i, E w i a b := by
    calc
      _ = ∑ w, ∑ a, ∑ i, ∑ b, E w i a b := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_comm]
      _ = ∑ a, ∑ w, ∑ i, ∑ b, E w i a b := Finset.sum_comm
      _ = ∑ a, ∑ w, ∑ b, ∑ i, E w i a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
  calc
    _ = ∑ w, ∑ i, ∑ a, ∑ b, E w i a b := by
      simp only [within, he, Finset.mul_sum, E]
    _ = ∑ a, ∑ b, ∑ w, ∑ i, E w i a b := horder
    _ = _ := by
      simp only [within, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [E,A,B]
      ring

theorem within_preserved {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (q : Word n d → ℝ)
    (π f g : Fin (d+1) → ℝ) (hπ : ∑ a,π a=1)
    (hf : Centered π f) (hg : Centered π g)
    (hm : ∑ w,p w • feature π (word w) = target q π) (k : Fin n) :
    within word p f g k = within id q f g k := by
  rw [within_linear_expand word p π f g hπ hf hg k,
    within_linear_expand id q π f g hπ hf hg k]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [within_mark,within_mark]
  simpa only [target,id_eq] using congrArg
    (fun Q : Coord n d → ℝ => (f a.castSucc-f (Fin.last d))*(g b.castSucc-g (Fin.last d)) *
      Q (.inr (k,a,b))) hm

end MZCompletion
