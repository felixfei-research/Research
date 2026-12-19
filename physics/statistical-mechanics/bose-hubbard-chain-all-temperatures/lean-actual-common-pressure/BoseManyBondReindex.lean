import BoseManyBondCycleSector

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

variable {E : Type*} [Fintype E]
def totalShape (s : E → MarkShape) : ℕ := ∑ e, (s e).1

def shapeLayout (s : E → MarkShape) : (Σ e, Fin (s e).1) ≃ Fin (totalShape s) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,totalShape])

def MarkedOrderedLayout (E : Type*) (n : ℕ) :=
  Σ L : ManyEdgeOrderedLayout E n, (Σ e, Fin (L.1 e)) → Bool

def pairArrow (A B C : Type*) : ((A → B) × (A → C)) ≃ (A → B × C) where
  toFun u x := (u.1 x, u.2 x)
  invFun f := (fun x => (f x).1,fun x => (f x).2)
  left_inv := by rintro ⟨u,v⟩; rfl
  right_inv := by intro f; funext x; exact Prod.eta _
  
def globalLabelLayout (n : ℕ) : MarkedOrderedLayout E n ≃ (Fin n → E × Bool) :=
  (Equiv.sigmaCongr
    (manyEdgeLayoutEquiv (E:=E) (N:=n))
    (fun L => Equiv.arrowCongr L.2.1 (Equiv.refl Bool))).trans
      ((Equiv.sigmaEquivProd (Fin n → E) (Fin n → Bool)).trans
      (pairArrow (Fin n) E Bool))

theorem globalLabelLayout_apply (n : ℕ) (L : MarkedOrderedLayout E n) (k : Fin n) :
    globalLabelLayout n L k = ((L.1.2.1.symm k).1, L.2 (L.1.2.1.symm k)) := rfl

def ValidShapeShuffle (E : Type*) [Fintype E] :=
  Σ s : E → MarkShape, {p : Equiv.Perm (Fin (totalShape s)) // manyBondValid (shapeLayout s) p}

def shapeShuffleToLayout (z : ValidShapeShuffle E) : Σ n, MarkedOrderedLayout E n :=
  ⟨totalShape z.1, ⟨⟨(fun e => (z.1 e).1), ⟨(shapeLayout z.1).trans z.2.1.symm,z.2.2⟩⟩,
    fun i => (z.1 i.1).2 i.2⟩⟩

theorem shapeShuffleToLayout_label (z : ValidShapeShuffle E) :
    globalLabelLayout (totalShape z.1) (shapeShuffleToLayout z).2 =
      chronologicalLabels z.1 (shapeLayout z.1) z.2.1 := rfl

def layoutShape {n : ℕ} (L : MarkedOrderedLayout E n) : E → MarkShape :=
  fun e => ⟨L.1.1 e, fun i => L.2 ⟨e,i⟩⟩

theorem layoutShape_total {n : ℕ} (L : MarkedOrderedLayout E n) : totalShape (layoutShape L) = n := by
  simpa [totalShape,layoutShape,Fintype.card_sigma] using Fintype.card_congr L.1.2.1

def shapeShuffleOfLayout (z : Σ n, MarkedOrderedLayout E n) : ValidShapeShuffle E :=
  let s := layoutShape z.2
  let f := z.2.1.2.1.trans (finCongr (layoutShape_total z.2).symm)
  ⟨s,⟨(f.symm.trans (shapeLayout s)), by
    intro e i j hij
    dsimp only [Equiv.symm_trans_apply,Equiv.symm_symm]
    have ei := (shapeLayout s).symm_apply_apply (⟨e,i⟩ : Σ e, Fin (s e).1)
    have ej := (shapeLayout s).symm_apply_apply (⟨e,j⟩ : Σ e, Fin (s e).1)
    calc
      _ = f ⟨e,i⟩ := congrArg f ei
      _ < f ⟨e,j⟩ := z.2.1.2.2 e hij
      _ = _ := (congrArg f ej).symm⟩⟩

lemma castLayout_heq {n m : ℕ} (h : n = m) (L : MarkedOrderedLayout E n) :
    HEq (⟨⟨L.1.1,⟨L.1.2.1.trans (finCongr h), fun e i j hij => L.1.2.2 e hij⟩⟩,L.2⟩ :
      MarkedOrderedLayout E m) L := by
  subst m
  have he : L.1.2.1.trans (finCongr rfl) = L.1.2.1 := by ext k; rfl
  cases L with
  | mk l b =>
    cases l with
    | mk leng W =>
      apply heq_of_eq
      have hw : (⟨W.1.trans (finCongr rfl),fun e i j hij => W.2 e hij⟩ : {T : (Σ e, Fin (leng e)) ≃ Fin n // ∀ e, StrictMono fun i => T ⟨e,i⟩}) = W := Subtype.ext he
      exact congrArg (fun P => (⟨⟨leng,P⟩,b⟩ : MarkedOrderedLayout E n)) hw

lemma shapeShuffle_right_inverse (z : Σ n, MarkedOrderedLayout E n) :
    shapeShuffleToLayout (shapeShuffleOfLayout z) = z := by
  rcases z with ⟨n,L⟩
  apply Sigma.ext (layoutShape_total L)
  let s := layoutShape L
  let cp := finCongr (layoutShape_total L).symm
  let f := L.1.2.1.trans cp
  have he : (shapeLayout s).trans (f.symm.trans (shapeLayout s)).symm = f := by
    apply Equiv.ext
    intro i
    change f ((shapeLayout s).symm ((shapeLayout s) i)) = f i
    exact congrArg f ((shapeLayout s).symm_apply_apply i)
  have hx : (shapeShuffleToLayout (shapeShuffleOfLayout (⟨n,L⟩ : Σ n, MarkedOrderedLayout E n))).2 =
      (⟨⟨L.1.1,⟨f, fun e i j hij => L.1.2.2 e hij⟩⟩,L.2⟩ : MarkedOrderedLayout E (totalShape s)) := by
    have hsub : (⟨(shapeLayout s).trans (f.symm.trans (shapeLayout s)).symm,
        (shapeShuffleToLayout (shapeShuffleOfLayout (⟨n,L⟩ : Σ n, MarkedOrderedLayout E n))).2.1.2.2⟩ :
        {T : (Σ e, Fin (L.1.1 e)) ≃ Fin (totalShape s) // ∀ e, StrictMono fun i => T ⟨e,i⟩}) =
        ⟨f,fun e i j hij => L.1.2.2 e hij⟩ := Subtype.ext he
    exact congrArg (fun T => (⟨⟨L.1.1,T⟩,L.2⟩ : MarkedOrderedLayout E (totalShape s))) hsub
  exact hx.heq.trans (castLayout_heq (layoutShape_total L).symm L)

lemma shapeShuffle_left_inverse (z : ValidShapeShuffle E) :
    shapeShuffleOfLayout (shapeShuffleToLayout z) = z := by
  rcases z with ⟨s,⟨p,hp⟩⟩
  have he : (fun e => (⟨(s e).1, fun i => (s e).2 i⟩ : MarkShape)) = s := by
    funext e
    exact Sigma.eta _
  have hr : layoutShape (shapeShuffleToLayout (⟨s,⟨p,hp⟩⟩ : ValidShapeShuffle E)).2 = s := he
  have heq : layoutShape (shapeShuffleToLayout (⟨s,⟨p,hp⟩⟩ : ValidShapeShuffle E)).2 = s := rfl
  apply Sigma.ext heq
  apply heq_of_eq
  apply Subtype.ext
  apply Equiv.ext
  intro j
  change (shapeLayout s) (((shapeLayout s).trans p.symm).symm j) = p j
  exact (shapeLayout s).apply_symm_apply (p j)

def shapeShuffleEquiv : ValidShapeShuffle E ≃ (Σ n, MarkedOrderedLayout E n) :=
  ⟨shapeShuffleToLayout, shapeShuffleOfLayout, shapeShuffle_left_inverse, shapeShuffle_right_inverse⟩

#print axioms shapeShuffleOfLayout
end BoseTransfer
