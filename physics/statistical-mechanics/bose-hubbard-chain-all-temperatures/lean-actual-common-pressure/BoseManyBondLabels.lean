import BoseManyBondChronology
import Mathlib.Order.Hom.Set
import Mathlib.Data.Finset.Sort

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 4500000
variable {E : Type*} [Fintype E] {N : ℕ}

def manyEdgeFiber (c : Fin N → E) (e : E) : Finset (Fin N) :=
  Finset.univ.filter (fun i => c i = e)

def manyEdgeLength (c : Fin N → E) (e : E) : ℕ := (manyEdgeFiber c e).card

def manyEdgeOrderIso (c : Fin N → E) (e : E) : Fin (manyEdgeLength c e) ≃o
    {i : Fin N // c i = e} :=
  ((manyEdgeFiber c e).orderIsoOfFin rfl).trans
    (OrderIso.setCongr _ _ (by ext i; change i ∈ manyEdgeFiber c e ↔ c i = e; simp [manyEdgeFiber]))

def manyEdgeCanonicalLayout (c : Fin N → E) :
    (Σ e, Fin (manyEdgeLength c e)) ≃ Fin N :=
  (Equiv.sigmaCongrRight (fun e => (manyEdgeOrderIso c e).toEquiv)).trans
    (Equiv.sigmaFiberEquiv c)

def manyEdgeLabels {length : E → ℕ} (L : (Σ e, Fin (length e)) ≃ Fin N) : Fin N → E :=
  fun i => (L.symm i).1

lemma manyEdgeLabels_apply_layout {length : E → ℕ}
    (L : (Σ e, Fin (length e)) ≃ Fin N) (e : E) (i : Fin (length e)) :
    manyEdgeLabels L (L ⟨e,i⟩) = e := by
  unfold manyEdgeLabels
  rw [L.symm_apply_apply]

lemma manyEdgeLabels_canonical_layout (c : Fin N → E) :
    manyEdgeLabels (manyEdgeCanonicalLayout c) = c := by
  funext i
  obtain ⟨⟨e,j⟩,rfl⟩ := (manyEdgeCanonicalLayout c).surjective i
  rw [manyEdgeLabels_apply_layout]
  exact ((manyEdgeOrderIso c e) j).property.symm

lemma manyEdgeCanonicalLayout_mono (c : Fin N → E) (e : E) :
    StrictMono (fun i => manyEdgeCanonicalLayout c ⟨e,i⟩) := by
  intro i j hij
  exact (manyEdgeOrderIso c e).strictMono hij

def manyEdgeLayoutFiberEquiv {length : E → ℕ} (L : (Σ e, Fin (length e)) ≃ Fin N)
    (e : E) : Fin (length e) ≃ {i : Fin N // manyEdgeLabels L i = e} :=
  Equiv.ofBijective
    (fun i => ⟨L ⟨e,i⟩,manyEdgeLabels_apply_layout L e i⟩)
    (by
      constructor
      · intro i j h
        have he := L.injective (congrArg Subtype.val h)
        cases he
        rfl
      · rintro ⟨i,hi⟩
        obtain ⟨⟨e',j⟩,rfl⟩ := L.surjective i
        rw [manyEdgeLabels_apply_layout] at hi
        subst e'
        exact ⟨j,rfl⟩)

lemma manyEdgeLength_eq_layout_length {length : E → ℕ} (L : (Σ e, Fin (length e)) ≃ Fin N) :
    manyEdgeLength (manyEdgeLabels L) = length := by
  funext e
  have h := Fintype.card_congr
    (((manyEdgeOrderIso (manyEdgeLabels L) e).toEquiv).trans (manyEdgeLayoutFiberEquiv L e).symm)
  simpa only [Fintype.card_fin] using h

def manyEdgeLayoutFiberIso {length : E → ℕ} (L : (Σ e, Fin (length e)) ≃ Fin N)
    (e : E) (h : StrictMono fun i => L ⟨e,i⟩) :
    Fin (length e) ≃o {i : Fin N // manyEdgeLabels L i = e} :=
  { toEquiv := manyEdgeLayoutFiberEquiv L e
    map_rel_iff' := by intro i j; exact h.le_iff_le }

def ManyEdgeOrderedLayout (E : Type*) (N : ℕ) :=
  Σ length : E → ℕ, {L : (Σ e, Fin (length e)) ≃ Fin N // ∀ e, StrictMono fun i => L ⟨e,i⟩}

theorem manyEdgeLabels_injective_on_layout (L R : ManyEdgeOrderedLayout E N)
    (he : manyEdgeLabels L.2.1 = manyEdgeLabels R.2.1) : L = R := by
  rcases L with ⟨l,L,hL⟩
  rcases R with ⟨r,R,hR⟩
  have hl := manyEdgeLength_eq_layout_length L
  have hr := manyEdgeLength_eq_layout_length R
  have h : l = r := hl.symm.trans ((congrArg manyEdgeLength he).trans hr)
  subst r
  have hLR : L = R := by
    ext u
    rcases u with ⟨e,i⟩
    let h1 := manyEdgeLayoutFiberIso L e (hL e)
    let h2 := manyEdgeLayoutFiberIso R e (hR e)
    let h2' : Fin (l e) ≃o {i : Fin N // manyEdgeLabels L i = e} :=
      h2.trans (OrderIso.setCongr _ _ (by rw [he]))
    have ht := congrArg (fun F : Fin (l e) ≃o {i : Fin N // manyEdgeLabels L i = e} =>
      (F i).val) (Subsingleton.elim h1 h2')
    simpa [h1,h2',h2,manyEdgeLayoutFiberIso,manyEdgeLayoutFiberEquiv,OrderIso.setCongr,Equiv.setCongr] using congrArg Fin.val ht
  subst R
  rfl

def manyEdgeLayoutEquiv : ManyEdgeOrderedLayout E N ≃ (Fin N → E) :=
  Equiv.ofBijective (fun L => manyEdgeLabels L.2.1)
    ⟨manyEdgeLabels_injective_on_layout,fun c =>
      ⟨⟨manyEdgeLength c,manyEdgeCanonicalLayout c,manyEdgeCanonicalLayout_mono c⟩,
        manyEdgeLabels_canonical_layout c⟩⟩

#print axioms manyEdgeLayoutEquiv
end BoseTransfer
