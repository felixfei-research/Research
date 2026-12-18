import EndoBlockArcs
import EndoTwoRayLoop
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology

structure WalkPiece (D : ℝ) (q n : ℕ) (A : Bool) where
  left : ℝ→Plane
  right : ℝ→Plane
  leftC : ContinuousOn left (Icc 0 1)
  rightC : ContinuousOn right (Icc 0 1)
  leftI : InjOn left (Icc 0 1)
  rightI : InjOn right (Icc 0 1)
  endpoint : (left 1=portalLow D q n ∧ right 1=portalHigh D q n) ∨
      (left 1=portalHigh D q n ∧ right 1=portalLow D q n)
  image : left '' Icc 0 1 ∪ right '' Icc 0 1=blockTrace D q n A
  split : if n=0 then left '' Icc 0 1 ∩ right '' Icc 0 1⊆{left 0} ∧ left 0=right 0
      else Disjoint (left '' Icc 0 1) (right '' Icc 0 1)

def makeFirstPiece {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) : WalkPiece D q 0 (A 0) := by
  let f := Classical.choose (outgoing_initial_arc hD q A)
  have hf := Classical.choose_spec (outgoing_initial_arc hD q A)
  let p := fun t : ℝ => f ((1-t)/2)
  let r := fun t : ℝ => f ((1+t)/2)
  have hp : Set.MapsTo (fun t : ℝ => (1-t)/2) (Icc 0 1) (Icc 0 (1/2)) :=
    fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hr : Set.MapsTo (fun t : ℝ => (1+t)/2) (Icc 0 1) (Icc (1/2) 1) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hps : SurjOn (fun t : ℝ => (1-t)/2) (Icc 0 1) (Icc 0 (1/2)) :=
    fun t ht => ⟨1-2*t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by ring⟩
  have hrs : SurjOn (fun t : ℝ => (1+t)/2) (Icc 0 1) (Icc (1/2) 1) :=
    fun t ht => ⟨2*t-1,⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  have hpM : MapsTo (fun t : ℝ => (1-t)/2) (Icc 0 1) (Icc 0 1) :=
    hp.mono_right (Icc_subset_Icc_right (by norm_num))
  have hrM : MapsTo (fun t : ℝ => (1+t)/2) (Icc 0 1) (Icc 0 1) :=
    hr.mono_right (Icc_subset_Icc_left (by norm_num))
  have hpR : p '' Icc 0 1=f '' Icc 0 (1/2) := by
    calc
      _ = f '' ((fun t : ℝ => (1-t)/2) '' Icc 0 1) :=
        (image_image f (fun t : ℝ => (1-t)/2) _).symm
      _ = _ := by rw [hp.image_subset.antisymm hps]
  have hrR : r '' Icc 0 1=f '' Icc (1/2) 1 := by
    calc
      _ = f '' ((fun t : ℝ => (1+t)/2) '' Icc 0 1) :=
        (image_image f (fun t : ℝ => (1+t)/2) _).symm
      _ = _ := by rw [hr.image_subset.antisymm hrs]
  have hf' : arcEndpoints f (portalLow D q 0) (portalHigh D q 0) := hf.1
  refine ⟨p,r,hf'.1.comp (by fun_prop) hpM,hf'.1.comp (by fun_prop) hrM,?_,?_,
    Or.inl ⟨by simpa [p] using hf'.2.2.1,by simpa [r] using hf'.2.2.2⟩,?_,?_⟩
  · intro a ha b hb E
    have H := hf'.2.1 (hpM ha) (hpM hb) E
    change (1-a)/2=(1-b)/2 at H
    linarith
  · intro a ha b hb E
    have H := hf'.2.1 (hrM ha) (hrM hb) E
    change (1+a)/2=(1+b)/2 at H
    linarith
  · rw [hpR,hrR,← image_union]
    have E : Icc (0:ℝ) (1/2) ∪ Icc (1/2) 1=Icc 0 1 := by
      ext t
      simp only [mem_union,mem_Icc]
      constructor
      · rintro (h|h) <;> constructor <;> linarith [h.1,h.2]
      · rintro ⟨h,h'⟩
        exact (le_total t ((1:ℝ)/2)).imp (fun H => ⟨h,H⟩) (fun H => ⟨H,h'⟩)
    rw [E]
    exact hf.2
  · rw [if_pos rfl,hpR,hrR]
    refine ⟨?_,by simp [p,r]⟩
    rintro z ⟨⟨t,ht,rfl⟩,⟨s,hs,E⟩⟩
    have H := hf'.2.1 (show s∈Icc (0:ℝ) 1 from ⟨by linarith [hs.1],hs.2⟩)
      (show t∈Icc (0:ℝ) 1 from ⟨ht.1,by linarith [ht.2]⟩) E
    have t' : t=1/2 := by linarith [ht.2,hs.1]
    change f t = p 0
    rw [t']
    simp [p]

theorem makeNextPiece_exists {D : ℝ} (hD : 0<D) (q n : ℕ) (A : ℕ→Bool)
    (P : WalkPiece D q n (A n)) :
    ∃ Q : WalkPiece D q (n+1) (A (n+1)),
      Q.left 0=P.left 1 ∧ Q.right 0=P.right 1 := by
  obtain ⟨f,g,hs,hi,hr⟩ := successive_block_arcs hD q n A
  have hp : ∃ Q : WalkPiece D q (n+1) (A (n+1)),
      Q.left 0=portalLow D q n ∧ Q.right 0=portalHigh D q n := by
    have h (hf : ∃ w, arcEndpoints f (portalLow D q n) w)
        (hg : ∃ w, arcEndpoints g (portalHigh D q n) w)
        (he : (f 1=portalLow D q (n+1) ∧ g 1=portalHigh D q (n+1)) ∨
          (f 1=portalHigh D q (n+1) ∧ g 1=portalLow D q (n+1))) :
        ∃ Q : WalkPiece D q (n+1) (A (n+1)),
          Q.left 0=portalLow D q n ∧ Q.right 0=portalHigh D q n := by
      obtain ⟨w,hf⟩ := hf
      obtain ⟨w',hg⟩ := hg
      exact ⟨⟨f,g,hf.1,hg.1,hf.2.1,hg.2.1,he,hr,by simpa only [Nat.succ_ne_zero,if_false] using hi⟩,
        hf.2.2.1,hg.2.2.1⟩
    rcases hs with ⟨hf,hg⟩|⟨hf,hg⟩
    · exact h ⟨_,hf⟩ ⟨_,hg⟩ (Or.inl ⟨hf.2.2.2,hg.2.2.2⟩)
    · exact h ⟨_,hf⟩ ⟨_,hg⟩ (Or.inr ⟨hf.2.2.2,hg.2.2.2⟩)
  obtain ⟨Q,hQL,hQR⟩ := hp
  rcases P.endpoint with ⟨he₁,he₂⟩|⟨he₁,he₂⟩
  · exact ⟨Q,hQL.trans he₁.symm,hQR.trans he₂.symm⟩
  · have hs : Disjoint (Q.left '' Icc 0 1) (Q.right '' Icc 0 1) := by
      simpa only [Nat.succ_ne_zero,if_false] using Q.split
    let R : WalkPiece D q (n+1) (A (n+1)) :=
      ⟨Q.right,Q.left,Q.rightC,Q.leftC,Q.rightI,Q.leftI,
        Q.endpoint.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩),
        (union_comm _ _).trans Q.image,by simpa only [Nat.succ_ne_zero,if_false] using hs.symm⟩
    exact ⟨R,hQR.trans he₁.symm,hQL.trans he₂.symm⟩

def buildAllPieces {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) : ∀ n, WalkPiece D q n (A n)
  | 0 => makeFirstPiece hD q A
  | n+1 => Classical.choose (makeNextPiece_exists hD q n A (buildAllPieces hD q A n))

theorem buildAllPieces_joint {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (n : ℕ) :
    (buildAllPieces hD q A (n+1)).left 0=(buildAllPieces hD q A n).left 1 ∧
    (buildAllPieces hD q A (n+1)).right 0=(buildAllPieces hD q A n).right 1 :=
  Classical.choose_spec (makeNextPiece_exists hD q n A (buildAllPieces hD q A n))

#print axioms buildAllPieces_joint
end EndoJordan
