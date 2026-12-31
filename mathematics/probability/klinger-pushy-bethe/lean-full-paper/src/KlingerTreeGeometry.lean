import PushyBetheActualConsumptionGeometry
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace PushyBethe

abbrev Address := List ℕ

def layerWords (b : ℕ) : ℕ → Finset Address
  | 0 => {[]}
  | n+1 => (Finset.range b).biUnion fun j => (layerWords b n).image (fun w => j::w)

theorem layerWords_mem {b n : ℕ} {w : Address} :
    w∈layerWords b n ↔ w.length=n ∧ ∀ j∈w, j<b := by
  induction n generalizing w with
  | zero => cases w <;> simp [layerWords]
  | succ n ih =>
    cases w with
    | nil => simp [layerWords]
    | cons x w =>
      simp only [layerWords,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,
        List.cons.injEq,exists_eq_right_right,List.length_cons,Nat.add_right_cancel_iff,
        List.mem_cons,forall_eq_or_imp]
      rw [ih]
      tauto

theorem layerWords_card (b n : ℕ) : (layerWords b n).card=b^n := by
  induction n with
  | zero => simp [layerWords]
  | succ n ih =>
    rw [layerWords,Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2),ih]
      simp [pow_succ,mul_comm]
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro w hi' hj'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hj'
      exact hij (List.cons.inj he).1.symm

def descLayer (b : ℕ) (x : Address) (n : ℕ) : Finset Address :=
  (layerWords b n).image (fun w => x++w)

theorem descLayer_mem {b n : ℕ} {x y : Address} :
    y∈descLayer b x n ↔ ∃ w, w.length=n ∧ (∀ j∈w,j<b) ∧ y=x++w := by
  simp only [descLayer,Finset.mem_image,layerWords_mem]
  constructor
  · rintro ⟨w,⟨hl,hb⟩,rfl⟩; exact ⟨w,hl,hb,rfl⟩
  · rintro ⟨w,hl,hb,rfl⟩; exact ⟨w,⟨hl,hb⟩,rfl⟩

theorem descLayer_card (b : ℕ) (x : Address) (n : ℕ) :
    (descLayer b x n).card=b^n := by
  unfold descLayer
  rw [Finset.card_image_of_injective _ (List.append_right_injective x),layerWords_card]

theorem descLayer_length {b n : ℕ} {x y : Address} (hy : y∈descLayer b x n) :
    y.length=x.length+n := by
  obtain ⟨w,hl,hb,rfl⟩ := descLayer_mem.mp hy
  simp [hl]

def descBall (b : ℕ) (x : Address) (k : ℕ) : Finset Address :=
  (Finset.range (k+1)).biUnion fun n => descLayer b x n

theorem descBall_mem {b k : ℕ} {x y : Address} :
    y∈descBall b x k ↔ ∃ w, w.length≤k ∧ (∀ j∈w,j<b) ∧ y=x++w := by
  unfold descBall
  simp only [Finset.mem_biUnion,Finset.mem_range,descLayer_mem]
  constructor
  · rintro ⟨n,hn,w,hl,hb,rfl⟩; exact ⟨w,by omega,hb,rfl⟩
  · rintro ⟨w,hl,hb,rfl⟩; exact ⟨w.length,by omega,w,rfl,hb,rfl⟩

theorem descBall_card (b : ℕ) (x : Address) (k : ℕ) :
    (descBall b x k).card=∑ n ∈ Finset.range (k+1), b^n := by
  unfold descBall
  rw [Finset.card_biUnion]
  · simp_rw [descLayer_card]
  · intro n hn m hm hnm
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have h1 := descLayer_length hy
    have h2 := descLayer_length hz
    exact hnm (by omega)

def childAddress (b : ℕ) (x : Address) : Finset Address :=
  (Finset.range b).image (fun j => x++[j])

theorem childAddress_mem {b : ℕ} {x y : Address} :
    y∈childAddress b x ↔ ∃ j<b, y=x++[j] := by
  simp [childAddress,eq_comm]

theorem descBall_child_union (b k : ℕ) (x : Address) :
    (childAddress b x).biUnion (fun v => descBall b v k) =
      (descBall b x k).erase x ∪ descLayer b x (k+1) := by
  ext y
  simp only [Finset.mem_biUnion,childAddress_mem,descBall_mem,Finset.mem_union,
    Finset.mem_erase,descLayer_mem]
  constructor
  · rintro ⟨v,⟨j,hj,rfl⟩,w,hw,hb,rfl⟩
    by_cases hlen : w.length=k
    · right
      refine ⟨j::w,by simp [hlen],?_,by simp [List.append_assoc]⟩
      simp [hj]; exact hb
    · left
      constructor
      · intro he
        have hh := congrArg List.length he
        simp at hh
      · exact ⟨j::w,by simp;omega,by simp [hj]; exact hb,by simp [List.append_assoc]⟩
  · rintro (⟨hy,w,hw,hb,rfl⟩|⟨w,hw,hb,rfl⟩)
    · cases w with
      | nil => simp at hy
      | cons j w =>
        refine ⟨x++[j],⟨j,hb j (by simp),rfl⟩,w,?_,?_,by simp [List.append_assoc]⟩
        · simp at hw; omega
        · intro i hi; exact hb i (by simp [hi])
    · cases w with
      | nil => simp at hw
      | cons j w =>
        refine ⟨x++[j],⟨j,hb j (by simp),rfl⟩,w,?_,?_,by simp [List.append_assoc]⟩
        · simp at hw; omega
        · intro i hi; exact hb i (by simp [hi])

#print axioms layerWords_mem
#print axioms layerWords_card
#print axioms descLayer_card
#print axioms descBall_card
#print axioms descBall_child_union
end PushyBethe
