import SylvesterMeasure
open scoped BigOperators
namespace Sylvester
set_option maxRecDepth 2000
open SylvesterGrid

def validDirect (i j k : Tile) : Bool :=
  pairDirect i j && pairDirect i k && pairDirect j k &&
  positive (corners i) (corners j) (corners k)

theorem validDirect_eq (i j k : Tile) : validDirect i j k = good i j k := by
  simp only [validDirect,good,pair_eq]

def decode (n : Nat) : Tup := (Fin.ofNat 121 (n/14641), Fin.ofNat 121 (n/121), Fin.ofNat 121 n)
def encode (u : Tup) : Nat := 14641*u.1.val + 121*u.2.1.val + u.2.2.val

theorem encode_decode {n : Nat} (hn : n < 121*14641) : encode (decode n) = n := by
  simp only [encode,decode,Fin.val_ofNat]
  omega

def validCode (n : Nat) : Bool :=
  decide (n<121*14641) && validDirect (decode n).1 (decode n).2.1 (decode n).2.2

theorem validCode_sound (n : Nat) (hn : validCode n = true) :
    n < 121*14641 ∧ decode n ∈ goodSet := by
  simp only [validCode,Bool.and_eq_true,decide_eq_true_eq,validDirect_eq] at hn
  exact ⟨hn.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    constructor
    · simp only [decode,Fin.val_ofNat]
      omega
    · exact hn.2⟩⟩

def seen (L : List Nat) : Bool := L.all validCode

def riseFrom (n : Nat) : List Nat → Bool
  | [] => true
  | x::xs => decide (n < x) && riseFrom x xs

def rising (L : List Nat) : Bool :=
  match L with
  | [] => true
  | x::xs => riseFrom x xs

theorem seen_member {L : List Nat} (h : seen L = true) {n : Nat} (hn : n ∈ L) :
    n < 121*14641 ∧ decode n ∈ goodSet := by
  exact validCode_sound n (List.all_eq_true.mp h n hn)

theorem rise_gt {L : List Nat} {m n : Nat} (h : riseFrom m L = true) (hn : n ∈ L) : m < n := by
  induction L generalizing m with
  | nil => contradiction
  | cons x xs ih =>
    simp only [riseFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hn with rfl|hn
    · exact h.1
    · exact h.1.trans (ih h.2 hn)

theorem rising_nodup {L : List Nat} (h : rising L = true) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    have hh : riseFrom x xs = true := h
    refine ⟨fun hn => (Nat.lt_irrefl _) (rise_gt hh hn), ih ?_⟩
    cases xs with
    | nil => rfl
    | cons y ys => simp only [riseFrom,Bool.and_eq_true] at hh; exact hh.2

theorem linj_on {L : List Nat} (hg : seen L = true) :
    Set.InjOn decode {n | n ∈ L} := by
  intro x hx y hy h
  have h := congrArg encode h
  rw [encode_decode (seen_member hg hx).1,encode_decode (seen_member hg hy).1] at h
  exact h

theorem checked_count {L : List Nat} (hg : seen L = true) (hs : rising L = true) :
    L.length ≤ goodSet.card := by
  classical
  have hnodup : (L.map decode).Nodup := by
    apply (List.nodup_map_iff_inj_on (rising_nodup hs)).mpr
    exact linj_on hg
  have hsub : (L.map decode).toFinset ⊆ goodSet := by
    intro t ht
    rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨n,hn,rfl⟩
    exact (seen_member hg hn).2
  simpa only [List.toFinset_card_of_nodup hnodup,List.length_map] using Finset.card_le_card hsub


theorem seen_append {a b : List Nat} (ha : seen a = true) (hb : seen b = true) :
    seen (a ++ b) = true := by
  simp only [seen,List.all_append,Bool.and_eq_true] at *
  exact ⟨ha,hb⟩

end Sylvester
