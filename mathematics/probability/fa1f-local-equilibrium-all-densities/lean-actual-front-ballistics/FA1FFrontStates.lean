import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace FA1FFront

/-- Bit 0 (excluded from the index type) is a pinned vacancy immediately at the front;
indices 0,1,… in Lean correspond to physical backward distances 1,2,… . -/
abbrev State := ℕ → Bool

def legal (x : State) (i : ℕ) : Bool :=
  (i == 0) || x (i-1) || x (i+1)

def legalFlip (x : State) (i : ℕ) : State :=
  fun j=> if j=i ∧ legal x i then !(x j) else x j

def legalRefresh (x : State) (i : ℕ) (proposal : Bool) : State :=
  fun j=>if j=i ∧ legal x i then proposal else x j

def push (x : State) : State := fun i=>match i with | 0 => true | j+1 => x j

def pop (x : State) : State :=
  if x 0 then fun i=>x (i+1) else x

def frontDrift (q : ℝ) (x : State) : ℝ := q - (1-q)*(if x 0 then 1 else 0)

lemma legal_bit_invariant_at_update (x : State) (i : ℕ) :
    legal (legalFlip x i) i=legal x i := by
  rcases i with _|i
  · simp [legal]
  · have h₁ : ¬ i+1-1=i+1 := by omega
    simp [legal,legalFlip]

lemma legalFlip_involution (i : ℕ) : Function.Involutive (fun x=>legalFlip x i) := by
  intro x; funext j
  change legalFlip (legalFlip x i) i j = x j
  rw [show legalFlip (legalFlip x i) i j =
    (if j=i ∧ legal (legalFlip x i) i then !(legalFlip x i j) else legalFlip x i j) from rfl]
  rw [legal_bit_invariant_at_update]
  by_cases h : j=i ∧ legal x i <;> simp [legalFlip,h]

/-- Exactly the jump terms with the true pinned legality and the true shift—not a one-sided
local surrogate. The local finite sum is valid when the observable ignores all beyond m. -/
def frontGenerator (m : ℕ) (q : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  (∑ i ∈ Finset.range m,
    (if legal x i then q*(f (legalRefresh x i true)-f x)+(1-q)*(f (legalRefresh x i false)-f x) else 0)) +
    q*(f (push x)-f x) + (1-q)*(if x 0 then f (pop x)-f x else 0)

def prefixObservable (m : ℕ) (f : State→ℝ) : Prop :=
  ∀ x y : State, (∀ i<m,x i=y i) → f x=f y

lemma frontGenerator_prefix (m : ℕ) (q : ℝ) (f : State→ℝ) (h : prefixObservable m f) :
    prefixObservable (m+1) (frontGenerator m q f) := by
  intro x y hxy
  have Hf : f x=f y := h x y (fun i hi=>hxy i (by omega))
  have Hlegal (i : ℕ) (hi : i<m) : legal x i=legal y i := by
    unfold legal
    rw [hxy (i-1) (by omega),hxy (i+1) (by omega)]
  have Hrefresh (i : ℕ) (hi : i<m) (b : Bool) :
      f (legalRefresh x i b)=f (legalRefresh y i b) := by
    apply h
    intro k hk
    simp only [legalRefresh,Hlegal i hi,hxy k (by omega : k<m+1)]
  have Hp : f (push x)=f (push y) := by
    apply h
    intro i hi; cases i
    · rfl
    · exact hxy _ (by omega)
  have HH : x 0=y 0 := hxy 0 (by omega)
  have Hm : f (pop x)=f (pop y) := by
    apply h
    intro i hi
    unfold pop
    rw [HH]
    split
    · exact hxy _ (by omega)
    · exact hxy _ (by omega)
  unfold frontGenerator
  rw [Hf,Hp,HH,Hm]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have H := Finset.mem_range.mp hi
  rw [Hlegal i H,Hrefresh i H true,Hrefresh i H false]

end FA1FFront
