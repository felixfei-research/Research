import TruncatedPairCreationForm

open scoped BigOperators

namespace WindingTwoCopy

noncomputable section

/-- true means raising at the site; the right-channel mark is reversed.
The two channels of the common event are retained until summation. -/
def effective (channel mark : Bool) : Bool := if channel then mark else !mark

@[simp] theorem effective_involutive (c m : Bool) : effective c (effective c m)=m := by
  cases c <;> cases m <;> rfl

abbrev Word (k : ℕ) := Fin k→Bool
abbrev Marked (k : ℕ) := Fin k→Bool×Bool

def direction (k : ℕ) (a : Marked k) : Word k :=
  fun i=>effective (a i).1 (a i).2

def channel (k : ℕ) (a : Marked k) : Word k := fun i=>(a i).1

def markedEquiv (k : ℕ) : Marked k ≃ Word k×Word k where
  toFun a := (channel k a,direction k a)
  invFun p := fun i=>(p.1 i,effective (p.1 i) (p.2 i))
  left_inv a := by
    ext i <;> simp [channel,direction]
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      simp [direction]

/-- A given merged raise/lower word has exactly two choices of common
history channel per event, with no additional factorial. -/
theorem common_channel_sum (k : ℕ) (F : Word k→ℝ) :
    (∑ a : Marked k,F (direction k a))=(2:ℝ)^k*(∑ w : Word k,F w) := by
  calc
    _=∑ p : Word k×Word k,F p.2 :=
      Fintype.sum_equiv (markedEquiv k) _ _ (fun a=>rfl)
    _=∑ _c : Word k,∑ w : Word k,F w := by rw [Fintype.sum_prod_type]
    _=_ := by simp [Fintype.card_fun,nsmul_eq_mul,Word]

abbrev Occ (m : ℕ) := Fin (m+1)

def ladder (m : ℕ) (up : Bool) (a b : Occ m) : ℝ :=
  if up then
    if b.val=a.val+1 then Real.sqrt (b.val:ℝ) else 0
  else
    if a.val=b.val+1 then Real.sqrt (a.val:ℝ) else 0

theorem ladder_nonneg (m : ℕ) (u : Bool) (a b : Occ m) : 0≤ladder m u a b := by
  unfold ladder
  split <;> split <;> positivity

theorem ladder_destination_unique (m : ℕ) (u : Bool) (a b c : Occ m)
    (hb : ladder m u a b≠0) (hc : ladder m u a c≠0) : b=c := by
  cases u
  · have hb' : a.val=b.val+1 := by
      by_contra hn
      simp [ladder,hn] at hb
    have hc' : a.val=c.val+1 := by
      by_contra hn
      simp [ladder,hn] at hc
    apply Fin.ext
    omega
  · have hb' : b.val=a.val+1 := by
      by_contra hn
      simp [ladder,hn] at hb
    have hc' : c.val=a.val+1 := by
      by_contra hn
      simp [ladder,hn] at hc
    apply Fin.ext
    omega

abbrev LocalPath (m k : ℕ) := Fin (k+1)→Occ m
abbrev PairPath (m k : ℕ) := Fin (k+1)→(Occ m×Occ m)

def pairLadder (m : ℕ) (up : Bool) (a b : Occ m×Occ m) : ℝ :=
  ladder m up a.1 b.1*ladder m up a.2 b.2

def localAmp (m k : ℕ) (w : Word k) (p : LocalPath m k) : ℝ :=
  ∏ i : Fin k,ladder m (w i) (p i.castSucc) (p i.succ)

def pairAmp (m k : ℕ) (w : Word k) (p : PairPath m k) : ℝ :=
  ∏ i : Fin k,pairLadder m (w i) (p i.castSucc) (p i.succ)

def leftPath {m k : ℕ} (p : PairPath m k) : LocalPath m k := fun i=>(p i).1
def rightPath {m k : ℕ} (p : PairPath m k) : LocalPath m k := fun i=>(p i).2

theorem pair_amp_factor (m k : ℕ) (w : Word k) (p : PairPath m k) :
    pairAmp m k w p=localAmp m k w (leftPath p)*localAmp m k w (rightPath p) := by
  unfold pairAmp pairLadder localAmp leftPath rightPath
  rw [Finset.prod_mul_distrib]


/-- For a given starting occupation and merged event word, a path with
nonzero ladder product is unique. Thus summing over all finite paths does
not introduce multiplicities relative to summing starting occupations. -/
theorem local_path_unique_of_nonzero (m k : ℕ) (w : Word k)
    (p q : LocalPath m k) (h₀ : p 0=q 0)
    (hp : localAmp m k w p≠0) (hq : localAmp m k w q≠0) : p=q := by
  have hstep (u : LocalPath m k) (hu : localAmp m k w u≠0) (i : Fin k) :
      ladder m (w i) (u i.castSucc) (u i.succ)≠0 := by
    intro hz
    apply hu
    unfold localAmp
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  apply funext
  intro i
  induction i using Fin.induction with
  | zero => exact h₀
  | succ i hi =>
    have hp' := hstep p hp i
    have hq' := hstep q hq i
    rw [← hi] at hq'
    exact ladder_destination_unique m (w i) (p i.castSucc) (p i.succ) (q i.succ) hp' hq'

def localDiagonal (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ) (p : LocalPath m k) : ℝ :=
  Real.exp (-β*(∑ i,T i*onsite U μ (p i).val))

def pairDiagonal (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ) (p : PairPath m k) : ℝ :=
  Real.exp (-β*(∑ i,T i*(onsite U μ (p i).1.val+onsite U μ (p i).2.val)))

theorem pair_diagonal_factor (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (p : PairPath m k) :
    pairDiagonal m k β U μ T p =
      localDiagonal m k β U μ T (leftPath p)*localDiagonal m k β U μ T (rightPath p) := by
  unfold pairDiagonal localDiagonal leftPath rightPath
  rw [← Real.exp_add]
  congr 1
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

def localClosed {m k : ℕ} (p : LocalPath m k) : Prop :=
  p 0=p (Fin.last k)

def pairClosed {m k : ℕ} (p : PairPath m k) : Prop :=
  p 0=p (Fin.last k)

instance {m k : ℕ} (p : LocalPath m k) : Decidable (localClosed p) :=
  inferInstanceAs (Decidable (p 0=p (Fin.last k)))

instance {m k : ℕ} (p : PairPath m k) : Decidable (pairClosed p) :=
  inferInstanceAs (Decidable (p 0=p (Fin.last k)))

theorem pair_closed_iff {m k : ℕ} (p : PairPath m k) :
    pairClosed p ↔ localClosed (leftPath p) ∧ localClosed (rightPath p) := by
  unfold pairClosed localClosed leftPath rightPath
  exact Prod.ext_iff

def localWeight (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (w : Word k) (p : LocalPath m k) : ℝ :=
  if localClosed p then localAmp m k w p*localDiagonal m k β U μ T p else 0

def pairWeight (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (w : Word k) (p : PairPath m k) : ℝ :=
  if pairClosed p then pairAmp m k w p*pairDiagonal m k β U μ T p else 0

theorem pair_weight_factor (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (w : Word k) (p : PairPath m k) :
    pairWeight m k β U μ T w p =
      localWeight m k β U μ T w (leftPath p)*localWeight m k β U μ T w (rightPath p) := by
  unfold pairWeight localWeight
  simp only [pair_closed_iff]
  by_cases h1 : localClosed (leftPath p) <;> by_cases h2 : localClosed (rightPath p) <;>
    simp [h1,h2,pair_amp_factor,pair_diagonal_factor] <;> ring

def pairPathEquiv (m k : ℕ) : PairPath m k ≃ LocalPath m k×LocalPath m k where
  toFun p := (leftPath p,rightPath p)
  invFun p := fun i=>(p.1 i,p.2 i)
  left_inv p := by ext i <;> rfl
  right_inv p := by cases p; rfl

/-- Squaring the actual finite local occupation-history weight doubles the
occupation path but keeps the same merged direction word and durations. -/
theorem squared_local_history (m k : ℕ) (β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (w : Word k) :
    (∑ p : LocalPath m k, localWeight m k β U μ T w p)^2 =
      ∑ p : PairPath m k,pairWeight m k β U μ T w p := by
  rw [pow_two,Finset.sum_mul_sum]
  have h :
      (∑ p : PairPath m k,pairWeight m k β U μ T w p)=
        ∑ z : LocalPath m k×LocalPath m k,
          localWeight m k β U μ T w z.1*localWeight m k β U μ T w z.2 :=
    Fintype.sum_equiv (pairPathEquiv m k) _ _ (pair_weight_factor m k β U μ T w)
  rw [h,Fintype.sum_prod_type]

end
end WindingTwoCopy
