import AABModel
open Finset
noncomputable section
namespace OnlineTreeControl

abbrev RatState (K : ℕ) := Fin K → ℚ
abbrev RatRates (K : ℕ) := (Fin K × Fin K ⊕ Fin K) → ℚ

def ratSmallMass {K : ℕ} (z : RatState K) : ℚ :=
  ∑ i, ((i.val+1:ℕ):ℚ)*z i

def ratPairRate {K : ℕ} (z : RatState K) (i j : Fin K) : ℚ :=
  if i=j then (((i.val+1:ℕ):ℚ)*z i)^2/2
  else if i<j then ((i.val+1:ℕ):ℚ)*z i*((j.val+1:ℕ):ℚ)*z j else 0

def ratGiantRate {K : ℕ} (z : RatState K) (i : Fin K) : ℚ :=
  (1-ratSmallMass z)*((i.val+1:ℕ):ℚ)*z i

def ratAtom {K : ℕ} (i j : Fin K) : ℚ := if j=i then 1 else 0

def ratSmallJump {K : ℕ} (i j k : Fin K) : ℚ :=
  (if k.val+1 = (i.val+1)+(j.val+1) then 1 else 0)-ratAtom i k-ratAtom j k

def ratDynamics {K : ℕ} (z : RatState K) (u : RatRates K) (k : Fin K) : ℚ :=
  (∑ i, ∑ j, (ratPairRate z i j*u (.inl (i,j)))*ratSmallJump i j k) +
  ∑ i, (ratGiantRate z i*u (.inr i))*(-ratAtom i k)

def ratRunning {K : ℕ} (z : RatState K) (u : RatRates K) : ℚ :=
  (∑ i, ∑ j, ratPairRate z i j*(u (.inl (i,j)))^2/2) +
  ∑ i, ratGiantRate z i*(u (.inr i))^2/2

def ratEuler {K : ℕ} (dt : ℚ) (u : ℕ → RatRates K) : ℕ → RatState K
  | 0 => fun i => if i.val=0 then 1 else 0
  | j+1 => fun i => ratEuler dt u j i + dt * ratDynamics (ratEuler dt u j) (u j) i

def realEuler {K : ℕ} (dt : ℝ) (u : ℕ → Rates K) : ℕ → State K
  | 0 => initial K
  | j+1 => fun i => realEuler dt u j i + dt * dynamics (realEuler dt u j) (u j) i

def ratMeshCost {K : ℕ} (dt A : ℚ) (N : ℕ) (u : ℕ → RatRates K) : ℚ :=
  dt*(∑ j ∈ Finset.range N, ratRunning (ratEuler dt u j) (u j)) +
  A * ∑ i, ratEuler dt u N i

def realMeshCost {K : ℕ} (dt A : ℝ) (N : ℕ) (u : ℕ → Rates K) : ℝ :=
  dt*(∑ j ∈ Finset.range N, running (realEuler dt u j) (u j)) +
  terminal A (realEuler dt u N)

theorem ratPairRate_cast {K : ℕ} (z : RatState K) (i j : Fin K) :
    (ratPairRate z i j:ℝ) = pairRate (fun k => (z k:ℝ)) i j := by
  unfold ratPairRate pairRate
  split <;> simp_all
  split <;> push_cast <;> rfl

theorem ratGiantRate_cast {K : ℕ} (z : RatState K) (i : Fin K) :
    (ratGiantRate z i:ℝ) = giantRate (fun k => (z k:ℝ)) i := by
  unfold ratGiantRate ratSmallMass giantRate giantMass smallMass
  push_cast
  rfl

theorem ratAtom_cast {K : ℕ} (i j : Fin K) :
    (ratAtom i j:ℝ) = atom i j := by
  unfold ratAtom atom
  split <;> simp_all

theorem ratSmallJump_cast {K : ℕ} (i j k : Fin K) :
    (ratSmallJump i j k:ℝ) = smallJump i j k := by
  unfold ratSmallJump smallJump mergedAtom
  push_cast
  rw [ratAtom_cast, ratAtom_cast]
  split <;> simp_all

theorem ratDynamics_cast {K : ℕ} (z : RatState K) (u : RatRates K) (k : Fin K) :
    (ratDynamics z u k:ℝ) = dynamics (fun i => (z i:ℝ)) (fun i => (u i:ℝ)) k := by
  unfold ratDynamics dynamics drift qOf gOf giantJump
  push_cast
  simp only [ratPairRate_cast, ratGiantRate_cast, ratSmallJump_cast, ratAtom_cast]

theorem ratRunning_cast {K : ℕ} (z : RatState K) (u : RatRates K) :
    (ratRunning z u:ℝ) = running (fun i => (z i:ℝ)) (fun i => (u i:ℝ)) := by
  unfold ratRunning running qOf gOf
  push_cast
  simp only [ratPairRate_cast, ratGiantRate_cast]

theorem ratEuler_cast {K : ℕ} (dt : ℚ) (u : ℕ → RatRates K) (n : ℕ) :
    (fun i => (ratEuler dt u n i:ℝ)) = realEuler dt (fun j i => (u j i:ℝ)) n := by
  induction n with
  | zero =>
    funext i
    unfold ratEuler realEuler initial
    split <;> simp_all
  | succ n ih =>
    funext i
    unfold ratEuler realEuler
    push_cast
    rw [ratDynamics_cast, ih]
    have hi := congrFun ih i
    exact congrArg (fun w => w + (dt:ℝ)*dynamics (realEuler dt (fun j l => (u j l:ℝ)) n) (fun j => (u n j:ℝ)) i) hi

theorem ratMeshCost_exact {K : ℕ} (dt A : ℚ) (N : ℕ) (u : ℕ → RatRates K) :
    (ratMeshCost dt A N u:ℝ) = realMeshCost dt A N (fun j i => (u j i:ℝ)) := by
  unfold ratMeshCost realMeshCost terminal
  push_cast
  simp_rw [ratRunning_cast, ratEuler_cast]

#print axioms ratMeshCost_exact
end OnlineTreeControl
