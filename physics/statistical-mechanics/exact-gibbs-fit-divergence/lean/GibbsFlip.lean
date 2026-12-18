import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace GibbsFlip
noncomputable section
def put (e : ℤ → Bool) (b : Bool) (i : ℤ) := if i=0 then b else e i
def allPlus (_ : ℤ) := true
def blocked (r : ℤ) (i : ℤ) : Bool := decide (-r ≤ i ∧ i ≤ r)
def cost (E : (ℤ → Bool) → ℝ) (e : ℤ → Bool) := E (put e true) - E (put e false)
def detect (r : ℤ) (E : (ℤ → Bool) → ℝ) := cost E allPlus - cost E (blocked r)
def window {m : ℕ} (j : ℕ) (k : Fin m) : ℤ := (k.val : ℤ) - (j : ℤ)
def localY (m j : ℕ) (s : ℤ → Bool) : ℝ :=
  if ∀ k : Fin m, s (window j k) = true then (m:ℝ)⁻¹ else 0
def Y (m : ℕ) (s : ℤ → Bool) := ∑ j ∈ Finset.range m, localY m j s
theorem localY_minus (m j : ℕ) (hj : j<m) (e : ℤ → Bool) :
    localY m j (put e false) = 0 := by
  classical
  unfold localY
  rw [if_neg]
  intro h
  simpa [window,put] using h ⟨j,hj⟩
theorem localY_all (m j : ℕ) : localY m j (put allPlus true) = (m:ℝ)⁻¹ := by
  classical
  have h : ∀ k : Fin m, put allPlus true (window j k) = true := by
    intro k
    simp [put,allPlus]
  simp [localY,h]
theorem localY_blocked (m j : ℕ) (r : ℤ) (hr : 0 ≤ r)
    (hm : 2*r+1 < (m:ℤ)) :
    localY m j (put (blocked r) true) = 0 := by
  classical
  unfold localY
  rw [if_neg]
  intro h
  by_cases hj : (j:ℤ) > r
  · have hk : (0:ℕ) < m := by omega
    have hz : (0:ℤ) - (j:ℤ) ≠ 0 := by omega
    have hb : ¬ (-r ≤ (0:ℤ)-(j:ℤ) ∧ (0:ℤ)-(j:ℤ) ≤ r) := by omega
    have hc := h ⟨0,hk⟩
    change put (blocked r) true ((0:ℤ)-(j:ℤ)) = true at hc
    simp only [put,if_neg hz,blocked,decide_eq_true_eq] at hc
    exact hb hc
  · have hk : m-1 < m := by omega
    have hz : ((m-1:ℕ):ℤ) - (j:ℤ) ≠ 0 := by omega
    have hb : ¬ (-r ≤ ((m-1:ℕ):ℤ)-(j:ℤ) ∧ ((m-1:ℕ):ℤ)-(j:ℤ) ≤ r) := by omega
    have hc := h ⟨m-1,hk⟩
    change put (blocked r) true (((m-1:ℕ):ℤ)-(j:ℤ)) = true at hc
    simp only [put,if_neg hz,blocked,decide_eq_true_eq] at hc
    exact hb hc
theorem detectY (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hm : 2*r+1 < (m:ℤ)) :
    detect r (Y m) = 1 := by
  have hp : m ≠ 0 := by omega
  have hpr : (m:ℝ) ≠ 0 := by exact_mod_cast hp
  have hminus (e : ℤ → Bool) : Y m (put e false)=0 := by
    unfold Y
    refine Finset.sum_eq_zero ?_
    intro j hj
    exact localY_minus m j (Finset.mem_range.mp hj) e
  have hblocked : Y m (put (blocked r) true)=0 := by
    unfold Y
    exact Finset.sum_eq_zero (fun j _ => localY_blocked m j r hr hm)
  unfold detect cost
  rw [hminus,hminus,hblocked]
  simp [Y,localY_all,hpr]
def Local (r : ℤ) (E : (ℤ → Bool) → ℝ) : Prop :=
  ∀ s t, (∀ i, -r ≤ i → i ≤ r → s i = t i) → E s = E t
theorem detectLocal (E : (ℤ → Bool) → ℝ) (r : ℤ) (h : Local r E) :
    detect r E = 0 := by
  have he (b : Bool) : E (put allPlus b) = E (put (blocked r) b) := by
    apply h
    intro i h1 h2
    simp [put,allPlus,blocked,h1,h2]
  simp [detect,cost,he]
def spin (b : Bool) : ℝ := if b then 1 else -1
def X (r : ℤ) (s : ℤ → Bool) : ℝ := -(spin (s (-r)) * spin (s 0)) - spin (s 0)*spin (s r)
theorem localX (r : ℤ) (hr : 0 ≤ r) : Local r (X r) := by
  intro s t h
  unfold X
  rw [h (-r) (by omega) (by omega), h 0 (by omega) (by omega), h r (by omega) (by omega)]
def gapE (W Aminus : (ℤ → Bool) → ℝ) (r : ℤ) (m : ℕ) (θ a M : ℝ) (s : ℤ → Bool) :=
  W s + θ*(X r s + (16*M/a)*Y m s) - (Aminus s + a*X r s)
theorem detection_scaled (W Aminus : (ℤ → Bool) → ℝ) (r : ℤ) (m : ℕ) (θ a M : ℝ)
    (hr : 0 ≤ r) (hm : 2*r+1 < (m:ℤ)) (hW : Local r W) (hA : Local r Aminus) :
    detect r (gapE W Aminus r m θ a M) = 16*M*θ/a := by
  have hx := detectLocal (X r) r (localX r hr)
  have hw := detectLocal W r hW
  have ha := detectLocal Aminus r hA
  have hy := detectY m r hr hm
  have hlinear : detect r (gapE W Aminus r m θ a M) =
    detect r W + (θ-a)*detect r (X r) - detect r Aminus + θ*(16*M/a)*detect r (Y m) := by
    unfold detect cost gapE
    ring
  rw [hlinear,hx,hw,ha,hy]
  ring
theorem coeff_obstruction (W Aminus : (ℤ → Bool) → ℝ) (r : ℤ) (m : ℕ) (θ a M Q : ℝ)
    (hr : 0 ≤ r) (hm : 2*r+1 < (m:ℤ)) (hW : Local r W) (hA : Local r Aminus)
    (ha : 0 < a) (hM : 0 < M) (hQ : Q ≤ 2*M)
    (hbound : |detect r (gapE W Aminus r m θ a M)| ≤ 4*Q) :
    |16*M*θ/a| ≤ 8*M ∧ |θ| ≤ a/2 := by
  rw [detection_scaled W Aminus r m θ a M hr hm hW hA] at hbound
  have ht : |16*M*θ/a| ≤ 8*M := by linarith
  refine ⟨ht,?_⟩
  rw [abs_div,abs_mul,abs_of_pos (show 0 < 16*M by positivity),abs_of_pos ha,div_le_iff₀ ha] at ht
  by_contra! hh
  have hn := mul_pos hM (sub_pos.mpr hh)
  nlinarith only [ht, hn]
theorem translates_touching_zero (m : ℕ) (a : ℤ) :
    (a ≤ 0 ∧ 0 < a+(m:ℤ)) ↔
      ∃ j ∈ Finset.range m, a = -(j:ℤ) := by
  constructor
  · intro h
    let j := (-a).toNat
    have hj : (j:ℤ) = -a := Int.toNat_of_nonneg (by omega)
    refine ⟨j, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  · rintro ⟨j,hj,rfl⟩
    have := Finset.mem_range.mp hj
    omega

theorem local_bound_detect (r : ℤ) (E : (ℤ → Bool) → ℝ) (Q : ℝ)
    (h : ∀ s, |E s| ≤ Q) : |detect r E| ≤ 4*Q := by
  apply abs_le.mpr
  have h1 := abs_le.mp (h (put allPlus true))
  have h2 := abs_le.mp (h (put allPlus false))
  have h3 := abs_le.mp (h (put (blocked r) true))
  have h4 := abs_le.mp (h (put (blocked r) false))
  unfold detect cost
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

def punched (r : ℤ) (i : ℤ) : Bool := decide (i ≠ r)
theorem bond_cost_detect (r : ℤ) (hr : 0 < r) :
    cost (X r) allPlus - cost (X r) (punched r) = -4 := by
  have h1 : (-r:ℤ) ≠ 0 := by omega
  have h2 : r ≠ 0 := by omega
  have h3 : (-r:ℤ) ≠ r := by omega
  norm_num [cost, X, spin, put, allPlus, punched,h1,h2,h3]
theorem local_cost_punch (E : (ℤ → Bool) → ℝ) (R r : ℤ)
    (h : Local R E) (hR : R < r) :
    cost E allPlus = cost E (punched r) := by
  have he (b : Bool) : E (put allPlus b) = E (put (punched r) b) := by
    apply h
    intro i _ hi
    have hh : i ≠ r := by omega
    simp [put, allPlus, punched, hh]
  simp [cost, he]
#print axioms detectY
#print axioms detectLocal
#print axioms coeff_obstruction
#print axioms bond_cost_detect
end
end GibbsFlip
