import AABDrift
open Finset
noncomputable section
namespace OnlineTreeControl

def feasible {K : ℕ} (z : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ smallMass K z ≤ 1

def drift {K : ℕ} (z : Fin K → ℝ) (q : Fin K → Fin K → ℝ)
    (g : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∑ i, ∑ j, (pairRate z i j*q i j) * smallJump i j k) +
    ∑ i, (giantRate z i*g i) * giantJump i k

def euler {K : ℕ} (z : Fin K → ℝ) (q : Fin K → Fin K → ℝ)
    (g : Fin K → ℝ) (dt : ℝ) (k : Fin K) : ℝ := z k + dt * drift z q g k

theorem weightedComponent_le_one {K : ℕ} {z : Fin K → ℝ} (hz : feasible z) (k : Fin K) :
    ((k.val+1:ℕ):ℝ) * z k ≤ 1 :=
  (single_le_sum (f := fun i : Fin K => ((i.val+1:ℕ):ℝ) * z i)
    (fun i _ => mul_nonneg (by positivity) (hz.1 i)) (mem_univ k)).trans hz.2

theorem z_le_one {K : ℕ} {z : Fin K → ℝ} (hz : feasible z) (k : Fin K) :
    z k ≤ 1 := by
  have h : (1:ℝ) ≤ ((k.val+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k.val+1 by omega)
  have h' := mul_le_mul_of_nonneg_right h (hz.1 k)
  rw [one_mul] at h'
  exact h'.trans (weightedComponent_le_one hz k)

theorem pairRate_nonneg {K : ℕ} {z : Fin K → ℝ} (hz : feasible z) (i j : Fin K) :
    0 ≤ pairRate z i j := by
  unfold pairRate
  split
  · positivity
  · split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hz.1 i)) (by positivity)) (hz.1 j)
    · simp

theorem giantRate_nonneg {K : ℕ} {z : Fin K → ℝ} (hz : feasible z) (i : Fin K) :
    0 ≤ giantRate z i := by
  unfold giantRate giantMass
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (by positivity)) (hz.1 i)

theorem pairRate_pin_bound {K : ℕ} {z : Fin K → ℝ} (hz : feasible z)
    (i j k : Fin K) (h : k=i ∨ k=j) :
    pairRate z i j ≤ K*z k := by
  have hw (i : Fin K) : ((i.val+1:ℕ):ℝ) * z i ≤ K*z i := by
    apply mul_le_mul_of_nonneg_right _ (hz.1 i)
    exact_mod_cast (show i.val+1 ≤ K by have := i.isLt; omega)
  unfold pairRate
  split
  · rename_i hij
    subst j
    have hki : k=i := h.elim id id
    subst k
    have hx : 0 ≤ ((i.val+1:ℕ):ℝ)*z i := mul_nonneg (by positivity) (hz.1 i)
    have hle := weightedComponent_le_one hz i
    have hh := mul_le_mul_of_nonneg_right hle hx
    nlinarith [hw i]
  · split
    · rcases h with hi | hj
      · rw [hi]
        calc
          _ = (((i.val+1:ℕ):ℝ)*z i)*(((j.val+1:ℕ):ℝ)*z j) := by ring
          _ ≤ (((i.val+1:ℕ):ℝ)*z i)*1 :=
            mul_le_mul_of_nonneg_left (weightedComponent_le_one hz j) (mul_nonneg (by positivity) (hz.1 i))
          _ ≤ _ := by simpa using hw i
      · rw [hj]
        calc
          _ = (((j.val+1:ℕ):ℝ)*z j)*(((i.val+1:ℕ):ℝ)*z i) := by ring
          _ ≤ (((j.val+1:ℕ):ℝ)*z j)*1 :=
            mul_le_mul_of_nonneg_left (weightedComponent_le_one hz i) (mul_nonneg (by positivity) (hz.1 j))
          _ ≤ _ := by simpa using hw j
    · exact mul_nonneg (Nat.cast_nonneg _) (hz.1 k)

theorem giantRate_pin_bound {K : ℕ} {z : Fin K → ℝ} (hz : feasible z) (i : Fin K) :
    giantRate z i ≤ K*z i := by
  have hm : 0 ≤ smallMass K z := sum_nonneg fun j _ => mul_nonneg (by positivity) (hz.1 j)
  unfold giantRate giantMass
  have hi : ((i.val+1:ℕ):ℝ) ≤ K := by exact_mod_cast (show i.val+1 ≤ K by have := i.isLt; omega)
  have hh := mul_le_mul_of_nonneg_right (show 1-smallMass K z ≤ 1 by linarith) (show 0 ≤ ((i.val+1:ℕ):ℝ) by positivity)
  have hj := mul_le_mul_of_nonneg_right (hh.trans (by simpa using hi)) (hz.1 i)
  exact hj

theorem loss_bound {K : ℕ} {z : Fin K → ℝ} (hz : feasible z)
    (q : Fin K → Fin K → ℝ) (g : Fin K → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hq : ∀ i j, q i j ∈ Set.Icc (0:ℝ) M)
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) M) (k : Fin K) :
    -(M*(2*(K:ℝ)^3+(K:ℝ)^2))*z k ≤ drift z q g k := by
  have hz0 := hz.1 k
  have hA (i j : Fin K) : -2*(K:ℝ)*M*z k ≤
      (pairRate z i j*q i j) * smallJump i j k := by
    have hp := pairRate_nonneg hz i j
    have ht : 0 ≤ pairRate z i j*q i j := mul_nonneg hp (hq i j).1
    have hm : 0 ≤ mergedAtom i j k := by unfold mergedAtom; split <;> norm_num
    by_cases hk : k=i ∨ k=j
    · have hpin := pairRate_pin_bound hz i j k hk
      have hcoef : pairRate z i j*q i j ≤ K*z k*M :=
        (mul_le_mul_of_nonneg_left (hq i j).2 hp).trans
          (mul_le_mul_of_nonneg_right hpin hM)
      have hJ : -2 ≤ smallJump i j k := by
        unfold smallJump atom
        split <;> split <;> linarith
      have hT := mul_le_mul_of_nonneg_left hJ ht
      linarith
    · have he : smallJump i j k = mergedAtom i j k := by
        simp [smallJump, atom, not_or.mp hk]
      rw [he]
      nlinarith [mul_nonneg ht hm, show 0 ≤ 2*(K:ℝ)*M*z k by positivity]
  have hB (i : Fin K) : -(K:ℝ)*M*z k ≤
      (giantRate z i*g i) * giantJump i k := by
    by_cases hk : k=i
    · subst k
      have h := (mul_le_mul_of_nonneg_left (hg i).2 (giantRate_nonneg hz i)).trans
        (mul_le_mul_of_nonneg_right (giantRate_pin_bound hz i) hM)
      simp only [giantJump, atom, if_true, mul_neg, mul_one]
      linarith
    · simp only [giantJump, atom, hk, if_false, neg_zero, mul_zero]
      nlinarith [show 0 ≤ (K:ℝ)*M*z k by positivity]
  have hA' := sum_le_sum (s := (univ : Finset (Fin K))) fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin K))) fun j _ => hA i j
  have hB' := sum_le_sum (s := (univ : Finset (Fin K))) fun i _ => hB i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hA' hB'
  unfold drift
  linarith [show -(M*(2*(K:ℝ)^3+(K:ℝ)^2))*z k =
    (K:ℝ)*((K:ℝ)*(-2*(K:ℝ)*M*z k)) + (K:ℝ)*(-(K:ℝ)*M*z k) by ring]

theorem giantJump_mass_nonpos {K : ℕ} (i : Fin K) :
    smallMass K (giantJump i) ≤ 0 := by
  have he : smallMass K (giantJump i) = -smallMass K (atom i) := by
    simp [smallMass, giantJump, ← Finset.sum_neg_distrib]
  rw [he, atom_mass]
  exact neg_nonpos.mpr (by positivity)

theorem drift_mass_nonpos {K : ℕ} {z : Fin K → ℝ} (hz : feasible z)
    (q : Fin K → Fin K → ℝ) (g : Fin K → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hg : ∀ i, 0 ≤ g i) :
    smallMass K (drift z q g) ≤ 0 := by
  have he :
      smallMass K (drift z q g) =
        (∑ i, ∑ j, (pairRate z i j*q i j) * smallMass K (smallJump i j)) +
          ∑ i, (giantRate z i*g i) * smallMass K (giantJump i) := by
    simp only [smallMass, drift, mul_add, mul_sum, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · rw [sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
  rw [he]
  exact add_nonpos
    (sum_nonpos fun i _ => sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pairRate_nonneg hz i j) (hq i j))
        (smallJump_mass_nonpos i j))
    (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (giantRate_nonneg hz i) (hg i))
        (giantJump_mass_nonpos i))

theorem feasible_euler {K : ℕ} {z : Fin K → ℝ} (hz : feasible z)
    (q : Fin K → Fin K → ℝ) (g : Fin K → ℝ) (M dt : ℝ)
    (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hc : dt*(M*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (hq : ∀ i j, q i j ∈ Set.Icc (0:ℝ) M) (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) M) :
    feasible (euler z q g dt) := by
  constructor
  · intro k
    have h := mul_le_mul_of_nonneg_left (loss_bound hz q g M hM hq hg k) hdt
    have hn := mul_nonneg (sub_nonneg.mpr hc) (hz.1 k)
    unfold euler
    linarith only [h, hn]
  · have he : smallMass K (euler z q g dt) =
        smallMass K z + dt * smallMass K (drift z q g) := by
      simp only [smallMass, euler, mul_add, sum_add_distrib, mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he]
    have hm := mul_nonpos_of_nonneg_of_nonpos hdt
      (drift_mass_nonpos hz q g (fun i j => (hq i j).1) (fun i => (hg i).1))
    linarith [hz.2]

#print axioms loss_bound
#print axioms feasible_euler
end OnlineTreeControl
