import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Klein–Gordon Stokes series (pure focusing cubic), the all-mode real norm
certificate in §6. The Fourier/Wiener equations are the explicit input interface,
not a formalization of the analytic PDE/Borel jump. -/
namespace KGStokes
open scoped BigOperators
open Filter Topology
noncomputable section

def w (m i : ℕ) : ℝ := 1 / ((2*m).choose (2*i) : ℝ)
def S (m : ℕ) : ℝ := ∑ i ∈ Finset.Ico 1 m, w m i

private lemma w_nonneg (m i : ℕ) : 0 ≤ w m i := by unfold w; positivity

private lemma choose_inc (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero => have h : a = 0 := by omega
            subst a
            exact le_rfl
  | succ b ih =>
      by_cases h : a = b + 1
      · subst a; exact le_rfl
      · exact (ih (by omega) (by omega)).trans
          (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_sym_lower (m lo i : ℕ) (hlo : lo ≤ 2*i)
    (hhi : 2*i + lo ≤ 2*m) : (2*m).choose lo ≤ (2*m).choose (2*i) := by
  have hhalf : (2*m)/2 = m := by omega
  by_cases hi : 2*i ≤ m
  · exact choose_inc _ _ _ hlo (by omega)
  · have hx : 2*i ≤ 2*m := by omega
    rw [← Nat.choose_symm hx]
    exact choose_inc _ _ _ (by omega) (by omega)

private lemma choose_two_real (m : ℕ) (hm : 2 ≤ m) :
    ((2*m).choose 2 : ℝ) = (m : ℝ)*(2*(m : ℝ)-1) := by
  have hn := Nat.descFactorial_eq_factorial_mul_choose (2*m) 2
  norm_num [Nat.descFactorial_succ] at hn
  have hsub : (↑(2*m-1) : ℝ) = 2*(m:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ 2*m by omega)]; push_cast; ring
  have hcast := congrArg (fun z : ℕ => (z : ℝ)) hn
  push_cast at hcast
  rw [hsub] at hcast
  linarith [hcast]

private lemma choose_four_real (m : ℕ) (hm : 4 ≤ m) :
    ((2*m).choose 4 : ℝ) =
      (m : ℝ)*(2*(m:ℝ)-1)*((m:ℝ)-1)*(2*(m:ℝ)-3)/6 := by
  have hn := Nat.descFactorial_eq_factorial_mul_choose (2*m) 4
  norm_num [Nat.descFactorial_succ] at hn
  have hs1 : (↑(2*m-1) : ℝ) = 2*(m:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ 2*m by omega)]; push_cast; ring
  have hs2 : (↑(2*m-2) : ℝ) = 2*(m:ℝ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ 2*m by omega)]; push_cast; ring
  have hs3 : (↑(2*m-3) : ℝ) = 2*(m:ℝ)-3 := by
    rw [Nat.cast_sub (show 3 ≤ 2*m by omega)]; push_cast; ring
  have hc := congrArg (fun z : ℕ => (z : ℝ)) hn
  push_cast at hc
  rw [hs1, hs2, hs3] at hc
  norm_num [Nat.factorial] at hc
  linarith only [hc]

private lemma w_le (m lo i : ℕ) (hm : lo ≤ 2*m) (hlo : lo ≤ 2*i)
    (hhi : 2*i + lo ≤ 2*m) :
    w m i ≤ 1 / ((2*m).choose lo : ℝ) := by
  unfold w
  exact one_div_le_one_div_of_le (by exact_mod_cast Nat.choose_pos hm)
    (by exact_mod_cast choose_sym_lower m lo i hlo hhi)

private lemma S_small (m : ℕ) : S m ≤ 1/6 := by
  by_cases hm : 2 ≤ m
  · have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hD : 0 < (m:ℝ)*(2*(m:ℝ)-1) := mul_pos (by linarith) (by linarith)
    have har : ∀ i ∈ Finset.Ico 1 m, w m i ≤ 1 / ((2*m).choose 2 : ℝ) := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      exact w_le _ _ _ (by omega) (by omega) (by omega)
    unfold S
    calc
      _ ≤ (Finset.Ico 1 m).card • (1 / ((2*m).choose 2 : ℝ)) :=
        Finset.sum_le_card_nsmul _ _ _ har
      _ = ((m:ℝ)-1) * (1/((m:ℝ)*(2*(m:ℝ)-1))) := by
        rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), choose_two_real m hm]
        norm_num
      _ ≤ 1/6 := by
        rw [← div_eq_mul_one_div, div_le_iff₀ hD]
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith)
          (show 0 ≤ 2*(m:ℝ)-3 by linarith)]
  · interval_cases m <;> norm_num [S, w, Finset.Ico_eq_empty]

private lemma S_fast (m : ℕ) (hm : 2 ≤ m) :
    S m ≤ (7/5:ℝ)/(m:ℝ)^2 := by
  by_cases h4 : 4 ≤ m
  · have hm' : (4:ℝ) ≤ m := by exact_mod_cast h4
    have h0 : 0 < (m:ℝ) := by linarith
    have h1 : 0 < 2*(m:ℝ)-1 := by linarith
    have h2 : 0 < (m:ℝ)-1 := by linarith
    have h3 : 0 < 2*(m:ℝ)-3 := by linarith
    have hz : m-1+1=m := by omega
    have hS : S m = w m 1 + (∑ i ∈ Finset.Ico 2 (m-1), w m i) + w m (m-1) := by
      unfold S
      rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ m)]
      have hpart : (∑ i ∈ Finset.Ico 2 m, w m i) =
          (∑ i ∈ Finset.Ico 2 (m-1), w m i) + w m (m-1) := by
        nth_rw 1 [← hz]
        exact Finset.sum_Ico_succ_top (by omega : 2 ≤ m-1) (w m)
      rw [hpart]
      simp <;> ring
    have hw_sym : w m (m-1) = w m 1 := by
      have he : 2*(m-1) = 2*m-2 := by omega
      unfold w
      rw [he, Nat.choose_symm (by omega : 2 ≤ 2*m)]
    have hInt :
        (∑ i ∈ Finset.Ico 2 (m-1), w m i) ≤ ((m:ℝ)-3) *
          (1 / ((2*m).choose 4 : ℝ)) := by
      calc
        _ ≤ (Finset.Ico 2 (m-1)).card • (1 / ((2*m).choose 4 : ℝ)) := by
          apply Finset.sum_le_card_nsmul
          intro i hi
          have hi' := Finset.mem_Ico.mp hi
          exact w_le _ _ _ (by omega) (by omega) (by omega)
        _ = _ := by
          rw [Nat.card_Ico, nsmul_eq_mul, show m-1-2=m-3 by omega,
            Nat.cast_sub (by omega : 3 ≤ m)]
          norm_num
    have hraw : S m ≤ 2/((m:ℝ)*(2*(m:ℝ)-1)) +
        6*((m:ℝ)-3)/((m:ℝ)*(2*(m:ℝ)-1)*((m:ℝ)-1)*(2*(m:ℝ)-3)) := by
      rw [hS, hw_sym]
      have hupper := add_le_add_right (add_le_add_left hInt (w m 1)) (w m 1)
      refine hupper.trans_eq ?_
      unfold w
      norm_num only [Nat.reduceMul]
      rw [choose_two_real m (by omega), choose_four_real m h4]
      field_simp
      <;> ring
    have hcubic : 0 ≤ 4*(m:ℝ)^3-36*(m:ℝ)^2+83*(m:ℝ)-3 := by
      by_cases h : m = 4
      · subst m; norm_num
      · have hh : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
        have hex : 4*(m:ℝ)^3-36*(m:ℝ)^2+83*(m:ℝ)-3 =
            12+23*((m:ℝ)-5)+24*((m:ℝ)-5)^2+4*((m:ℝ)-5)^3 := by ring
        have hh' : 0 ≤ (m:ℝ)-5 := sub_nonneg.mpr hh
        rw [hex]
        positivity
    have hterm1 : 2*(m:ℝ)/(2*(m:ℝ)-1) ≤ 8/7 := by
      rw [div_le_iff₀ h1]
      linarith
    have hterm2 : 6*(m:ℝ)*((m:ℝ)-3) /
        (((m:ℝ)-1)*(2*(m:ℝ)-1)*(2*(m:ℝ)-3)) ≤ 1/4 := by
      rw [div_le_iff₀ (mul_pos (mul_pos h2 h1) h3)]
      linarith only [hcubic]
    rw [le_div_iff₀ (sq_pos_of_pos h0)]
    calc
      S m * (m:ℝ)^2 ≤ _ := mul_le_mul_of_nonneg_right hraw (sq_nonneg _)
      _ = 2*(m:ℝ)/(2*(m:ℝ)-1) +
          6*(m:ℝ)*((m:ℝ)-3)/(((m:ℝ)-1)*(2*(m:ℝ)-1)*(2*(m:ℝ)-3)) := by
        field_simp
        <;> ring
      _ ≤ 8/7 + 1/4 := add_le_add hterm1 hterm2
      _ ≤ 7/5 := by norm_num
  · interval_cases m <;>
      norm_num [S, w, Nat.choose, show Finset.Ico 1 2 = {1} by decide,
        show Finset.Ico 1 3 = {1,2} by decide]

/-- Literal envelope for the two-positive-index and three-positive-index
parts of the cubic convolution; it does not impose any decay. -/
def envelope (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  3*(∑ i ∈ Finset.Ico 1 m, w m i * v i * v (m-i)) +
    ∑ i ∈ Finset.Ico 1 m, w m i * v i *
      (∑ j ∈ Finset.Ico 1 (m-i), w (m-i) j * v j * v (m-i-j))

private lemma envelope_decay (v : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ j, 1 ≤ j → j < m → v j ≤ 4/9) :
    envelope v m ≤ (9/10:ℝ)/(m:ℝ)^2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbi : ∀ i ∈ Finset.Ico 1 m, w m i * v i * v (m-i) ≤
      w m i * (4/9:ℝ)^2 := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have a := hv i (by omega) (by omega)
    have b := hv (m-i) (by omega) (by omega)
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a (w_nonneg _ _)) b (hv0 _)
      (mul_nonneg (w_nonneg _ _) (by norm_num))
  have htri : ∀ i ∈ Finset.Ico 1 m, w m i * v i *
      (∑ j ∈ Finset.Ico 1 (m-i), w (m-i) j * v j * v (m-i-j)) ≤
      w m i * ((4/9:ℝ)^2 / 6) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have ha := hv i (by omega) (by omega)
    have hinners : (∑ j ∈ Finset.Ico 1 (m-i), w (m-i) j * v j * v (m-i-j)) ≤
        (4/9:ℝ)^2/6 := by
      calc
        _ ≤ ∑ j ∈ Finset.Ico 1 (m-i), w (m-i) j * (4/9:ℝ)^2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_Ico.mp hj
          have a := hv j (by omega) (by omega)
          have b := hv (m-i-j) (by omega) (by omega)
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left a (w_nonneg _ _)) b (hv0 _)
            (mul_nonneg (w_nonneg _ _) (by norm_num))
        _ = S (m-i) * (4/9:ℝ)^2 := by rw [S, Finset.sum_mul]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right (S_small (m-i)) (sq_nonneg (4/9:ℝ))
          linarith only [h]
    have hv1 : v i ≤ 1 := by linarith
    calc
      _ ≤ w m i * v i * ((4/9:ℝ)^2/6) :=
        mul_le_mul_of_nonneg_left hinners (mul_nonneg (w_nonneg _ _) (hv0 _))
      _ ≤ w m i * 1 * ((4/9:ℝ)^2/6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1 (w_nonneg _ _)) (by norm_num)
      _ = _ := by ring
  have hb := Finset.sum_le_sum hbi
  have ht := Finset.sum_le_sum htri
  rw [← Finset.sum_mul] at hb ht
  unfold envelope
  have hu := S_fast m hm
  unfold S at hu
  have hvd : 0 ≤ (1:ℝ)/(m:ℝ)^2 := by positivity
  rw [div_eq_mul_one_div] at hu ⊢
  linarith only [hb,ht,hu,hvd]

def D (k : ℝ) : ℝ := 2*k*(2*k-1)
def E (k : ℝ) : ℝ := (2*k+1)*(2*k+2)-6
def lo (k : ℝ) : ℝ := 3/20-(11/45)*(1/3-1/k)
def hi (k : ℝ) : ℝ := 1/5+(17/180)*(1/3-1/k)
def vol (x c g : ℕ → ℝ) (k : ℕ) : ℝ := |x k| + |c k| + g k

structure WienerRecurrence (x c g r : ℕ → ℝ) : Prop where
  gpos : ∀ k, 0 ≤ g k
  rpos : ∀ k, 0 ≤ r k
  x1 : x 1 = 1/3
  c1 : c 1 = -1/9
  g1 : g 1 = 0
  x2 : x 2 = 11/54
  c2 : c 2 = -1/81
  g2 : g 2 = 1/54
  x3 : x 3 = 1303/7290
  c3 : |c 3| ≤ (2/5+4/15)/50
  g3 : g 3 ≤ 334/21870
  convolution : ∀ k, 2 ≤ k → r k ≤ envelope (vol x c g) k
  third : ∀ k : ℕ, 4 ≤ k →
    |x k - (1-4/D k)*x (k-1)| ≤
      2/D k*(|c (k-1)|+g (k-1)) + 8/(3*D k)*r (k-1)
  high : ∀ k : ℕ, 4 ≤ k →
    g k ≤ (1/3+8/(3*D k))*g (k-1) + 2/(3*D k)*|x (k-1)| + 8/(9*D k)*r (k-1)
  first : ∀ k : ℕ, 4 ≤ k →
    E k * |c k| ≤ 2*|x k|+(8/3)*r k

private lemma bound_lo (p : ℝ) (hp : 3 ≤ p) : 37/540 ≤ lo p ∧ lo p ≤ 3/20 := by
  have h : 0 ≤ 1 / p := by positivity
  have h' : 1 / p ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hp
  unfold lo
  constructor <;> linarith
private lemma bound_hi (p : ℝ) (hp : 3 ≤ p) : 1/5 ≤ hi p ∧ hi p ≤ 125/540 := by
  have h : 0 ≤ 1 / p := by positivity
  have h' : 1 / p ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hp
  unfold hi
  constructor <;> linarith

private lemma volume_low (x c g r : ℕ → ℝ) (h : WienerRecurrence x c g r) :
    vol x c g 1 ≤ 4/9 ∧ vol x c g 2 ≤ 4/9 := by
  constructor <;> norm_num [vol, h.x1, h.c1, h.g1, h.x2, h.c2, h.g2]

private lemma volume_bound {x c g : ℕ → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hx : lo k ≤ x k ∧ x k ≤ hi k) (hc : |c k| ≤ 1/(4*(k:ℝ)^2)) (hg : g k ≤ 1/(4*(k:ℝ)^2)) :
    vol x c g k ≤ 4/9 := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ x k := by
    have h := (bound_lo _ hk').1
    linarith [hx.1]
  have hp : (1:ℝ)/ (4*(k:ℝ)^2) ≤ 1/36 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k:ℝ)-3)]
  have hh := (bound_hi _ hk').2
  unfold vol
  rw [abs_of_nonneg hx0]
  linarith [hx.2]

private lemma E_lower (p : ℝ) (hp : 4 ≤ p) : 4*p^2 ≤ E p := by
  unfold E
  linarith
private lemma D_positive (p : ℝ) (hp : 4 ≤ p) : 0 < D p := by
  have h : 0 < 2*p-1 := by linarith
  unfold D
  positivity

private lemma D_lower (p : ℝ) (hp : 4 ≤ p) : 56 ≤ D p := by
  unfold D
  nlinarith [sq_nonneg (p-4)]

private lemma cast_prev {k : ℕ} (hk : 4 ≤ k) : (↑(k-1) : ℝ) = (k:ℝ)-1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

private lemma step_den (p : ℝ) (hp : 4 ≤ p) :
    1/(p-1) - 1/p = 1/((p-1)*p) := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  field_simp
  <;> ring

private lemma third_small (p a b r : ℝ) (hp : 4 ≤ p)
    (ha : a ≤ 1/(4*(p-1)^2)) (hb : b ≤ 1/(4*(p-1)^2))
    (hr : r ≤ (9/10)/(p-1)^2) :
    2/D p*(a+b)+8/(3*D p)*r ≤ (17/180)*(1/(p-1)-1/p) := by
  have hd : 0 < D p := D_positive _ hp
  have h0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have hJ : 0 < 2*p-1 := by linarith
  rw [step_den _ hp]
  calc
    _ ≤ (17/5)/(D p*(p-1)^2) := by
      calc
        _ ≤ 2/D p*(1/(4*(p-1)^2)+1/(4*(p-1)^2)) +
            8/(3*D p)*((9/10)/(p-1)^2) := by gcongr
        _ = _ := by field_simp <;> ring
    _ ≤ _ := by
      have hcond : 18 ≤ (2*p-1)*(p-1) := by
        nlinarith [sq_nonneg (p-4)]
      unfold D
      rw [← div_eq_mul_one_div (17/180:ℝ)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_nonneg (show 0 ≤ (2*p-1)*(p-1)-18 by linarith)
        (show 0 ≤ p*(p-1) by positivity)]

private lemma high_small (p a x r : ℝ) (hp : 4 ≤ p)
    (ha : a ≤ 1/(4*(p-1)^2)) (hx : x ≤ 1/4)
    (hr : r ≤ (9/10)/(p-1)^2) :
    (1/3+8/(3*D p))*a + 2/(3*D p)*x + 8/(9*D p)*r ≤ 1/(4*p^2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < 2*p-1 := by linarith
  have hd := D_positive p hp
  have hDmin := D_lower p hp
  have h1 : 1/3+8/(3*D p) ≤ 8/21 := by
    have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<168)
      (show 168 ≤ 3*D p by linarith)
    rw [show 8/(3*D p) = 8*(1/(3*D p)) by ring]
    linarith
  have h2 : p^2/D p ≤ 2/7 := by
    have he : p^2/D p = p/(2*(2*p-1)) := by unfold D; field_simp <;> ring
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  have h3 : p/(p-1) ≤ 4/3 := by rw [div_le_iff₀ hp1]; linarith
  have h4 : (p/(p-1))^2 ≤ 16/9 := by
    have hf : 0 ≤ p/(p-1) := by positivity
    nlinarith only [mul_nonneg (show 0 ≤ 4/3-p/(p-1) by linarith)
      (show 0 ≤ 4/3+p/(p-1) by linarith)]
  have h5 : 1/(p-1)^2 ≤ 1/9 := by
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (p-4)])
  rw [le_div_iff₀ (by positivity : 0 < 4*p^2)]
  have hq : (p^2/D p) ≥ 0 := by positivity
  have hs : 0 ≤ (p/(p-1))^2 := sq_nonneg _
  calc
    _ ≤ ((1/3+8/(3*D p))*(1/(4*(p-1)^2)) +
        2/(3*D p)*(1/4) + 8/(9*D p)*((9/10)/(p-1)^2))*(4*p^2) := by
      gcongr
    _ = (1/3+8/(3*D p))*(p/(p-1))^2 +
        (2/3)*(p^2/D p) + (16/5)*(p^2/D p)*(1/(p-1)^2) := by
      field_simp
      <;> ring
    _ ≤ (8/21)*(16/9)+(2/3)*(2/7)+(16/5)*(2/7)*(1/9) := by gcongr
    _ ≤ 1 := by norm_num

private lemma first_small (p a x r : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a)
    (hx : x ≤ 1/4) (hr : r ≤ (9/10)/p^2)
    (hfirst : E p*a ≤ 2*x+(8/3)*r) : a ≤ 1/(4*p^2) := by
  have hp0 : 0 < p := by linarith
  have hquot : (1:ℝ)/p^2 ≤ 1/16 := by
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (p-4)])
  have hbase := mul_le_mul_of_nonneg_right (E_lower p hp) ha
  rw [le_div_iff₀ (by positivity)]
  rw [div_eq_mul_one_div] at hr
  nlinarith only [hfirst, hbase, hx, hr, hquot]

private def Good (x c g : ℕ → ℝ) (k : ℕ) : Prop :=
  lo k ≤ x k ∧ x k ≤ hi k ∧ |c k| ≤ 1/(4*(k:ℝ)^2) ∧ g k ≤ 1/(4*(k:ℝ)^2)

private lemma all_modes_good (x c g r : ℕ → ℝ) (h : WienerRecurrence x c g r) :
    ∀ k, 3 ≤ k → Good x c g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk3
    by_cases hk : 4 ≤ k
    · let p : ℝ := k
      have hp : 4 ≤ p := by
        change (4:ℝ) ≤ (k:ℝ)
        exact_mod_cast hk
      have hp0 : 0 < p := by linarith
      have hp1 : 0 < p-1 := by linarith
      have hp2 : 3 ≤ p-1 := by linarith
      have hd := D_positive p hp
      have hcast : (↑(k-1):ℝ) = p-1 := cast_prev hk
      have hg := ih (k-1) (by omega) (by omega)
      unfold Good at hg
      rw [hcast] at hg
      obtain ⟨hlo,hhi,hc,hg⟩ := hg
      have hv0 : ∀ j, 0 ≤ vol x c g j := by
        intro j; unfold vol; have a := h.gpos j; positivity
      have hv4 : ∀ j, 1 ≤ j → j < k → vol x c g j ≤ 4/9 := by
        intro j hj hjk
        by_cases hh : 3 ≤ j
        · obtain ⟨a,b,d,e⟩ := ih j hjk hh
          exact volume_bound hh ⟨a,b⟩ d e
        · interval_cases j
          · exact (volume_low x c g r h).1
          · exact (volume_low x c g r h).2
      have hrprev := (h.convolution (k-1) (by omega)).trans
        (envelope_decay _ _ (by omega) hv0 (fun j hj hjk => hv4 j hj (by omega)))
      have hrnow := (h.convolution k (by omega)).trans (envelope_decay _ _ (by omega) hv0 hv4)
      rw [hcast] at hrprev
      have hxpos : 0 ≤ x (k-1) := by
        have a := (bound_lo _ hp2).1
        linarith
      have hxupper : |x (k-1)| ≤ 1/4 := by
        rw [abs_of_nonneg hxpos]
        have a := (bound_hi _ hp2).2
        linarith
      let step : ℝ := 1/(p-1)-1/p
      have hstep : 0 ≤ step := by
        dsimp [step]; rw [step_den p hp]; positivity
      have damp_pos : 0 ≤ 4/D p := by positivity
      have hdamp : 4/D p ≤ step := by
        dsimp [step]
        rw [step_den p hp, div_le_div_iff₀ hd (by positivity)]
        unfold D
        ring_nf
        linarith
      have hdamp1 : 0 ≤ 1-4/D p := by
        have hh : 4/D p ≤ 1 := by rw [div_le_iff₀ hd]; linarith [D_lower p hp]
        linarith
      have hthird := (h.third k hk).trans (third_small p _ _ _ hp hc hg hrprev)
      change |x k-(1-4/D p)*x (k-1)| ≤ (17/180)*step at hthird
      have hthird' := abs_le.mp hthird
      have hnewlo : lo p ≤ x k := by
        have hstep_lo := (mul_le_mul_of_nonneg_left hlo hdamp1)
        have hlosmall := (bound_lo _ hp2).2
        have hmul : (4/D p)*lo (p-1) ≤ step*(3/20) :=
          (mul_le_mul_of_nonneg_left hlosmall damp_pos).trans
            (mul_le_mul_of_nonneg_right hdamp (by norm_num))
        unfold lo at *
        dsimp [step] at *
        linarith only [hstep_lo, hthird'.1, hmul]
      have hnewhi : x k ≤ hi p := by
        have hstep_hi := mul_le_mul_of_nonneg_left hhi hdamp1
        have hmul : 0 ≤ (4/D p)*hi (p-1) := by
          have hh := (bound_hi _ hp2).1
          positivity
        unfold hi at *
        dsimp [step] at *
        linarith only [hstep_hi, hthird'.2, hmul]
      have hxnow : |x k| ≤ 1/4 := by
        have hh0 := (bound_lo p (by linarith)).1
        have hh1 := (bound_hi p (by linarith)).2
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hgnew := (h.high k hk).trans (high_small p _ _ _ hp hg hxupper hrprev)
      have hcnew := first_small p _ _ _ hp (abs_nonneg _) hxnow hrnow (h.first k hk)
      exact ⟨hnewlo,hnewhi,hcnew,hgnew⟩
    · have he : k = 3 := by omega
      subst k
      unfold Good
      norm_num [lo,hi,h.x3]
      exact ⟨h.c3.trans (by norm_num),h.g3.trans (by norm_num)⟩

/-- Principal all-Taylor-index conclusion of the cubic normal form:
the literal Wiener recurrence has a convergent third-mode coefficient,
with the paper's lower bound. No finite cutoff or remainder-decay hypothesis. -/
theorem third_mode_limit (x c g r : ℕ → ℝ) (h : WienerRecurrence x c g r) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) ∧ 37/540 ≤ L := by
  have hg := all_modes_good x c g r h
  have hv0 : ∀ j, 0 ≤ vol x c g j := by
    intro j; unfold vol; have a := h.gpos j; positivity
  have hv4 : ∀ j, 1 ≤ j → vol x c g j ≤ 4/9 := by
    intro j hj
    by_cases hh : 3 ≤ j
    · obtain ⟨a,b,d,e⟩ := hg j hh
      exact volume_bound hh ⟨a,b⟩ d e
    · interval_cases j
      · exact (volume_low x c g r h).1
      · exact (volume_low x c g r h).2
  let A : ℝ := 17/180
  let q (j : ℕ) : ℝ := x (j+3) + A * (1/(↑(j+3):ℝ))
  have hxpos : ∀ j, 3 ≤ j → 37/540 ≤ x j := by
    intro j hj
    exact (bound_lo _ (by exact_mod_cast hj)).1.trans (hg _ hj).1
  have hmono : Antitone q := by
    apply antitone_nat_of_succ_le
    intro j
    let k := j+4
    let p : ℝ := k
    have hk : 4 ≤ k := by dsimp [k]; omega
    have hp : 4 ≤ p := by
      change (4:ℝ) ≤ (k:ℝ)
      exact_mod_cast hk
    have hcast : (↑(k-1):ℝ) = p-1 := cast_prev hk
    obtain ⟨hl,hh,hc,hgg⟩ := hg (k-1) (by omega)
    rw [hcast] at hc hgg
    have hr := (h.convolution (k-1) (by omega)).trans (envelope_decay _ _ (by omega)
      hv0 (fun a ha _ => hv4 a ha))
    rw [hcast] at hr
    have ht := abs_le.mp ((h.third k hk).trans (third_small p _ _ _ hp hc hgg hr))
    have hp1 : 0 ≤ (4/D p)*x (k-1) := by
      have hd := D_positive p hp
      have hx := hxpos _ (by omega : 3 ≤ k-1)
      positivity
    have ht' : x k + A*(1/(p:ℝ)) ≤ x (k-1) + A*(1/(p-1)) := by
      dsimp [A]
      linarith only [ht.2,hp1]
    rw [← hcast] at ht'
    have he1 : j+1+3 = k := rfl
    have he2 : j+3 = k-1 := rfl
    simpa only [q, he1, he2] using ht'
  have hb : BddBelow (Set.range q) := by
    refine ⟨37/540, ?_⟩
    rintro _ ⟨j,rfl⟩
    have a := hxpos (j+3) (by omega)
    have b : 0 ≤ A*(1/(↑(j+3):ℝ)) := by dsimp [A]; positivity
    dsimp [q]
    linarith
  let L : ℝ := ⨅ j, q j
  have hq : Tendsto q atTop (𝓝 L) := tendsto_atTop_ciInf hmono hb
  have hq0 : Tendsto (fun j : ℕ => A*(1/(↑(j+3):ℝ))) atTop (𝓝 0) := by
    have u := (Filter.tendsto_add_atTop_iff_nat
      (f := fun j : ℕ => 1/(j:ℝ)) 3).2 tendsto_one_div_atTop_nhds_zero_nat
    have c : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa using c.mul u
  have hxs : Tendsto (fun j : ℕ => x (j+3)) atTop (𝓝 L) := by
    simpa [q] using hq.sub hq0
  refine ⟨L,(Filter.tendsto_add_atTop_iff_nat 3).1 hxs,?_⟩
  have hevent : ∀ᶠ j : ℕ in atTop, (37/540:ℝ) ≤ x (j+3) :=
    Filter.Eventually.of_forall (fun j => hxpos (j+3) (by omega))
  exact ge_of_tendsto (x := (atTop : Filter ℕ)) hxs hevent

/- The Abel averaging identifies the actual endpoint as soon as the analytic
source identity and the existence of its real boundary value are supplied.
The oriented Laplace jump is kept as its explicit independent PDE premise. -/
private def difference (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n+1 => x (n+1) - x n

private lemma sum_difference (x : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), difference x j) = x n := by
  induction n with
  | zero => simp [difference]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, difference]
    ring

private lemma abel_factor (x : ℕ → ℝ) {L : ℝ} (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => (1-t) * ∑' n, x n*t^n) (𝓝[<] (1:ℝ)) (𝓝 L) := by
  let d := difference x
  have hs : Tendsto (fun n => ∑ j ∈ Finset.range n, d j) atTop (𝓝 L) := by
    apply (Filter.tendsto_add_atTop_iff_nat 1).1
    simpa only [d, sum_difference] using hx
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs
  apply habel.congr'
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have hgt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t :=
    (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt,hgt] with t ht ht0
  have hnorm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht0]; exact ht
  have hnorm' : ‖‖t‖‖ < 1 := by simpa using hnorm
  obtain ⟨B,hB⟩ := hx.cauchySeq.norm_bddAbove
  let f := fun n : ℕ => x n * t^n
  have hf : Summable f := by
    apply ((summable_geometric_of_norm_lt_one hnorm').mul_left B).of_norm_bounded
    intro n
    change |x n*t^n| ≤ B*|t|^n
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hB (Set.mem_range_self n)) (pow_nonneg (abs_nonneg t) n)
  have hd : Summable (fun n => d n*t^n) :=
    summable_powerSeries_of_norm_lt_one hs.cauchySeq hnorm
  have htail : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 hf
  have htconv : Summable (fun n => t*f n) := hf.mul_left t
  have he : ∀ n : ℕ, d (n+1)*t^(n+1) = f (n+1)-t*f n := by
    intro n
    dsimp [d, f, difference]
    rw [pow_succ]
    ring
  have hzero : d 0 * t^0 = f 0 := by simp [d,f,difference]
  change (∑' n, d n*t^n) = (1-t)*(∑' n, f n)
  rw [hd.tsum_eq_zero_add, hzero]
  simp only [he]
  rw [htail.tsum_sub htconv, hf.tsum_mul_left]
  rw [hf.tsum_eq_zero_add]
  ring

/-- §7's exact quantitative conclusion, conditional only on the stated
Wiener coefficient interface and independently derived endpoint/jump
identities from §§4–6; those analytic identifications are not re-proved here. -/
theorem pure_cubic_stokes_sign (x c g r : ℕ → ℝ) (h : WienerRecurrence x c g r)
    (μ : ℝ) (hμ : 0 < μ) (G : ℝ → ℝ) (G₁ : ℝ) (C : ℂ)
    (hidentity : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),
      G t = 8*μ*(t^2-1)*(∑' n : ℕ, x n*t^(2*n)))
    (hend : Tendsto G (𝓝[<] (1:ℝ)) (𝓝 G₁))
    (hjump : C = (((-Real.pi/μ)*G₁ : ℝ) : ℂ) * Complex.I) :
    74*Real.pi/135 ≤ C.im ∧ 0 < C.im := by
  obtain ⟨L,hx,hL⟩ := third_mode_limit x c g r h
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have hgt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t :=
    (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hnear : Tendsto (fun t : ℝ => t) (𝓝[<] (1:ℝ)) (𝓝 1) :=
    nhdsWithin_le_nhds
  have hpow : Tendsto (fun t : ℝ => t^2) (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [one_pow] using hnear.pow 2
    · filter_upwards [hlt,hgt] with t ht ht0
      change t^2 < 1
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1+t by linarith)]
  have hG : Tendsto G (𝓝[<] (1:ℝ)) (𝓝 (-(8*μ)*L)) := by
    apply (((abel_factor x hx).comp hpow).const_mul (-(8*μ))).congr'
    filter_upwards [hidentity] with t ht
    dsimp only [Function.comp_apply]
    rw [ht]
    simp_rw [← pow_mul]
    ring
  have he : G₁ = -(8*μ)*L := tendsto_nhds_unique hend hG
  have him : C.im = (8*Real.pi)*L := by
    rw [hjump,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, he]
    field_simp
    <;> ring
  have hL0 : 0 < L := by linarith
  have hb := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 8*Real.pi)
  rw [him]
  constructor
  · linarith only [hb]
  · positivity

#print axioms KGStokes.third_mode_limit
#print axioms KGStokes.pure_cubic_stokes_sign
end
end KGStokes
