import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

namespace RK10
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
noncomputable section
abbrev I := Fin 10
abbrev G := Fin 5
def table : List (List ℤ) := [[0,0,0,0,0,0,0,0,0,0],[75,0,0,0,0,0,0,0,0,0],[-150,300,0,0,0,0,0,0,0,0],[-75,300,0,0,0,0,0,0,0,0],[-300,600,0,0,0,0,0,0,0,0],[1465,-1472,-634,-176,817,0,0,0,0,0],[-377,730,-148,-86,-44,0,0,0,0,0],[-203,-524,1490,-296,-317,0,0,0,0,0],[19,-494,-262,730,-368,150,300,150,0,0],[1273,76,-406,-1508,1465,-300,-300,-300,300,0]]
def aInt (i j : I) : ℤ := ((table[i.val]?).getD [])[j.val]?.getD 0
def w : I → ℤ := ![1,4,2,4,1,1,4,2,4,1]
def a (i j : I) : ℝ := aInt i j / 300
def b (i : I) : ℝ := w i / 24
def c (i : I) : ℝ := (i.val % 5 : ℕ) / (4 : ℝ)
def m (i j : I) : ℝ := b i * a i j + b j * a j i - b i * b j
def mi (i j : I) : ℤ := 2*(w i*aInt i j+w j*aInt j i)-25*w i*w j
theorem mScaled (i j : I) : m i j = (mi i j : ℝ)/14400 := by
  unfold m a b mi
  push_cast
  ring
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def Y (t h : ℝ) (u : E) (f : ℝ → E → E) (i : I) : E :=
  u + h • ∑ j : I, if _hj : j.val < i.val then
    a i j • f (t + c j * h) (Y t h u f j) else 0
termination_by i.val
def K (t h : ℝ) (u : E) (f : ℝ → E → E) (i : I) : E :=
  f (t + c i*h) (Y t h u f i)
def step (t h : ℝ) (u : E) (f : ℝ → E → E) : E :=
  u + h • ∑ i, b i • K t h u f i

theorem upper_zero (i j : I) (h : i.val ≤ j.val) : a i j = 0 := by
  have hq : ∀ i j : I, i.val ≤ j.val → aInt i j = 0 := by decide
  simp [a, hq i j h]

theorem stage (t h : ℝ) (u : E) (f : ℝ → E → E) (i : I) :
    Y t h u f i = u + h • ∑ j, a i j • K t h u f j := by
  conv_lhs => rw [Y]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [upper_zero i j (Nat.le_of_not_gt hj), zero_smul]

theorem energy (u : E) (h : ℝ) (k : I → E) :
    ‖u + h • ∑ i, b i • k i‖^2 - ‖u‖^2 =
      2*h*(∑ i, b i * ⟪u + h • ∑ j, a i j • k j, k i⟫_ℝ) -
      h^2*(∑ i, ∑ j, m i j * ⟪k i,k j⟫_ℝ) := by
  classical
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, b i • k i)]
  simp only [inner_smul_right, inner_add_left, real_inner_smul_left, sum_inner,
    m, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs : (∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ) =
      ∑ i, ∑ j, b j * a j i * ⟪k i,k j⟫_ℝ := by
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    rw [real_inner_comm]
  have hsum : (∑ i, b i * ⟪k i, ∑ j, b j • k j⟫_ℝ) =
      ∑ i, ∑ j, b i * b j * ⟪k i,k j⟫_ℝ := by
    simp_rw [inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]
  have hstage : (∑ i, b i * (⟪u,k i⟫_ℝ + h * ∑ j, a i j * ⟪k j,k i⟫_ℝ)) =
      (∑ i, b i * ⟪u,k i⟫_ℝ) + h * ∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (k j)]
    ring
  rw [hsum, hstage, ← hs]
  ring
def seed (g : G) : I := Fin.castAdd 5 g
def corr (g : G) : I := Fin.natAdd 5 g
def group (i : I) : G := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
def xi (g : G) : ℤ := (g.val : ℤ)-2
def x (g : G) : ℝ := (xi g : ℝ)/4
def cx (i : I) := x (group i)
def di (g : G) (j : I) := aInt (corr g) j - aInt (seed g) j
def delta (g : G) (j : I) := a (corr g) j - a (seed g) j
theorem delta_formula (g : G) (j : I) : delta g j = a (corr g) j - a (seed g) j := rfl
theorem delta_scaled (g : G) (j : I) : delta g j = (di g j : ℝ)/300 := by
  simp [delta, a, di, sub_div]
def cm (g r : G) := m (seed g) (seed r) + m (seed g) (corr r) +
    m (corr g) (seed r) + m (corr g) (corr r)
def coeff (g r : G) := (1/5 : ℝ) + (8/5 : ℝ) * x g * x r

theorem same_time (g : G) : c (seed g) = c (corr g) := by
  fin_cases g <;> norm_num [c, seed, corr, Fin.natAdd, Fin.castAdd, Fin.val_add]
@[simp] theorem group_seed (g : G) : group (seed g) = g := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt g.isLt
@[simp] theorem group_corr (g : G) : group (corr g) = g := by
  apply Fin.ext
  change (5 + g.val) % 5 = g.val
  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt g.isLt]
theorem coeff_compress (g r : G) : cm g r = (if g=r then 1 else 0) - coeff g r := by
  have hq : ∀ g r : G, mi (seed g) (seed r) + mi (seed g) (corr r) +
      mi (corr g) (seed r) + mi (corr g) (corr r) =
      (if g=r then 14400 else 0) - (2880+1440*xi g*xi r) := by
    intro g r
    fin_cases g <;> fin_cases r <;> decide
  have h := congrArg (fun v : ℤ => (v : ℝ)) (hq g r)
  by_cases he : g=r
  all_goals simp only [he, if_true, if_false] at h ⊢
  all_goals push_cast at h
  all_goals simp only [cm, mScaled, coeff, x]
  all_goals linarith
theorem m_symm (i j : I) : m i j = m j i := by unfold m; ring
theorem m_sum (i : I) : ∑ j, m i j = 0 := by
  have hq : ∀ i : I, ∑ j, mi i j = 0 := by decide
  simp_rw [mScaled, ← Finset.sum_div, ← Int.cast_sum, hq, Int.cast_zero, zero_div]
theorem m_xsum (i : I) : ∑ j, m i j * cx j = 0 := by
  have hq : ∀ i : I, ∑ j, mi i j * xi (group j) = 0 := by decide
  simp_rw [mScaled, cx, x, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum,
    hq, Int.cast_zero, zero_div]
theorem delta_sum (g : G) : ∑ j, delta g j = 0 := by
  have hq : ∀ g : G, ∑ j, di g j = 0 := by decide
  simp_rw [delta_scaled, ← Finset.sum_div, ← Int.cast_sum, hq, Int.cast_zero, zero_div]
theorem delta_xsum (g : G) : ∑ j, delta g j * cx j = 0 := by
  have hq : ∀ g : G, ∑ j, di g j * xi (group j) = 0 := by decide
  simp_rw [delta_scaled, cx, x, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum,
    hq, Int.cast_zero, zero_div]
theorem delta_bound (g : G) : ∑ j, |delta g j| ≤ 23 := by
  have hq : ∀ g : G, ∑ j, |di g j| ≤ 6900 := by decide
  simp_rw [delta_scaled, abs_div, abs_of_pos (by norm_num : (0:ℝ)<300), ← Int.cast_abs,
    ← Finset.sum_div, ← Int.cast_sum]
  apply (div_le_iff₀ (by norm_num)).2
  exact_mod_cast hq g
theorem m_abs_bound : (∑ i, ∑ j, |m i j|) ≤ 11 := by
  have hq : (∑ i, ∑ j, |mi i j|) ≤ 158400 := by decide
  simp_rw [mScaled, abs_div, abs_of_pos (by norm_num : (0:ℝ)<14400), ← Int.cast_abs,
    ← Finset.sum_div, ← Int.cast_sum]
  apply (div_le_iff₀ (by norm_num)).2
  exact_mod_cast hq
theorem b_nonneg (i : I) : 0 ≤ b i := by
  have hq : ∀ i : I, 0 ≤ w i := by decide
  exact div_nonneg (by exact_mod_cast hq i) (by norm_num)
theorem x_sum : ∑ g, x g = 0 := by
  have hq : ∑ g, xi g = 0 := by decide
  simp [x, ← Finset.sum_div, ← Int.cast_sum, hq]
theorem x2_sum : ∑ g, x g * x g = 5/8 := by
  have hq : ∑ g, xi g * xi g = 10 := by decide
  simp_rw [x, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hq]
  norm_num

def applyRow {N : Type*} [Fintype N] (a : N → ℝ) (k : N → E) :=
  ∑ j, a j • k j
def Bq (q : I → I → ℝ) (k l : I → E) :=
  ∑ i, ∑ j, q i j * ⟪k i,l j⟫_ℝ
def lift (z : G → E) (i : I) := z (group i)
def affine (p q : E) (i : I) := p + cx i • q
def avg (v : G → E) := (1/5 : ℝ) • ∑ i, v i
def slope (v : G → E) := (8/5 : ℝ) • ∑ i, x i • v i
def res (v : G → E) (i : G) := v i - (avg v + x i • slope v)

theorem lift_sum {A : Type*} [AddCommMonoid A] (f : I → A) :
    (∑ i, f i) = (∑ i, f (seed i)) + ∑ i, f (corr i) :=
  Fin.sum_univ_add (a := 5) (b := 5) f

theorem bq_lift (z : G → E) :
    Bq m (lift z) (lift z) = ∑ i, ∑ j, cm i j * ⟪z i,z j⟫_ℝ := by
  unfold Bq
  rw [lift_sum]
  simp_rw [lift, group_seed, group_corr]
  simp_rw [lift_sum (fun j : I => m (_ : I) j * ⟪(_ : E), z (group j)⟫_ℝ)]
  simp_rw [group_seed, group_corr, ← Finset.sum_add_distrib, cm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem applyRow_affine (a : I → ℝ) (h1 : ∑ i, a i = 0) (hx : ∑ i, a i * cx i = 0)
    (p q : E) : applyRow a (affine p q) = 0 := by
  simp [applyRow, affine, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, h1, hx]

theorem bq_symmetric (k l : I → E) : Bq m k l = Bq m l k := by
  unfold Bq
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [m_symm, real_inner_comm]

theorem bq_affine_right (k : I → E) (p q : E) : Bq m k (affine p q) = 0 := by
  unfold Bq
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [← real_inner_smul_right, ← inner_sum]
  change ⟪k i, applyRow (m i) (affine p q)⟫_ℝ = 0
  rw [applyRow_affine (m i) (m_sum i) (m_xsum i), inner_zero_right]

theorem bq_sub_left (k l z : I → E) :
    Bq m (fun i => k i - l i) z = Bq m k z - Bq m l z := by
  simp [Bq, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

theorem bq_center (k : I → E) (p q : E) :
    Bq m (fun i => k i - affine p q i) (fun i => k i - affine p q i) = Bq m k k := by
  rw [bq_sub_left, bq_symmetric (affine p q), bq_affine_right, sub_zero,
    bq_symmetric k, bq_sub_left, bq_symmetric (affine p q), bq_affine_right, sub_zero]

theorem res_sum (v : G → E) : ∑ i, res v i = 0 := by
  simp [res, avg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, x_sum]
  module

theorem res_xsum (v : G → E) : ∑ i, x i • res v i = 0 := by
  simp [res, slope, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, x_sum]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, x2_sum]
  module

theorem bq_ideal (v : G → E) :
    Bq m (lift (res v)) (lift (res v)) = ∑ i, ‖res v i‖^2 := by
  rw [bq_lift]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [coeff_compress, coeff, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hd : (∑ j, (if i=j then 1 else 0) * ⟪res v i,res v j⟫_ℝ) = ‖res v i‖^2 := by
    simp [ite_mul, real_inner_self_eq_norm_sq]
  rw [hd]
  have ha : (∑ j, (1/5 : ℝ) * ⟪res v i,res v j⟫_ℝ) = 0 := by
    rw [← Finset.mul_sum, ← inner_sum, res_sum, inner_zero_right, mul_zero]
  have hb : (∑ j, (8/5 : ℝ)*x i*x j * ⟪res v i,res v j⟫_ℝ) = 0 := by
    calc
      _ = ((8/5 : ℝ)*x i) * (∑ j, x j * ⟪res v i,res v j⟫_ℝ) := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ = 0 := by
        simp_rw [← real_inner_smul_right]
        rw [← inner_sum, res_xsum, inner_zero_right, mul_zero]
  rw [ha, hb]
  ring

theorem rowDiff (t h : ℝ) (u : E) (f : ℝ → E → E) (g : G) :
    Y t h u f (corr g) - Y t h u f (seed g) = h • applyRow (delta g) (K t h u f) := by
  rw [stage, stage, add_sub_add_left_eq_sub, ← smul_sub]
  simp [applyRow, delta_formula, sub_smul, Finset.sum_sub_distrib]

theorem row_bound {a : I → ℝ} {k : I → E} {C : ℝ}
    (hk : ∀ i, ‖k i‖ ≤ C) :
    ‖applyRow a k‖ ≤ (∑ i, |a i|) * C := by
  calc
    _ ≤ ∑ j, ‖a j • k j‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)

theorem ctr_row (q : I → ℝ) (k : I → E) (p b : E)
    (h1 : ∑ i, q i = 0) (hx : ∑ i, q i * cx i = 0) :
    applyRow q (fun i => k i - affine p b i) = applyRow q k := by
  have hh : applyRow q (fun i => k i - affine p b i) =
      applyRow q k - applyRow q (affine p b) := by
    simp [applyRow, smul_sub, Finset.sum_sub_distrib]
  rw [hh, applyRow_affine q h1 hx, sub_zero]

theorem inner_perturb (p q dp dq : E) (V er : ℝ) (hV : 0 ≤ V) (he : 0 ≤ er)
    (hp : ‖p‖ ≤ V) (hq : ‖q‖ ≤ V) (hdp : ‖dp‖ ≤ er) (hdq : ‖dq‖ ≤ er) :
    |⟪p+dp,q+dq⟫_ℝ - ⟪p,q⟫_ℝ| ≤ 2*V*er + er^2 := by
  have h1 := (abs_real_inner_le_norm p dq).trans
    (mul_le_mul hp hdq (norm_nonneg _) hV)
  have h2 := (abs_real_inner_le_norm dp q).trans
    (mul_le_mul hdp hq (norm_nonneg _) he)
  have h3 := (abs_real_inner_le_norm dp dq).trans
    (mul_le_mul hdp hdq (norm_nonneg _) he)
  have hh : ⟪p+dp,q+dq⟫_ℝ - ⟪p,q⟫_ℝ = ⟪p,dq⟫_ℝ + ⟪dp,q⟫_ℝ + ⟪dp,dq⟫_ℝ := by
    simp only [inner_add_left,inner_add_right]; ring
  rw [hh]
  exact (abs_add_le _ _).trans (by linarith [abs_add_le ⟪p,dq⟫_ℝ ⟪dp,q⟫_ℝ])

theorem bq_lower (z d : I → E) (V er : ℝ) (hV : 0 ≤ V) (he : 0 ≤ er)
    (hz : ∀ i, ‖z i‖ ≤ V) (hd : ∀ i, ‖d i‖ ≤ er) :
    Bq m z z - 11*(2*V*er+er^2) ≤ Bq m (fun i => z i + d i) (fun i => z i + d i) := by
  let s := 2*V*er+er^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hp (i j : I) : -( |m i j| * s) ≤
        m i j * ⟪z i+d i,z j+d j⟫_ℝ - m i j * ⟪z i,z j⟫_ℝ := by
    rw [← mul_sub]
    have hq := inner_perturb (z i) (z j) (d i) (d j) V er hV he (hz i) (hz j) (hd i) (hd j)
    have ha : |m i j * (⟪z i+d i,z j+d j⟫_ℝ - ⟪z i,z j⟫_ℝ)| ≤ |m i j| * s := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    exact (abs_le.mp ha).1
  have H := Finset.sum_le_sum fun (i : I) (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun (j : I) (_ : j ∈ Finset.univ) => hp i j
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at H
  have hh := mul_le_mul_of_nonneg_right m_abs_bound hs
  change -((∑ i, ∑ j, |m i j|)*s) ≤
    Bq m (fun i => z i+d i) (fun i => z i+d i) - Bq m z z at H
  linarith


theorem penalty_nonneg (Q V er : ℝ) (hV : 0 ≤ V) (he : 0 ≤ er)
    (hb : er ≤ V/88) (hq : V^2 - 11*(2*V*er+er^2) ≤ Q) : 0 ≤ Q := by
  have ha := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*V by positivity)
  have hz := pow_le_pow_left₀ he hb 2
  nlinarith [sq_nonneg V]

theorem cfl_penalty (h L V er : ℝ) (hV : 0 ≤ V) (he : 0 ≤ er)
    (hc : h*L ≤ 1/2048) (hb : er ≤ L*(h*(23*(V+er)))) : er ≤ V/88 := by
  have hx : er ≤ (h*L)*(23*(V+er)) := by convert hb using 1; ring
  have hy := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by norm_num : 0 ≤ (23:ℝ)) (add_nonneg hV he))
  linarith [hx.trans hy]

theorem squared_to_norm (u v h s q : ℝ) (hu : 0 ≤ u) (_hv : 0 ≤ v) (hh : 0 ≤ h)
    (hs : s ≤ 0) (hq : 0 ≤ q) (he : v^2-u^2 = 2*h*s-h^2*q) : v ≤ u := by
  have h1 := mul_nonneg (sq_nonneg h) hq
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*h by positivity) hs
  nlinarith

theorem energy_stable (t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ 1/2048)
    (hdiss : ∀ t v, ⟪v,f t v⟫_ℝ ≤ 0)
    (hlip : ∀ t v w, ‖f t v - f t w‖ ≤ L * ‖v-w‖) :
    ‖step t h u f‖ ≤ ‖u‖ := by
  classical
  let k := K t h u f
  let v : G → E := fun g => k (seed g)
  let z := res v
  let d : I → E := fun i => k i - lift v i
  let s := ∑ g, ‖z g‖^2
  let V := Real.sqrt s
  have hs : 0 ≤ s := Finset.sum_nonneg fun g _ => sq_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hV2 : V^2 = s := Real.sq_sqrt hs
  have hz (i : I) : ‖lift z i‖ ≤ V := by
    have hn : ‖z (group i)‖^2 ≤ s :=
      Finset.single_le_sum (f := fun g => ‖z g‖^2) (fun g _ => sq_nonneg _) (Finset.mem_univ _)
    change ‖z (group i)‖ ≤ V
    nlinarith [norm_nonneg (z (group i))]
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset I) (fun i => ‖d i‖) Finset.univ_nonempty
  let er := ‖d i₀‖
  have he : 0 ≤ er := norm_nonneg _
  have hd (i : I) : ‖d i‖ ≤ er := hi₀ i (Finset.mem_univ _)
  have heq (i : I) :
      k i - affine (avg v) (slope v) i = lift z i + d i := by
    simp only [affine, d, lift, z, res, cx]
    abel
  have hcent (i : I) : ‖k i - affine (avg v) (slope v) i‖ ≤ V+er := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hz i) (hd i))
  have hstate (g : G) : ‖Y t h u f (corr g) - Y t h u f (seed g)‖ ≤ h*(23*(V+er)) := by
    rw [rowDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hh
    change ‖applyRow (delta g) k‖ ≤ _
    rw [← ctr_row (delta g) k (avg v) (slope v) (delta_sum g) (delta_xsum g)]
    exact (row_bound hcent).trans (mul_le_mul_of_nonneg_right (delta_bound g) (add_nonneg hV he))
  have hsmall (i : I) : ‖d i‖ ≤ L*(h*(23*(V+er))) := by
    refine Fin.addCases (m := 5) (n := 5)
      (motive := fun i => ‖d i‖ ≤ L*(h*(23*(V+er)))) ?_ ?_ i
    · intro g
      change ‖d (seed g)‖ ≤ _
      have hh' : 0 ≤ L*(h*(23*(V+er))) :=
        mul_nonneg hL (mul_nonneg hh (mul_nonneg (by norm_num) (add_nonneg hV he)))
      simpa [d, lift, v] using hh'
    · intro g
      change ‖d (corr g)‖ ≤ _
      simp only [d, lift, group_corr, v, k, K]
      rw [same_time g]
      exact (hlip _ _ _).trans (mul_le_mul_of_nonneg_left (hstate g) hL)
  have hb : er ≤ V/88 := cfl_penalty h L V er hV he hcfl (hsmall i₀)
  have hq := bq_lower (lift z) d V er hV he hz hd
  simp_rw [← heq] at hq
  rw [bq_center, bq_ideal v] at hq
  change s - 11*(2*V*er+er^2) ≤ Bq m k k at hq
  have hgram : 0 ≤ Bq m k k := penalty_nonneg _ V er hV he hb (hV2.symm ▸ hq)
  have hm : (∑ i, b i * ⟪u + h • ∑ j, a i j • k j, k i⟫_ℝ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [← stage]
    exact mul_nonpos_of_nonneg_of_nonpos (b_nonneg i) (hdiss _ _)
  change ‖u + h • ∑ i, b i • k i‖ ≤ ‖u‖
  have hE := energy u h k
  change _ = _ - h^2 * Bq m k k at hE
  exact squared_to_norm _ _ h _ _ (norm_nonneg _) (norm_nonneg _) hh hm hgram hE

theorem abscissa_is_row_sum (i : I) : c i = ∑ j, a i j := by
  have hq : ∀ i : I, ∑ j, aInt i j = 75 * (i.val % 5 : ℕ) := by decide
  simp only [a, ← Finset.sum_div, ← Int.cast_sum, hq]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  unfold c
  ring

theorem energy_stable_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t h L : ℝ) (u : H) (f : ℝ → H → H)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ 1/2048)
    (hdiss : ∀ t v, (⟪v,f t v⟫_ℂ).re ≤ 0)
    (hlip : ∀ t v w, ‖f t v - f t w‖ ≤ L * ‖v-w‖) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ‖step t h u f‖ ≤ ‖u‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact energy_stable t h L u f hh hL hcfl (fun s v => hdiss s v) hlip

#print axioms abscissa_is_row_sum
#print axioms energy_stable
#print axioms energy_stable_complex

end
end RK10