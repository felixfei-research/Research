import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace ProtonSites
noncomputable section
def dist (x y : ℝ) := Real.sqrt (x^2+y^2)
theorem dist_move (x y t : ℝ) (ht : 0 ≤ t) :
    |dist (x-t) y - dist x y| ≤ t := by
  have hD : 0 ≤ dist x y := Real.sqrt_nonneg _
  have hd : 0 ≤ dist (x-t) y := Real.sqrt_nonneg _
  have hDs : (dist x y)^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hds : (dist (x-t) y)^2 = (x-t)^2+y^2 := Real.sq_sqrt (by positivity)
  have h1 : -dist x y ≤ x := by
    by_contra! h
    have := mul_pos (show 0 < -x-dist x y by linarith) (show 0 < -x+dist x y by linarith)
    nlinarith [sq_nonneg y]
  have h2 : x-t ≤ dist (x-t) y := by
    by_contra! h
    have := mul_pos (show 0 < x-t-dist (x-t) y by linarith)
                    (show 0 < x-t+dist (x-t) y by linarith)
    nlinarith [sq_nonneg y]
  rw [abs_le]
  constructor
  · by_contra! h
    have hh := mul_pos (show 0 < dist x y-(dist (x-t) y+t) by linarith)
                       (show 0 < dist x y+(dist (x-t) y+t) by linarith)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h2)]
  · by_contra! h
    have hh := mul_pos (show 0 < dist (x-t) y-(dist x y+t) by linarith)
                       (show 0 < dist (x-t) y+(dist x y+t) by linarith)
    nlinarith [mul_nonneg ht (show 0 ≤ dist x y+x by linarith)]
theorem reciprocal_move (x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2/10^6)
    (hD : 1 ≤ dist x y) :
    |(dist (x-t) y)⁻¹ - (dist x y)⁻¹| ≤ 21/10^7 := by
  have hm := dist_move x y t ht
  have hb := abs_le.mp hm
  have hd : 0 < dist (x-t) y := by linarith [hb.1]
  have hD' : 0 < dist x y := by linarith
  have hprod : (1-2/10^6) ≤ dist (x-t) y * dist x y := by
    have := mul_nonneg hd.le (sub_nonneg.mpr hD)
    linarith [hb.1]
  have heq : (dist (x-t) y)⁻¹ - (dist x y)⁻¹ =
      (dist x y-dist (x-t) y)/(dist (x-t) y*dist x y) := by
    field_simp [ne_of_gt hd, ne_of_gt hD']
  rw [heq, abs_div, abs_of_pos (mul_pos hd hD'), div_le_iff₀ (mul_pos hd hD')]
  rw [abs_sub_comm]
  linarith
theorem reciprocal_bracket (n k : ℝ) (hn : 0 < n) (hk : 0 < k)
    (hl : k^2*n ≤ 10^10) (hu : 10^10 ≤ (k+1)^2*n) :
    k/10000 ≤ (Real.sqrt (n/100))⁻¹ ∧
    (Real.sqrt (n/100))⁻¹ ≤ (k+1)/10000 := by
  have hs : 0 < Real.sqrt (n/100) := Real.sqrt_pos.2 (by positivity)
  have hq : (Real.sqrt (n/100))^2 = n/100 := Real.sq_sqrt (by positivity)
  have hls : (k*Real.sqrt (n/100))^2 ≤ 10000^2 := by
    calc
      _ = k^2*(n/100) := by rw [mul_pow, hq]
      _ ≤ _ := by linarith
  have hus : 10000^2 ≤ ((k+1)*Real.sqrt (n/100))^2 := by
    calc
      _ ≤ (k+1)^2*(n/100) := by linarith
      _ = _ := by rw [mul_pow, hq]
  have hp : 0 < k * Real.sqrt (n/100) := mul_pos hk hs
  have hp' : 0 < (k+1)*Real.sqrt (n/100) := mul_pos (by linarith) hs
  constructor
  · rw [inv_eq_one_div, le_div_iff₀ hs]
    by_contra! h
    have hh := mul_pos (show 0 < k*Real.sqrt (n/100)-10000 by linarith) (show 0 < k*Real.sqrt (n/100)+10000 by linarith)
    nlinarith only [hh,hls]
  · rw [inv_eq_one_div, div_le_iff₀ hs]
    by_contra! h
    have hh := mul_pos (show 0 < 10000-(k+1)*Real.sqrt (n/100) by linarith) (show 0 < 10000+(k+1)*Real.sqrt (n/100) by linarith)
    nlinarith only [hh,hus]
def x (i : Fin 6) : ℝ := ![(-7:ℝ)/10,(7:ℝ)/10,(17:ℝ)/10,(-17:ℝ)/10,(0:ℝ)/10,(0:ℝ)/10 ] i
def y (i : Fin 6) : ℝ := ![0,0,0,0,Real.sqrt 51 /10,-Real.sqrt 51 /10] i
def v (i : Fin 6) : ℝ := ![(-21665:ℝ)/10000,(-21665:ℝ)/10000,(-14109:ℝ)/10000,(-14109:ℝ)/10000,(-19934:ℝ)/10000,(-19934:ℝ)/10000 ] i
def d (i j : Fin 6) := dist (x i-x j) (y i-y j)
theorem d01 : d 0 1 = Real.sqrt (196/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-7:ℝ)/10-(7:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket01 : (7142:ℝ)/10000 ≤ (d 0 1)⁻¹ ∧
    (d 0 1)⁻¹ ≤ ((7142:ℝ)+1)/10000 := by
  rw [d01]
  exact reciprocal_bracket 196 7142 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d02 : d 0 2 = Real.sqrt (576/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-7:ℝ)/10-(17:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket02 : (4166:ℝ)/10000 ≤ (d 0 2)⁻¹ ∧
    (d 0 2)⁻¹ ≤ ((4166:ℝ)+1)/10000 := by
  rw [d02]
  exact reciprocal_bracket 576 4166 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d03 : d 0 3 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-7:ℝ)/10-(-17:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket03 : (10000:ℝ)/10000 ≤ (d 0 3)⁻¹ ∧
    (d 0 3)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d03]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d04 : d 0 4 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-7:ℝ)/10-(0:ℝ)/10)^2 + (0-Real.sqrt 51 /10)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket04 : (10000:ℝ)/10000 ≤ (d 0 4)⁻¹ ∧
    (d 0 4)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d04]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d05 : d 0 5 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-7:ℝ)/10-(0:ℝ)/10)^2 + (0- (-Real.sqrt 51 /10))^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket05 : (10000:ℝ)/10000 ≤ (d 0 5)⁻¹ ∧
    (d 0 5)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d05]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d12 : d 1 2 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((7:ℝ)/10-(17:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket12 : (10000:ℝ)/10000 ≤ (d 1 2)⁻¹ ∧
    (d 1 2)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d12]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d13 : d 1 3 = Real.sqrt (576/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((7:ℝ)/10-(-17:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket13 : (4166:ℝ)/10000 ≤ (d 1 3)⁻¹ ∧
    (d 1 3)⁻¹ ≤ ((4166:ℝ)+1)/10000 := by
  rw [d13]
  exact reciprocal_bracket 576 4166 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d14 : d 1 4 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((7:ℝ)/10-(0:ℝ)/10)^2 + (0-Real.sqrt 51 /10)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket14 : (10000:ℝ)/10000 ≤ (d 1 4)⁻¹ ∧
    (d 1 4)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d14]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d15 : d 1 5 = Real.sqrt (100/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((7:ℝ)/10-(0:ℝ)/10)^2 + (0- (-Real.sqrt 51 /10))^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket15 : (10000:ℝ)/10000 ≤ (d 1 5)⁻¹ ∧
    (d 1 5)⁻¹ ≤ ((10000:ℝ)+1)/10000 := by
  rw [d15]
  exact reciprocal_bracket 100 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d23 : d 2 3 = Real.sqrt (1156/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((17:ℝ)/10-(-17:ℝ)/10)^2 + (0-0)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket23 : (2941:ℝ)/10000 ≤ (d 2 3)⁻¹ ∧
    (d 2 3)⁻¹ ≤ ((2941:ℝ)+1)/10000 := by
  rw [d23]
  exact reciprocal_bracket 1156 2941 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d24 : d 2 4 = Real.sqrt (340/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((17:ℝ)/10-(0:ℝ)/10)^2 + (0-Real.sqrt 51 /10)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket24 : (5423:ℝ)/10000 ≤ (d 2 4)⁻¹ ∧
    (d 2 4)⁻¹ ≤ ((5423:ℝ)+1)/10000 := by
  rw [d24]
  exact reciprocal_bracket 340 5423 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d25 : d 2 5 = Real.sqrt (340/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((17:ℝ)/10-(0:ℝ)/10)^2 + (0- (-Real.sqrt 51 /10))^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket25 : (5423:ℝ)/10000 ≤ (d 2 5)⁻¹ ∧
    (d 2 5)⁻¹ ≤ ((5423:ℝ)+1)/10000 := by
  rw [d25]
  exact reciprocal_bracket 340 5423 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d34 : d 3 4 = Real.sqrt (340/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-17:ℝ)/10-(0:ℝ)/10)^2 + (0-Real.sqrt 51 /10)^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket34 : (5423:ℝ)/10000 ≤ (d 3 4)⁻¹ ∧
    (d 3 4)⁻¹ ≤ ((5423:ℝ)+1)/10000 := by
  rw [d34]
  exact reciprocal_bracket 340 5423 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d35 : d 3 5 = Real.sqrt (340/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((-17:ℝ)/10-(0:ℝ)/10)^2 + (0- (-Real.sqrt 51 /10))^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket35 : (5423:ℝ)/10000 ≤ (d 3 5)⁻¹ ∧
    (d 3 5)⁻¹ ≤ ((5423:ℝ)+1)/10000 := by
  rw [d35]
  exact reciprocal_bracket 340 5423 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem d45 : d 4 5 = Real.sqrt (204/100) := by
  have h : (Real.sqrt (51:ℝ))^2=51 := Real.sq_sqrt (by norm_num)
  change Real.sqrt (((0:ℝ)/10-(0:ℝ)/10)^2 + (Real.sqrt 51 /10- (-Real.sqrt 51 /10))^2) = _
  congr 1
  norm_num <;> nlinarith only [h]
theorem bracket45 : (7001:ℝ)/10000 ≤ (d 4 5)⁻¹ ∧
    (d 4 5)⁻¹ ≤ ((7001:ℝ)+1)/10000 := by
  rw [d45]
  exact reciprocal_bracket 204 7001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem dist_symm (x y : ℝ) : dist (-x) (-y) = dist x y := by simp [dist]
theorem d_symm (i j : Fin 6) : d i j = d j i := by
  unfold d
  rw [← dist_symm (x j-x i) (y j-y i), neg_sub,neg_sub]
def a0 : ℝ := 10^6 + v 0 - ((d 0 1)⁻¹ + (d 0 2)⁻¹ + (d 0 3)⁻¹ + (d 0 4)⁻¹ + (d 0 5)⁻¹)
def t0 : ℝ := (a0)⁻¹
theorem amin0 : (500000:ℝ) < a0 := by
  unfold a0

  rw [show v 0 = (-21665:ℝ)/10000 by rfl]
  linarith only [bracket01.2,bracket02.2,bracket03.2,bracket04.2,bracket05.2]
theorem tpos0 : 0 < t0 := inv_pos.mpr (lt_trans (by norm_num) amin0)
theorem tmax0 : t0 ≤ 2/10^6 := by
  unfold t0
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin0)]
  linarith only [amin0]
def a1 : ℝ := 10^6 + v 1 - ((d 1 0)⁻¹ + (d 1 2)⁻¹ + (d 1 3)⁻¹ + (d 1 4)⁻¹ + (d 1 5)⁻¹)
def t1 : ℝ := (a1)⁻¹
theorem amin1 : (500000:ℝ) < a1 := by
  unfold a1
  rw [d_symm 1 0]
  rw [show v 1 = (-21665:ℝ)/10000 by rfl]
  linarith only [bracket01.2,bracket12.2,bracket13.2,bracket14.2,bracket15.2]
theorem tpos1 : 0 < t1 := inv_pos.mpr (lt_trans (by norm_num) amin1)
theorem tmax1 : t1 ≤ 2/10^6 := by
  unfold t1
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin1)]
  linarith only [amin1]
def a2 : ℝ := 10^6 + v 2 - ((d 2 0)⁻¹ + (d 2 1)⁻¹ + (d 2 3)⁻¹ + (d 2 4)⁻¹ + (d 2 5)⁻¹)
def t2 : ℝ := (a2)⁻¹
theorem amin2 : (500000:ℝ) < a2 := by
  unfold a2
  rw [d_symm 2 0]
  rw [d_symm 2 1]
  rw [show v 2 = (-14109:ℝ)/10000 by rfl]
  linarith only [bracket02.2,bracket12.2,bracket23.2,bracket24.2,bracket25.2]
theorem tpos2 : 0 < t2 := inv_pos.mpr (lt_trans (by norm_num) amin2)
theorem tmax2 : t2 ≤ 2/10^6 := by
  unfold t2
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin2)]
  linarith only [amin2]
def a3 : ℝ := 10^6 + v 3 - ((d 3 0)⁻¹ + (d 3 1)⁻¹ + (d 3 2)⁻¹ + (d 3 4)⁻¹ + (d 3 5)⁻¹)
def t3 : ℝ := (a3)⁻¹
theorem amin3 : (500000:ℝ) < a3 := by
  unfold a3
  rw [d_symm 3 0]
  rw [d_symm 3 1]
  rw [d_symm 3 2]
  rw [show v 3 = (-14109:ℝ)/10000 by rfl]
  linarith only [bracket03.2,bracket13.2,bracket23.2,bracket34.2,bracket35.2]
theorem tpos3 : 0 < t3 := inv_pos.mpr (lt_trans (by norm_num) amin3)
theorem tmax3 : t3 ≤ 2/10^6 := by
  unfold t3
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin3)]
  linarith only [amin3]
def a4 : ℝ := 10^6 + v 4 - ((d 4 0)⁻¹ + (d 4 1)⁻¹ + (d 4 2)⁻¹ + (d 4 3)⁻¹ + (d 4 5)⁻¹)
def t4 : ℝ := (a4)⁻¹
theorem amin4 : (500000:ℝ) < a4 := by
  unfold a4
  rw [d_symm 4 0]
  rw [d_symm 4 1]
  rw [d_symm 4 2]
  rw [d_symm 4 3]
  rw [show v 4 = (-19934:ℝ)/10000 by rfl]
  linarith only [bracket04.2,bracket14.2,bracket24.2,bracket34.2,bracket45.2]
theorem tpos4 : 0 < t4 := inv_pos.mpr (lt_trans (by norm_num) amin4)
theorem tmax4 : t4 ≤ 2/10^6 := by
  unfold t4
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin4)]
  linarith only [amin4]
def a5 : ℝ := 10^6 + v 5 - ((d 5 0)⁻¹ + (d 5 1)⁻¹ + (d 5 2)⁻¹ + (d 5 3)⁻¹ + (d 5 4)⁻¹)
def t5 : ℝ := (a5)⁻¹
theorem amin5 : (500000:ℝ) < a5 := by
  unfold a5
  rw [d_symm 5 0]
  rw [d_symm 5 1]
  rw [d_symm 5 2]
  rw [d_symm 5 3]
  rw [d_symm 5 4]
  rw [show v 5 = (-19934:ℝ)/10000 by rfl]
  linarith only [bracket05.2,bracket15.2,bracket25.2,bracket35.2,bracket45.2]
theorem tpos5 : 0 < t5 := inv_pos.mpr (lt_trans (by norm_num) amin5)
theorem tmax5 : t5 ≤ 2/10^6 := by
  unfold t5
  rw [inv_eq_one_div, div_le_iff₀ (lt_trans (by norm_num) amin5)]
  linarith only [amin5]
def w0 : ℝ := (dist (x 0-x 0-t0) (y 0-y 0))⁻¹ + (dist (x 0-x 1-t1) (y 0-y 1))⁻¹ + (dist (x 0-x 2-t2) (y 0-y 2))⁻¹ + (dist (x 0-x 3-t3) (y 0-y 3))⁻¹ + (dist (x 0-x 4-t4) (y 0-y 4))⁻¹ + (dist (x 0-x 5-t5) (y 0-y 5))⁻¹
theorem shift0 : |w0 - 10^6 - v 0| ≤ 105/10^7 := by
  have hm : dist (x 0-x 0-t0) (y 0-y 0) = t0 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos0]
  have h1 : 1 ≤ dist (x 0-x 1) (y 0-y 1) := by
    change 1 ≤ d 0 1
    rw [d01]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB1 := abs_le.mp (reciprocal_move (x 0-x 1) (y 0-y 1) t1 tpos1.le tmax1 h1)
  change -(21/10^7:ℝ) ≤ (dist (x 0-x 1-t1) (y 0-y 1))⁻¹ - (d 0 1)⁻¹ ∧
     (dist (x 0-x 1-t1) (y 0-y 1))⁻¹ - (d 0 1)⁻¹ ≤ 21/10^7 at hB1
  have h2 : 1 ≤ dist (x 0-x 2) (y 0-y 2) := by
    change 1 ≤ d 0 2
    rw [d02]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB2 := abs_le.mp (reciprocal_move (x 0-x 2) (y 0-y 2) t2 tpos2.le tmax2 h2)
  change -(21/10^7:ℝ) ≤ (dist (x 0-x 2-t2) (y 0-y 2))⁻¹ - (d 0 2)⁻¹ ∧
     (dist (x 0-x 2-t2) (y 0-y 2))⁻¹ - (d 0 2)⁻¹ ≤ 21/10^7 at hB2
  have h3 : 1 ≤ dist (x 0-x 3) (y 0-y 3) := by
    change 1 ≤ d 0 3
    rw [d03]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB3 := abs_le.mp (reciprocal_move (x 0-x 3) (y 0-y 3) t3 tpos3.le tmax3 h3)
  change -(21/10^7:ℝ) ≤ (dist (x 0-x 3-t3) (y 0-y 3))⁻¹ - (d 0 3)⁻¹ ∧
     (dist (x 0-x 3-t3) (y 0-y 3))⁻¹ - (d 0 3)⁻¹ ≤ 21/10^7 at hB3
  have h4 : 1 ≤ dist (x 0-x 4) (y 0-y 4) := by
    change 1 ≤ d 0 4
    rw [d04]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB4 := abs_le.mp (reciprocal_move (x 0-x 4) (y 0-y 4) t4 tpos4.le tmax4 h4)
  change -(21/10^7:ℝ) ≤ (dist (x 0-x 4-t4) (y 0-y 4))⁻¹ - (d 0 4)⁻¹ ∧
     (dist (x 0-x 4-t4) (y 0-y 4))⁻¹ - (d 0 4)⁻¹ ≤ 21/10^7 at hB4
  have h5 : 1 ≤ dist (x 0-x 5) (y 0-y 5) := by
    change 1 ≤ d 0 5
    rw [d05]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB5 := abs_le.mp (reciprocal_move (x 0-x 5) (y 0-y 5) t5 tpos5.le tmax5 h5)
  change -(21/10^7:ℝ) ≤ (dist (x 0-x 5-t5) (y 0-y 5))⁻¹ - (d 0 5)⁻¹ ∧
     (dist (x 0-x 5-t5) (y 0-y 5))⁻¹ - (d 0 5)⁻¹ ≤ 21/10^7 at hB5
  unfold w0
  rw [hm]
  simp only [t0, inv_inv, a0, abs_le]
  constructor <;> linarith only [hB1.1,hB1.2,hB2.1,hB2.2,hB3.1,hB3.2,hB4.1,hB4.2,hB5.1,hB5.2]
def w1 : ℝ := (dist (x 1-x 0-t0) (y 1-y 0))⁻¹ + (dist (x 1-x 1-t1) (y 1-y 1))⁻¹ + (dist (x 1-x 2-t2) (y 1-y 2))⁻¹ + (dist (x 1-x 3-t3) (y 1-y 3))⁻¹ + (dist (x 1-x 4-t4) (y 1-y 4))⁻¹ + (dist (x 1-x 5-t5) (y 1-y 5))⁻¹
theorem shift1 : |w1 - 10^6 - v 1| ≤ 105/10^7 := by
  have hm : dist (x 1-x 1-t1) (y 1-y 1) = t1 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos1]
  have h0 : 1 ≤ dist (x 1-x 0) (y 1-y 0) := by
    change 1 ≤ d 1 0
    rw [d_symm 1 0, d01]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB0 := abs_le.mp (reciprocal_move (x 1-x 0) (y 1-y 0) t0 tpos0.le tmax0 h0)
  change -(21/10^7:ℝ) ≤ (dist (x 1-x 0-t0) (y 1-y 0))⁻¹ - (d 1 0)⁻¹ ∧
     (dist (x 1-x 0-t0) (y 1-y 0))⁻¹ - (d 1 0)⁻¹ ≤ 21/10^7 at hB0
  have h2 : 1 ≤ dist (x 1-x 2) (y 1-y 2) := by
    change 1 ≤ d 1 2
    rw [d12]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB2 := abs_le.mp (reciprocal_move (x 1-x 2) (y 1-y 2) t2 tpos2.le tmax2 h2)
  change -(21/10^7:ℝ) ≤ (dist (x 1-x 2-t2) (y 1-y 2))⁻¹ - (d 1 2)⁻¹ ∧
     (dist (x 1-x 2-t2) (y 1-y 2))⁻¹ - (d 1 2)⁻¹ ≤ 21/10^7 at hB2
  have h3 : 1 ≤ dist (x 1-x 3) (y 1-y 3) := by
    change 1 ≤ d 1 3
    rw [d13]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB3 := abs_le.mp (reciprocal_move (x 1-x 3) (y 1-y 3) t3 tpos3.le tmax3 h3)
  change -(21/10^7:ℝ) ≤ (dist (x 1-x 3-t3) (y 1-y 3))⁻¹ - (d 1 3)⁻¹ ∧
     (dist (x 1-x 3-t3) (y 1-y 3))⁻¹ - (d 1 3)⁻¹ ≤ 21/10^7 at hB3
  have h4 : 1 ≤ dist (x 1-x 4) (y 1-y 4) := by
    change 1 ≤ d 1 4
    rw [d14]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB4 := abs_le.mp (reciprocal_move (x 1-x 4) (y 1-y 4) t4 tpos4.le tmax4 h4)
  change -(21/10^7:ℝ) ≤ (dist (x 1-x 4-t4) (y 1-y 4))⁻¹ - (d 1 4)⁻¹ ∧
     (dist (x 1-x 4-t4) (y 1-y 4))⁻¹ - (d 1 4)⁻¹ ≤ 21/10^7 at hB4
  have h5 : 1 ≤ dist (x 1-x 5) (y 1-y 5) := by
    change 1 ≤ d 1 5
    rw [d15]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB5 := abs_le.mp (reciprocal_move (x 1-x 5) (y 1-y 5) t5 tpos5.le tmax5 h5)
  change -(21/10^7:ℝ) ≤ (dist (x 1-x 5-t5) (y 1-y 5))⁻¹ - (d 1 5)⁻¹ ∧
     (dist (x 1-x 5-t5) (y 1-y 5))⁻¹ - (d 1 5)⁻¹ ≤ 21/10^7 at hB5
  unfold w1
  rw [hm]
  simp only [t1, inv_inv, a1, abs_le]
  constructor <;> linarith only [hB0.1,hB0.2,hB2.1,hB2.2,hB3.1,hB3.2,hB4.1,hB4.2,hB5.1,hB5.2]
def w2 : ℝ := (dist (x 2-x 0-t0) (y 2-y 0))⁻¹ + (dist (x 2-x 1-t1) (y 2-y 1))⁻¹ + (dist (x 2-x 2-t2) (y 2-y 2))⁻¹ + (dist (x 2-x 3-t3) (y 2-y 3))⁻¹ + (dist (x 2-x 4-t4) (y 2-y 4))⁻¹ + (dist (x 2-x 5-t5) (y 2-y 5))⁻¹
theorem shift2 : |w2 - 10^6 - v 2| ≤ 105/10^7 := by
  have hm : dist (x 2-x 2-t2) (y 2-y 2) = t2 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos2]
  have h0 : 1 ≤ dist (x 2-x 0) (y 2-y 0) := by
    change 1 ≤ d 2 0
    rw [d_symm 2 0, d02]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB0 := abs_le.mp (reciprocal_move (x 2-x 0) (y 2-y 0) t0 tpos0.le tmax0 h0)
  change -(21/10^7:ℝ) ≤ (dist (x 2-x 0-t0) (y 2-y 0))⁻¹ - (d 2 0)⁻¹ ∧
     (dist (x 2-x 0-t0) (y 2-y 0))⁻¹ - (d 2 0)⁻¹ ≤ 21/10^7 at hB0
  have h1 : 1 ≤ dist (x 2-x 1) (y 2-y 1) := by
    change 1 ≤ d 2 1
    rw [d_symm 2 1, d12]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB1 := abs_le.mp (reciprocal_move (x 2-x 1) (y 2-y 1) t1 tpos1.le tmax1 h1)
  change -(21/10^7:ℝ) ≤ (dist (x 2-x 1-t1) (y 2-y 1))⁻¹ - (d 2 1)⁻¹ ∧
     (dist (x 2-x 1-t1) (y 2-y 1))⁻¹ - (d 2 1)⁻¹ ≤ 21/10^7 at hB1
  have h3 : 1 ≤ dist (x 2-x 3) (y 2-y 3) := by
    change 1 ≤ d 2 3
    rw [d23]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB3 := abs_le.mp (reciprocal_move (x 2-x 3) (y 2-y 3) t3 tpos3.le tmax3 h3)
  change -(21/10^7:ℝ) ≤ (dist (x 2-x 3-t3) (y 2-y 3))⁻¹ - (d 2 3)⁻¹ ∧
     (dist (x 2-x 3-t3) (y 2-y 3))⁻¹ - (d 2 3)⁻¹ ≤ 21/10^7 at hB3
  have h4 : 1 ≤ dist (x 2-x 4) (y 2-y 4) := by
    change 1 ≤ d 2 4
    rw [d24]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB4 := abs_le.mp (reciprocal_move (x 2-x 4) (y 2-y 4) t4 tpos4.le tmax4 h4)
  change -(21/10^7:ℝ) ≤ (dist (x 2-x 4-t4) (y 2-y 4))⁻¹ - (d 2 4)⁻¹ ∧
     (dist (x 2-x 4-t4) (y 2-y 4))⁻¹ - (d 2 4)⁻¹ ≤ 21/10^7 at hB4
  have h5 : 1 ≤ dist (x 2-x 5) (y 2-y 5) := by
    change 1 ≤ d 2 5
    rw [d25]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB5 := abs_le.mp (reciprocal_move (x 2-x 5) (y 2-y 5) t5 tpos5.le tmax5 h5)
  change -(21/10^7:ℝ) ≤ (dist (x 2-x 5-t5) (y 2-y 5))⁻¹ - (d 2 5)⁻¹ ∧
     (dist (x 2-x 5-t5) (y 2-y 5))⁻¹ - (d 2 5)⁻¹ ≤ 21/10^7 at hB5
  unfold w2
  rw [hm]
  simp only [t2, inv_inv, a2, abs_le]
  constructor <;> linarith only [hB0.1,hB0.2,hB1.1,hB1.2,hB3.1,hB3.2,hB4.1,hB4.2,hB5.1,hB5.2]
def w3 : ℝ := (dist (x 3-x 0-t0) (y 3-y 0))⁻¹ + (dist (x 3-x 1-t1) (y 3-y 1))⁻¹ + (dist (x 3-x 2-t2) (y 3-y 2))⁻¹ + (dist (x 3-x 3-t3) (y 3-y 3))⁻¹ + (dist (x 3-x 4-t4) (y 3-y 4))⁻¹ + (dist (x 3-x 5-t5) (y 3-y 5))⁻¹
theorem shift3 : |w3 - 10^6 - v 3| ≤ 105/10^7 := by
  have hm : dist (x 3-x 3-t3) (y 3-y 3) = t3 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos3]
  have h0 : 1 ≤ dist (x 3-x 0) (y 3-y 0) := by
    change 1 ≤ d 3 0
    rw [d_symm 3 0, d03]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB0 := abs_le.mp (reciprocal_move (x 3-x 0) (y 3-y 0) t0 tpos0.le tmax0 h0)
  change -(21/10^7:ℝ) ≤ (dist (x 3-x 0-t0) (y 3-y 0))⁻¹ - (d 3 0)⁻¹ ∧
     (dist (x 3-x 0-t0) (y 3-y 0))⁻¹ - (d 3 0)⁻¹ ≤ 21/10^7 at hB0
  have h1 : 1 ≤ dist (x 3-x 1) (y 3-y 1) := by
    change 1 ≤ d 3 1
    rw [d_symm 3 1, d13]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB1 := abs_le.mp (reciprocal_move (x 3-x 1) (y 3-y 1) t1 tpos1.le tmax1 h1)
  change -(21/10^7:ℝ) ≤ (dist (x 3-x 1-t1) (y 3-y 1))⁻¹ - (d 3 1)⁻¹ ∧
     (dist (x 3-x 1-t1) (y 3-y 1))⁻¹ - (d 3 1)⁻¹ ≤ 21/10^7 at hB1
  have h2 : 1 ≤ dist (x 3-x 2) (y 3-y 2) := by
    change 1 ≤ d 3 2
    rw [d_symm 3 2, d23]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB2 := abs_le.mp (reciprocal_move (x 3-x 2) (y 3-y 2) t2 tpos2.le tmax2 h2)
  change -(21/10^7:ℝ) ≤ (dist (x 3-x 2-t2) (y 3-y 2))⁻¹ - (d 3 2)⁻¹ ∧
     (dist (x 3-x 2-t2) (y 3-y 2))⁻¹ - (d 3 2)⁻¹ ≤ 21/10^7 at hB2
  have h4 : 1 ≤ dist (x 3-x 4) (y 3-y 4) := by
    change 1 ≤ d 3 4
    rw [d34]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB4 := abs_le.mp (reciprocal_move (x 3-x 4) (y 3-y 4) t4 tpos4.le tmax4 h4)
  change -(21/10^7:ℝ) ≤ (dist (x 3-x 4-t4) (y 3-y 4))⁻¹ - (d 3 4)⁻¹ ∧
     (dist (x 3-x 4-t4) (y 3-y 4))⁻¹ - (d 3 4)⁻¹ ≤ 21/10^7 at hB4
  have h5 : 1 ≤ dist (x 3-x 5) (y 3-y 5) := by
    change 1 ≤ d 3 5
    rw [d35]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB5 := abs_le.mp (reciprocal_move (x 3-x 5) (y 3-y 5) t5 tpos5.le tmax5 h5)
  change -(21/10^7:ℝ) ≤ (dist (x 3-x 5-t5) (y 3-y 5))⁻¹ - (d 3 5)⁻¹ ∧
     (dist (x 3-x 5-t5) (y 3-y 5))⁻¹ - (d 3 5)⁻¹ ≤ 21/10^7 at hB5
  unfold w3
  rw [hm]
  simp only [t3, inv_inv, a3, abs_le]
  constructor <;> linarith only [hB0.1,hB0.2,hB1.1,hB1.2,hB2.1,hB2.2,hB4.1,hB4.2,hB5.1,hB5.2]
def w4 : ℝ := (dist (x 4-x 0-t0) (y 4-y 0))⁻¹ + (dist (x 4-x 1-t1) (y 4-y 1))⁻¹ + (dist (x 4-x 2-t2) (y 4-y 2))⁻¹ + (dist (x 4-x 3-t3) (y 4-y 3))⁻¹ + (dist (x 4-x 4-t4) (y 4-y 4))⁻¹ + (dist (x 4-x 5-t5) (y 4-y 5))⁻¹
theorem shift4 : |w4 - 10^6 - v 4| ≤ 105/10^7 := by
  have hm : dist (x 4-x 4-t4) (y 4-y 4) = t4 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos4]
  have h0 : 1 ≤ dist (x 4-x 0) (y 4-y 0) := by
    change 1 ≤ d 4 0
    rw [d_symm 4 0, d04]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB0 := abs_le.mp (reciprocal_move (x 4-x 0) (y 4-y 0) t0 tpos0.le tmax0 h0)
  change -(21/10^7:ℝ) ≤ (dist (x 4-x 0-t0) (y 4-y 0))⁻¹ - (d 4 0)⁻¹ ∧
     (dist (x 4-x 0-t0) (y 4-y 0))⁻¹ - (d 4 0)⁻¹ ≤ 21/10^7 at hB0
  have h1 : 1 ≤ dist (x 4-x 1) (y 4-y 1) := by
    change 1 ≤ d 4 1
    rw [d_symm 4 1, d14]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB1 := abs_le.mp (reciprocal_move (x 4-x 1) (y 4-y 1) t1 tpos1.le tmax1 h1)
  change -(21/10^7:ℝ) ≤ (dist (x 4-x 1-t1) (y 4-y 1))⁻¹ - (d 4 1)⁻¹ ∧
     (dist (x 4-x 1-t1) (y 4-y 1))⁻¹ - (d 4 1)⁻¹ ≤ 21/10^7 at hB1
  have h2 : 1 ≤ dist (x 4-x 2) (y 4-y 2) := by
    change 1 ≤ d 4 2
    rw [d_symm 4 2, d24]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB2 := abs_le.mp (reciprocal_move (x 4-x 2) (y 4-y 2) t2 tpos2.le tmax2 h2)
  change -(21/10^7:ℝ) ≤ (dist (x 4-x 2-t2) (y 4-y 2))⁻¹ - (d 4 2)⁻¹ ∧
     (dist (x 4-x 2-t2) (y 4-y 2))⁻¹ - (d 4 2)⁻¹ ≤ 21/10^7 at hB2
  have h3 : 1 ≤ dist (x 4-x 3) (y 4-y 3) := by
    change 1 ≤ d 4 3
    rw [d_symm 4 3, d34]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB3 := abs_le.mp (reciprocal_move (x 4-x 3) (y 4-y 3) t3 tpos3.le tmax3 h3)
  change -(21/10^7:ℝ) ≤ (dist (x 4-x 3-t3) (y 4-y 3))⁻¹ - (d 4 3)⁻¹ ∧
     (dist (x 4-x 3-t3) (y 4-y 3))⁻¹ - (d 4 3)⁻¹ ≤ 21/10^7 at hB3
  have h5 : 1 ≤ dist (x 4-x 5) (y 4-y 5) := by
    change 1 ≤ d 4 5
    rw [d45]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB5 := abs_le.mp (reciprocal_move (x 4-x 5) (y 4-y 5) t5 tpos5.le tmax5 h5)
  change -(21/10^7:ℝ) ≤ (dist (x 4-x 5-t5) (y 4-y 5))⁻¹ - (d 4 5)⁻¹ ∧
     (dist (x 4-x 5-t5) (y 4-y 5))⁻¹ - (d 4 5)⁻¹ ≤ 21/10^7 at hB5
  unfold w4
  rw [hm]
  simp only [t4, inv_inv, a4, abs_le]
  constructor <;> linarith only [hB0.1,hB0.2,hB1.1,hB1.2,hB2.1,hB2.2,hB3.1,hB3.2,hB5.1,hB5.2]
def w5 : ℝ := (dist (x 5-x 0-t0) (y 5-y 0))⁻¹ + (dist (x 5-x 1-t1) (y 5-y 1))⁻¹ + (dist (x 5-x 2-t2) (y 5-y 2))⁻¹ + (dist (x 5-x 3-t3) (y 5-y 3))⁻¹ + (dist (x 5-x 4-t4) (y 5-y 4))⁻¹ + (dist (x 5-x 5-t5) (y 5-y 5))⁻¹
theorem shift5 : |w5 - 10^6 - v 5| ≤ 105/10^7 := by
  have hm : dist (x 5-x 5-t5) (y 5-y 5) = t5 := by
    simp [dist, Real.sqrt_sq_eq_abs, abs_of_pos tpos5]
  have h0 : 1 ≤ dist (x 5-x 0) (y 5-y 0) := by
    change 1 ≤ d 5 0
    rw [d_symm 5 0, d05]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB0 := abs_le.mp (reciprocal_move (x 5-x 0) (y 5-y 0) t0 tpos0.le tmax0 h0)
  change -(21/10^7:ℝ) ≤ (dist (x 5-x 0-t0) (y 5-y 0))⁻¹ - (d 5 0)⁻¹ ∧
     (dist (x 5-x 0-t0) (y 5-y 0))⁻¹ - (d 5 0)⁻¹ ≤ 21/10^7 at hB0
  have h1 : 1 ≤ dist (x 5-x 1) (y 5-y 1) := by
    change 1 ≤ d 5 1
    rw [d_symm 5 1, d15]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB1 := abs_le.mp (reciprocal_move (x 5-x 1) (y 5-y 1) t1 tpos1.le tmax1 h1)
  change -(21/10^7:ℝ) ≤ (dist (x 5-x 1-t1) (y 5-y 1))⁻¹ - (d 5 1)⁻¹ ∧
     (dist (x 5-x 1-t1) (y 5-y 1))⁻¹ - (d 5 1)⁻¹ ≤ 21/10^7 at hB1
  have h2 : 1 ≤ dist (x 5-x 2) (y 5-y 2) := by
    change 1 ≤ d 5 2
    rw [d_symm 5 2, d25]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB2 := abs_le.mp (reciprocal_move (x 5-x 2) (y 5-y 2) t2 tpos2.le tmax2 h2)
  change -(21/10^7:ℝ) ≤ (dist (x 5-x 2-t2) (y 5-y 2))⁻¹ - (d 5 2)⁻¹ ∧
     (dist (x 5-x 2-t2) (y 5-y 2))⁻¹ - (d 5 2)⁻¹ ≤ 21/10^7 at hB2
  have h3 : 1 ≤ dist (x 5-x 3) (y 5-y 3) := by
    change 1 ≤ d 5 3
    rw [d_symm 5 3, d35]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB3 := abs_le.mp (reciprocal_move (x 5-x 3) (y 5-y 3) t3 tpos3.le tmax3 h3)
  change -(21/10^7:ℝ) ≤ (dist (x 5-x 3-t3) (y 5-y 3))⁻¹ - (d 5 3)⁻¹ ∧
     (dist (x 5-x 3-t3) (y 5-y 3))⁻¹ - (d 5 3)⁻¹ ≤ 21/10^7 at hB3
  have h4 : 1 ≤ dist (x 5-x 4) (y 5-y 4) := by
    change 1 ≤ d 5 4
    rw [d_symm 5 4, d45]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hB4 := abs_le.mp (reciprocal_move (x 5-x 4) (y 5-y 4) t4 tpos4.le tmax4 h4)
  change -(21/10^7:ℝ) ≤ (dist (x 5-x 4-t4) (y 5-y 4))⁻¹ - (d 5 4)⁻¹ ∧
     (dist (x 5-x 4-t4) (y 5-y 4))⁻¹ - (d 5 4)⁻¹ ≤ 21/10^7 at hB4
  unfold w5
  rw [hm]
  simp only [t5, inv_inv, a5, abs_le]
  constructor <;> linarith only [hB0.1,hB0.2,hB1.1,hB1.2,hB2.1,hB2.2,hB3.1,hB3.2,hB4.1,hB4.2]
def val01 : ℝ := w0 + w1 + (d 0 1)⁻¹
theorem margin01 : val01 ≤ 2000000 - 36187/10000 + 210/10^7 := by
  unfold val01
  have h0 := (abs_le.mp shift0).2
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h1 := (abs_le.mp shift1).2
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  linarith only [h0,h1,bracket01.2]
def val02 : ℝ := w0 + w2 + (d 0 2)⁻¹
def val12 : ℝ := w1 + w2 + (d 1 2)⁻¹
def val03 : ℝ := w0 + w3 + (d 0 3)⁻¹
def val13 : ℝ := w1 + w3 + (d 1 3)⁻¹
def val23 : ℝ := w2 + w3 + (d 2 3)⁻¹
def val04 : ℝ := w0 + w4 + (d 0 4)⁻¹
def val14 : ℝ := w1 + w4 + (d 1 4)⁻¹
def val24 : ℝ := w2 + w4 + (d 2 4)⁻¹
def val34 : ℝ := w3 + w4 + (d 3 4)⁻¹
def val05 : ℝ := w0 + w5 + (d 0 5)⁻¹
def val15 : ℝ := w1 + w5 + (d 1 5)⁻¹
def val25 : ℝ := w2 + w5 + (d 2 5)⁻¹
def val35 : ℝ := w3 + w5 + (d 3 5)⁻¹
def val45 : ℝ := w4 + w5 + (d 4 5)⁻¹
def val012 : ℝ := w0 + w1 + w2 + (d 0 1)⁻¹ + (d 0 2)⁻¹ + (d 1 2)⁻¹
theorem margin012 : 3000000 - 36131/10000 - 315/10^7 ≤ val012 := by
  unfold val012
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  linarith only [h0,h1,h2,bracket01.1,bracket02.1,bracket12.1]
def val013 : ℝ := w0 + w1 + w3 + (d 0 1)⁻¹ + (d 0 3)⁻¹ + (d 1 3)⁻¹
theorem margin013 : 3000000 - 36131/10000 - 315/10^7 ≤ val013 := by
  unfold val013
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  linarith only [h0,h1,h3,bracket01.1,bracket03.1,bracket13.1]
def val023 : ℝ := w0 + w2 + w3 + (d 0 2)⁻¹ + (d 0 3)⁻¹ + (d 2 3)⁻¹
theorem margin023 : 3000000 - 36131/10000 - 315/10^7 ≤ val023 := by
  unfold val023
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  linarith only [h0,h2,h3,bracket02.1,bracket03.1,bracket23.1]
def val123 : ℝ := w1 + w2 + w3 + (d 1 2)⁻¹ + (d 1 3)⁻¹ + (d 2 3)⁻¹
theorem margin123 : 3000000 - 36131/10000 - 315/10^7 ≤ val123 := by
  unfold val123
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  linarith only [h1,h2,h3,bracket12.1,bracket13.1,bracket23.1]
def val014 : ℝ := w0 + w1 + w4 + (d 0 1)⁻¹ + (d 0 4)⁻¹ + (d 1 4)⁻¹
theorem margin014 : 3000000 - 36131/10000 - 315/10^7 ≤ val014 := by
  unfold val014
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h0,h1,h4,bracket01.1,bracket04.1,bracket14.1]
def val024 : ℝ := w0 + w2 + w4 + (d 0 2)⁻¹ + (d 0 4)⁻¹ + (d 2 4)⁻¹
theorem margin024 : 3000000 - 36131/10000 - 315/10^7 ≤ val024 := by
  unfold val024
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h0,h2,h4,bracket02.1,bracket04.1,bracket24.1]
def val124 : ℝ := w1 + w2 + w4 + (d 1 2)⁻¹ + (d 1 4)⁻¹ + (d 2 4)⁻¹
theorem margin124 : 3000000 - 36131/10000 - 315/10^7 ≤ val124 := by
  unfold val124
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h1,h2,h4,bracket12.1,bracket14.1,bracket24.1]
def val034 : ℝ := w0 + w3 + w4 + (d 0 3)⁻¹ + (d 0 4)⁻¹ + (d 3 4)⁻¹
theorem margin034 : 3000000 - 36131/10000 - 315/10^7 ≤ val034 := by
  unfold val034
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h0,h3,h4,bracket03.1,bracket04.1,bracket34.1]
def val134 : ℝ := w1 + w3 + w4 + (d 1 3)⁻¹ + (d 1 4)⁻¹ + (d 3 4)⁻¹
theorem margin134 : 3000000 - 36131/10000 - 315/10^7 ≤ val134 := by
  unfold val134
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h1,h3,h4,bracket13.1,bracket14.1,bracket34.1]
def val234 : ℝ := w2 + w3 + w4 + (d 2 3)⁻¹ + (d 2 4)⁻¹ + (d 3 4)⁻¹
theorem margin234 : 3000000 - 36131/10000 - 315/10^7 ≤ val234 := by
  unfold val234
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  linarith only [h2,h3,h4,bracket23.1,bracket24.1,bracket34.1]
def val015 : ℝ := w0 + w1 + w5 + (d 0 1)⁻¹ + (d 0 5)⁻¹ + (d 1 5)⁻¹
theorem margin015 : 3000000 - 36131/10000 - 315/10^7 ≤ val015 := by
  unfold val015
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h0,h1,h5,bracket01.1,bracket05.1,bracket15.1]
def val025 : ℝ := w0 + w2 + w5 + (d 0 2)⁻¹ + (d 0 5)⁻¹ + (d 2 5)⁻¹
theorem margin025 : 3000000 - 36131/10000 - 315/10^7 ≤ val025 := by
  unfold val025
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h0,h2,h5,bracket02.1,bracket05.1,bracket25.1]
def val125 : ℝ := w1 + w2 + w5 + (d 1 2)⁻¹ + (d 1 5)⁻¹ + (d 2 5)⁻¹
theorem margin125 : 3000000 - 36131/10000 - 315/10^7 ≤ val125 := by
  unfold val125
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h1,h2,h5,bracket12.1,bracket15.1,bracket25.1]
def val035 : ℝ := w0 + w3 + w5 + (d 0 3)⁻¹ + (d 0 5)⁻¹ + (d 3 5)⁻¹
theorem margin035 : 3000000 - 36131/10000 - 315/10^7 ≤ val035 := by
  unfold val035
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h0,h3,h5,bracket03.1,bracket05.1,bracket35.1]
def val135 : ℝ := w1 + w3 + w5 + (d 1 3)⁻¹ + (d 1 5)⁻¹ + (d 3 5)⁻¹
theorem margin135 : 3000000 - 36131/10000 - 315/10^7 ≤ val135 := by
  unfold val135
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h1,h3,h5,bracket13.1,bracket15.1,bracket35.1]
def val235 : ℝ := w2 + w3 + w5 + (d 2 3)⁻¹ + (d 2 5)⁻¹ + (d 3 5)⁻¹
theorem margin235 : 3000000 - 36131/10000 - 315/10^7 ≤ val235 := by
  unfold val235
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h2,h3,h5,bracket23.1,bracket25.1,bracket35.1]
def val045 : ℝ := w0 + w4 + w5 + (d 0 4)⁻¹ + (d 0 5)⁻¹ + (d 4 5)⁻¹
theorem margin045 : 3000000 - 36131/10000 - 315/10^7 ≤ val045 := by
  unfold val045
  have h0 := (abs_le.mp shift0).1
  rw [show v 0 = (-21665:ℝ)/10000 by rfl] at h0
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h0,h4,h5,bracket04.1,bracket05.1,bracket45.1]
def val145 : ℝ := w1 + w4 + w5 + (d 1 4)⁻¹ + (d 1 5)⁻¹ + (d 4 5)⁻¹
theorem margin145 : 3000000 - 36131/10000 - 315/10^7 ≤ val145 := by
  unfold val145
  have h1 := (abs_le.mp shift1).1
  rw [show v 1 = (-21665:ℝ)/10000 by rfl] at h1
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h1,h4,h5,bracket14.1,bracket15.1,bracket45.1]
def val245 : ℝ := w2 + w4 + w5 + (d 2 4)⁻¹ + (d 2 5)⁻¹ + (d 4 5)⁻¹
theorem margin245 : 3000000 - 36131/10000 - 315/10^7 ≤ val245 := by
  unfold val245
  have h2 := (abs_le.mp shift2).1
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h2,h4,h5,bracket24.1,bracket25.1,bracket45.1]
def val345 : ℝ := w3 + w4 + w5 + (d 3 4)⁻¹ + (d 3 5)⁻¹ + (d 4 5)⁻¹
theorem margin345 : 3000000 - 36131/10000 - 315/10^7 ≤ val345 := by
  unfold val345
  have h3 := (abs_le.mp shift3).1
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h4 := (abs_le.mp shift4).1
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  have h5 := (abs_le.mp shift5).1
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h3,h4,h5,bracket34.1,bracket35.1,bracket45.1]
def val0123 : ℝ := w0 + w1 + w2 + w3 + (d 0 1)⁻¹ + (d 0 2)⁻¹ + (d 0 3)⁻¹ + (d 1 2)⁻¹ + (d 1 3)⁻¹ + (d 2 3)⁻¹
def val0124 : ℝ := w0 + w1 + w2 + w4 + (d 0 1)⁻¹ + (d 0 2)⁻¹ + (d 0 4)⁻¹ + (d 1 2)⁻¹ + (d 1 4)⁻¹ + (d 2 4)⁻¹
def val0134 : ℝ := w0 + w1 + w3 + w4 + (d 0 1)⁻¹ + (d 0 3)⁻¹ + (d 0 4)⁻¹ + (d 1 3)⁻¹ + (d 1 4)⁻¹ + (d 3 4)⁻¹
def val0234 : ℝ := w0 + w2 + w3 + w4 + (d 0 2)⁻¹ + (d 0 3)⁻¹ + (d 0 4)⁻¹ + (d 2 3)⁻¹ + (d 2 4)⁻¹ + (d 3 4)⁻¹
def val1234 : ℝ := w1 + w2 + w3 + w4 + (d 1 2)⁻¹ + (d 1 3)⁻¹ + (d 1 4)⁻¹ + (d 2 3)⁻¹ + (d 2 4)⁻¹ + (d 3 4)⁻¹
def val0125 : ℝ := w0 + w1 + w2 + w5 + (d 0 1)⁻¹ + (d 0 2)⁻¹ + (d 0 5)⁻¹ + (d 1 2)⁻¹ + (d 1 5)⁻¹ + (d 2 5)⁻¹
def val0135 : ℝ := w0 + w1 + w3 + w5 + (d 0 1)⁻¹ + (d 0 3)⁻¹ + (d 0 5)⁻¹ + (d 1 3)⁻¹ + (d 1 5)⁻¹ + (d 3 5)⁻¹
def val0235 : ℝ := w0 + w2 + w3 + w5 + (d 0 2)⁻¹ + (d 0 3)⁻¹ + (d 0 5)⁻¹ + (d 2 3)⁻¹ + (d 2 5)⁻¹ + (d 3 5)⁻¹
def val1235 : ℝ := w1 + w2 + w3 + w5 + (d 1 2)⁻¹ + (d 1 3)⁻¹ + (d 1 5)⁻¹ + (d 2 3)⁻¹ + (d 2 5)⁻¹ + (d 3 5)⁻¹
def val0145 : ℝ := w0 + w1 + w4 + w5 + (d 0 1)⁻¹ + (d 0 4)⁻¹ + (d 0 5)⁻¹ + (d 1 4)⁻¹ + (d 1 5)⁻¹ + (d 4 5)⁻¹
def val0245 : ℝ := w0 + w2 + w4 + w5 + (d 0 2)⁻¹ + (d 0 4)⁻¹ + (d 0 5)⁻¹ + (d 2 4)⁻¹ + (d 2 5)⁻¹ + (d 4 5)⁻¹
def val1245 : ℝ := w1 + w2 + w4 + w5 + (d 1 2)⁻¹ + (d 1 4)⁻¹ + (d 1 5)⁻¹ + (d 2 4)⁻¹ + (d 2 5)⁻¹ + (d 4 5)⁻¹
def val0345 : ℝ := w0 + w3 + w4 + w5 + (d 0 3)⁻¹ + (d 0 4)⁻¹ + (d 0 5)⁻¹ + (d 3 4)⁻¹ + (d 3 5)⁻¹ + (d 4 5)⁻¹
def val1345 : ℝ := w1 + w3 + w4 + w5 + (d 1 3)⁻¹ + (d 1 4)⁻¹ + (d 1 5)⁻¹ + (d 3 4)⁻¹ + (d 3 5)⁻¹ + (d 4 5)⁻¹
def val2345 : ℝ := w2 + w3 + w4 + w5 + (d 2 3)⁻¹ + (d 2 4)⁻¹ + (d 2 5)⁻¹ + (d 3 4)⁻¹ + (d 3 5)⁻¹ + (d 4 5)⁻¹
theorem margin2345 : val2345 ≤ 4000000 - 36446/10000 + 420/10^7 := by
  unfold val2345
  have h2 := (abs_le.mp shift2).2
  rw [show v 2 = (-14109:ℝ)/10000 by rfl] at h2
  have h3 := (abs_le.mp shift3).2
  rw [show v 3 = (-14109:ℝ)/10000 by rfl] at h3
  have h4 := (abs_le.mp shift4).2
  rw [show v 4 = (-19934:ℝ)/10000 by rfl] at h4
  have h5 := (abs_le.mp shift5).2
  rw [show v 5 = (-19934:ℝ)/10000 by rfl] at h5
  linarith only [h2,h3,h4,h5,bracket23.2,bracket24.2,bracket25.2,bracket34.2,bracket35.2,bracket45.2]
def F2 : ℝ := [val02,val12,val03,val13,val23,val04,val14,val24,val34,val05,val15,val25,val35,val45].foldr min val01
def F3 : ℝ := [val013,val023,val123,val014,val024,val124,val034,val134,val234,val015,val025,val125,val035,val135,val235,val045,val145,val245,val345].foldr min val012
def F4 : ℝ := [val0123,val0124,val0134,val0234,val1234,val0125,val0135,val0235,val1235,val0145,val0245,val1245,val0345,val1345].foldr min val2345
theorem fold_min_cap (xs : List ℝ) (z : ℝ) : xs.foldr min z ≤ z := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (min_le_right _ _) ih
theorem F3_low : 3000000 - 36131/10000 - 315/10^7 ≤ F3 := by
  simp only [F3, List.foldr_cons, List.foldr_nil, le_min_iff]
  repeat' constructor
  all_goals first | exact margin012 | exact margin013 | exact margin023 | exact margin123 | exact margin014 | exact margin024 | exact margin124 | exact margin034 | exact margin134 | exact margin234 | exact margin015 | exact margin025 | exact margin125 | exact margin035 | exact margin135 | exact margin235 | exact margin045 | exact margin145 | exact margin245 | exact margin345
theorem concrete_spectator_gap : 0 < 2*F3 - F2 - F4 := by
  have h2 : F2 ≤ val01 := fold_min_cap _ _
  have h4 : F4 ≤ val2345 := fold_min_cap _ _
  linarith only [F3_low, h2, h4, margin01, margin2345]
#print axioms concrete_spectator_gap
end
end ProtonSites
