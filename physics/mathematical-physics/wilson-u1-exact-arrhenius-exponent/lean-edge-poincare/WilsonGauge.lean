import WilsonTorusLift
import Mathlib.Tactic

open scoped BigOperators
namespace WilsonTorus
variable {A : Type*} [AddCommGroup A]

/-- The explicit vertex potential obtained by integrating first vertically
along x=0 and then horizontally along the target row. -/
def axisPotential (H V : ℕ → ℕ → A) (x y : ℕ) : A :=
  partialSum (fun j => V 0 j) y + partialSum (fun i => H i y) x

theorem partialSum_sub (f g : ℕ → A) (n : ℕ) :
    partialSum (fun i => f i-g i) n = partialSum f n-partialSum g n := by
  simp [partialSum,Finset.sum_sub_distrib]

theorem flat_horizontal_difference (L : ℕ) (H V : ℕ → ℕ → A)
    (hflat : ∀ x y, x<L → y<L → curl L H V x y = 0)
    (y : ℕ) (hy : y<L) (x : ℕ) (hx : x<L) :
    partialSum (fun i => H i (succ L y)-H i y) x = V x y-V 0 y := by
  induction x with
  | zero => simp [prefix_zero]
  | succ x IH =>
      rw [prefix_succ, IH (by omega)]
      have hh := hflat x y (by omega) hy
      unfold curl at hh
      rw [succ, if_pos (by omega : x+1<L)] at hh
      rw [show H x (succ L y)-H x y = V (x+1) y - V x y from by
        have hh' := congrArg (fun q : A => V (x+1) y - V x y - q) hh
        simp only [sub_zero] at hh'
        convert hh' using 1 <;> abel]
      abel

theorem flat_row_sum_step (L : ℕ) (H V : ℕ → ℕ → A) (hL : 0<L)
    (hflat : ∀ x y, x<L → y<L → curl L H V x y = 0)
    (y : ℕ) (hy : y<L) :
    partialSum (fun x => H x (succ L y)) L = partialSum (fun x => H x y) L := by
  let z := L-1
  have hz : z<L := by dsimp [z]; omega
  have hzl : z+1=L := by dsimp [z]; omega
  have hd := flat_horizontal_difference L H V hflat y hy z hz
  have he := hflat z y hz hy
  unfold curl at he
  rw [succ, if_neg (by omega : ¬z+1<L)] at he
  have hx : H z (succ L y)-H z y = V 0 y - V z y := by
    have he' := congrArg (fun q : A => V 0 y - V z y - q) he
    simp only [sub_zero] at he'
    convert he' using 1 <;> abel
  apply sub_eq_zero.mp
  have hsplit (f : ℕ → A) : partialSum f L = partialSum f z+f z :=
    (congrArg (partialSum f) hzl.symm).trans (prefix_succ f z)
  rw [← partialSum_sub,hsplit,hd,hx]
  abel

theorem flat_row_sum_equal (L : ℕ) (H V : ℕ → ℕ → A) (hL : 0<L)
    (hflat : ∀ x y, x<L → y<L → curl L H V x y = 0)
    (y : ℕ) (hy : y<L) :
    partialSum (fun x => H x y) L = periodH L H := by
  induction y with
  | zero => rfl
  | succ y IH =>
    have Hs := flat_row_sum_step L H V hL hflat y (by omega)
    rw [succ,if_pos (by omega : y+1<L)] at Hs
    exact Hs.trans (IH (by omega))

theorem flat_zero_period_gauge (L : ℕ) (H V : ℕ → ℕ → A) (hL : 0<L)
    (hflat : ∀ x y, x<L → y<L → curl L H V x y = 0)
    (hH : periodH L H = 0) (hV : periodV L V = 0) :
    ∃ φ : ℕ → ℕ → A, ∀ x y, x<L → y<L →
      H x y = φ (succ L x) y-φ x y ∧ V x y = φ x (succ L y)-φ x y := by
  refine ⟨axisPotential H V,fun x y hx hy => ⟨?_,?_⟩⟩
  · unfold axisPotential
    rw [show partialSum (fun j => V 0 j) y + partialSum (fun i => H i y) (succ L x) -
      (partialSum (fun j => V 0 j) y + partialSum (fun i => H i y) x) =
      partialSum (fun i => H i y) (succ L x)-partialSum (fun i => H i y) x by abel,
      prefix_delta L x _ hx, flat_row_sum_equal L H V hL hflat y hy,hH]
    split <;> simp
  · unfold axisPotential
    rw [show partialSum (fun j => V 0 j) (succ L y) +
        partialSum (fun i => H i (succ L y)) x -
      (partialSum (fun j => V 0 j) y + partialSum (fun i => H i y) x) =
      (partialSum (fun j => V 0 j) (succ L y)-partialSum (fun j => V 0 j) y) +
      (partialSum (fun i => H i (succ L y)) x-partialSum (fun i => H i y) x) by abel,
      prefix_delta L y _ hy,← partialSum_sub,
      flat_horizontal_difference L H V hflat y hy x hx]
    change _ = (V 0 y - (if y+1=L then periodV L V else 0))+(V x y-V 0 y)
    rw [hV]
    split <;> abel

#print axioms flat_zero_period_gauge
end WilsonTorus

namespace WilsonTorus
open scoped BigOperators
variable {A : Type*} [AddCommGroup A]

def gaugeH (L : ℕ) (φ : ℕ → ℕ → A) (x y : ℕ) := φ (succ L x) y-φ x y
def gaugeV (L : ℕ) (φ : ℕ → ℕ → A) (x y : ℕ) := φ x (succ L y)-φ x y

theorem gauge_curl_zero (L : ℕ) (φ : ℕ → ℕ → A) (x y : ℕ) :
    curl L (gaugeH L φ) (gaugeV L φ) x y = 0 := by
  unfold curl gaugeH gaugeV
  abel

theorem cycle_diff_sum_zero (L : ℕ) (f : ℕ → A) (hL : 0<L) :
    partialSum (fun i => f (succ L i)-f i) L = 0 := by
  have H (x : ℕ) (hx : x<L) :
      partialSum (fun i => f (succ L i)-f i) x = f x-f 0 := by
    induction x with
    | zero => simp [prefix_zero]
    | succ x IH =>
      rw [prefix_succ,IH (by omega),succ,if_pos (by omega : x+1<L)]
      abel
  let x := L-1
  have hx : x<L := by dsimp [x]; omega
  have ex : x+1=L := by dsimp [x]; omega
  calc
    _ = partialSum (fun i => f (succ L i)-f i) (x+1) :=
      congrArg (partialSum _) ex.symm
    _ = _ := by rw [prefix_succ,H x hx,succ,if_neg (by omega : ¬x+1<L)]; abel

theorem gauge_zero_periods (L : ℕ) (φ : ℕ → ℕ → A) (hL : 0<L) :
    periodH L (gaugeH L φ) = 0 ∧ periodV L (gaugeV L φ) = 0 :=
  ⟨cycle_diff_sum_zero L (fun i => φ i 0) hL,cycle_diff_sum_zero L (fun i => φ 0 i) hL⟩

theorem finite_flat_zero_period_gauge {L : ℕ} (hL : 0<L) (H V : Fin L → Fin L → A) :
    ((∀ x y, H x y + V (succFin x) y-H x (succFin y)-V x y = 0) ∧
      periodH L (extend2 H) = 0 ∧ periodV L (extend2 V) = 0) ↔
    ∃ φ : Fin L → Fin L → A, ∀ x y,
      H x y = φ (succFin x) y-φ x y ∧ V x y = φ x (succFin y)-φ x y := by
  constructor
  · rintro ⟨hC,hH,hV⟩
    have hC' (x y : ℕ) (hx : x<L) (hy : y<L) :
        curl L (extend2 H) (extend2 V) x y = 0 := by
      have S := hC ⟨x,hx⟩ ⟨y,hy⟩
      simpa [curl,extend2,succFin,hx,hy,succ_lt L x hx,succ_lt L y hy] using S
    obtain ⟨p,h⟩ := flat_zero_period_gauge L (extend2 H) (extend2 V) hL hC' hH hV
    refine ⟨fun x y => p x y,?_⟩
    intro x y
    simpa [extend2,succFin,x.isLt,y.isLt] using h x y x.isLt y.isLt
  · rintro ⟨p,h⟩
    have Q := gauge_zero_periods L (extend2 p) hL
    refine ⟨?_,?_,?_⟩
    · intro x y
      rw [(h x y).1,(h (succFin x) y).2,(h x (succFin y)).1,(h x y).2]
      abel
    · rw [← Q.1]
      unfold periodH partialSum
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_range.mp hx
      have E := (h ⟨x,hx'⟩ ⟨0,hL⟩).1
      simpa [gaugeH,extend2,succFin,hx',hL,succ_lt L x hx'] using E
    · rw [← Q.2]
      unfold periodV partialSum
      apply Finset.sum_congr rfl
      intro y hy
      have hy' := Finset.mem_range.mp hy
      have E := (h ⟨0,hL⟩ ⟨y,hy'⟩).2
      simpa [gaugeV,extend2,succFin,hy',hL,succ_lt L y hy'] using E
#print axioms finite_flat_zero_period_gauge
end WilsonTorus
