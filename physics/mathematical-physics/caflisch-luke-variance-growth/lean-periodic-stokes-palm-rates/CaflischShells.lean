import CaflischCone
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
open Finset
open scoped BigOperators
namespace CaflischStokes

abbrev Shells (m : ℕ) := Σ l : Fin m, (Fin 4 → Fin (2^(l:ℕ)))

def shellPoint {m : ℕ} (j : Fin 4) (x : Shells m) : Fin 4 → ℤ :=
  coneCube j (2^(x.1:ℕ)) x.2

theorem shellPoint_injective {m : ℕ} (j : Fin 4) {e : Fin 4 → ℝ}
    (he : ∑ i, (e i)^2 = 1) (hj : |e j| ≤ 1/2) :
    Function.Injective (shellPoint (m := m) j) := by
  rintro ⟨l,x⟩ ⟨v,y⟩ h
  have hx := four_dimensional_cone_cube he hj (2^(l:ℕ)) x
  have hy := four_dimensional_cone_cube he hj (2^(v:ℕ)) y
  have hlen := congrArg length h
  change length (coneCube j (2^(l:ℕ)) x) = length (coneCube j (2^(v:ℕ)) y) at hlen
  have hbase : ∀ {p q : ℕ}, p < q → (2:ℝ)^p*2 ≤ (2:ℝ)^q := by
    intro p q hp
    rw [← pow_succ]
    exact pow_right_mono₀ (by norm_num) hp
  have hv : l = v := by
    apply Fin.ext
    change (l:ℕ) = v
    rcases lt_trichotomy (l:ℕ) (v:ℕ) with hh | hh | hh
    · have hq := hbase hh
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hx hy
      have hn : 0 < (2:ℝ)^(l:ℕ) := by positivity
      nlinarith [hx.2.1,hy.1]
    · exact hh
    · have hq := hbase hh
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hx hy
      have hn : 0 < (2:ℝ)^(v:ℕ) := by positivity
      nlinarith [hx.1,hy.2.1]
  cases hv
  have hcomp : x = y := cone_cube_embed j _ h
  subst y
  rfl

theorem shell_point_distinct_negative {m : ℕ} (j : Fin 4) (x y : Shells m) :
    shellPoint j x ≠ fun i => -shellPoint j y i := by
  intro h
  have hx := congrFun h j
  have hxp : 0 < (2:ℤ)^(x.1:ℕ) := by positivity
  have hyp : 0 < (2:ℤ)^(y.1:ℕ) := by positivity
  simp [shellPoint,coneCube] at hx
  have hx' : 0 ≤ ((x.2 j : ℕ):ℤ) := by positivity
  have hy' : 0 ≤ ((y.2 j : ℕ):ℤ) := by positivity
  nlinarith

theorem shellPoint_sum {m : ℕ} (j : Fin 4) {e : Fin 4 → ℝ}
    (he : ∑ i, (e i)^2 = 1) (hj : |e j| ≤ 1/2) :
    (m:ℝ)/36^4 ≤ ∑ x : Shells m, (length (shellPoint j x)^4)⁻¹ := by
  rw [Fintype.sum_sigma]
  have hlo (l : Fin m) :
      ( (36:ℝ)^4)⁻¹ ≤ ∑ a : Fin 4 → Fin (2^(l:ℕ)), (length (shellPoint j ⟨l,a⟩)^4)⁻¹ := by
    let N := 2^(l:ℕ)
    have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
    have hp (a : Fin 4 → Fin N) :
        (((36:ℝ)*N)^4)⁻¹ ≤ (length (shellPoint j ⟨l,a⟩)^4)⁻¹ := by
      obtain ⟨h₁,h₂,_⟩ := four_dimensional_cone_cube he hj N a
      have hs : 0 < length (shellPoint j ⟨l,a⟩) :=
        lt_of_lt_of_le (by positivity : 0 < (32:ℝ)*N) h₁
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hs 4) (pow_le_pow_left₀ hs.le h₂ 4)
    calc
      _ = ∑ _ : Fin 4 → Fin N, (((36:ℝ)*N)^4)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
        norm_num [Fintype.card_fun,Fintype.card_fin]
        rw [mul_pow]
        field_simp [hN.ne']
        norm_num
      _ ≤ _ := sum_le_sum fun a _ => hp a
  calc
    _ = ∑ _ : Fin m, ( (36:ℝ)^4)⁻¹ := by simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun l _ => hlo l
end CaflischStokes
