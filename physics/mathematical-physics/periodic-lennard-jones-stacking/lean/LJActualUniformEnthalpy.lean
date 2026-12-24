import LJActualPeriodDefectAccounting
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

noncomputable section
open scoped BigOperators

namespace LJStacking

/-- Squared horizontal distance for the exact triangular lattice and the registry shift e/3. -/
def lateral (e : Bool) (z : ℤ × ℤ) : ℝ :=
  let off : ℝ := if e then 1/3 else 0
  let x : ℝ := (z.1 : ℝ) + off
  let y : ℝ := (z.2 : ℝ) + off
  x^2+x*y+y^2

/-- Literal lattice Q_{p,e} at dimensionless physical plane separation z. -/
def planeQ (p : ℕ) (e : Bool) (a z : ℝ) : ℝ :=
  ∑' w : ℤ × ℤ, ((a^2*lateral e w + z^2)^p)⁻¹

def planePhi (a z : ℝ) (e : Bool) : ℝ := planeQ 6 e a z - 2 * planeQ 3 e a z

def relativePhi (a z : ℝ) (e : Bool) : ℝ := planePhi a (a*z) e

def contrast (a z : ℝ) : ℝ := relativePhi a z false - relativePhi a z true

def ljSquared (q : ℝ) : ℝ := (q^6)⁻¹ - 2*(q^3)⁻¹

def inPlane (a : ℝ) : ℝ :=
  (∑' w : {z : ℤ × ℤ // z ≠ (0,0)}, ljSquared (a^2*lateral false w.1)) / 2

def pressureLoad (pressure a : ℝ) : ℝ := pressure * Real.sqrt (3/2) * a^2

def uniformBase (pressure a γ : ℝ) : ℝ := inPlane a + pressureLoad pressure a * (a*γ)

/-- Positive lag m is indexed by n=m-1. Registry dependence is exactly the same-registry contrast. -/
def coherentLayer (a γ : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  relativePhi a (((n+1 : ℕ) : ℝ)*γ) true + contrast a (((n+1 : ℕ) : ℝ)*γ) * w (n+1)

def coherentEnergy (pressure a γ : ℝ) (w : ℕ → ℝ) : ℝ :=
  uniformBase pressure a γ + ∑' n, coherentLayer a γ w n

section Literal
variable {N : ℕ} [NeZero N]

def upwardLiteral (a γ : ℝ) (s : Registry N) (i : ZMod N) (n : ℕ) : ℝ :=
  relativePhi a (((n+1 : ℕ) : ℝ)*γ) (decide (s i ≠ s (shift i (n+1))))

/-- Original enthalpy at uniform relative gaps gamma: each upward pair counted once,
the in-plane term has one half, and the volume factor is kept in pressureLoad. -/
def uniformOriginalH (pressure a γ : ℝ) (s : Registry N) : ℝ :=
  uniformBase pressure a γ + (∑ i, ∑' n, upwardLiteral a γ s i n) / (N : ℝ)

theorem q_one (s : Registry N) (hs : Admissible s) : q s 1 = 0 := by
  unfold q equalityTotal
  have h (i : ZMod N) : equalLag s i 1 = 0 := by simp [equalLag, hs i]
  simp [h]

theorem upwardLiteral_affine (a γ : ℝ) (s : Registry N) (i : ZMod N) (n : ℕ) :
    upwardLiteral a γ s i n =
      relativePhi a (((n+1 : ℕ) : ℝ)*γ) true +
        contrast a (((n+1 : ℕ) : ℝ)*γ) * equalLag s i (n+1) := by
  by_cases h : s i = s (shift i (n+1))
  · simp [upwardLiteral, equalLag, contrast, h] <;> ring
  · simp [upwardLiteral, equalLag, h]

theorem upwardLiteral_mean_eq (a γ : ℝ) (s : Registry N) (n : ℕ) :
    (∑ i, upwardLiteral a γ s i n) / (N : ℝ) = coherentLayer a γ (q s) n := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp only [upwardLiteral_affine, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  unfold coherentLayer q equalityTotal
  field_simp [hN] <;> ring

/-- Exact finite Fubini against the infinite upward sum, under the stated actual
summability of the physical plane series. -/
theorem uniformOriginalH_eq (pressure a γ : ℝ) (s : Registry N)
    (hS : ∀ i, Summable (upwardLiteral a γ s i)) :
    uniformOriginalH pressure a γ s = coherentEnergy pressure a γ (q s) := by
  unfold uniformOriginalH coherentEnergy
  congr 1
  have hSum : (∑' n, ∑ i, upwardLiteral a γ s i n) =
      ∑ i, ∑' n, upwardLiteral a γ s i n :=
    Summable.tsum_finsetSum (fun i _ => hS i)
  rw [← hSum, ← tsum_div_const]
  exact tsum_congr (upwardLiteral_mean_eq a γ s)

end Literal
end LJStacking
