import CHKPlanarEnergy
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
open Set
open scoped ENNReal
namespace CHKClock

noncomputable def edgeH (u : ConeNode 2→ℝ) (x y : ℕ) := planarEdgeSquare u ((x,y),(x+1,y))
noncomputable def edgeV (u : ConeNode 2→ℝ) (x y : ℕ) := planarEdgeSquare u ((x,y),(x,y+1))
noncomputable def edgeD (u : ConeNode 2→ℝ) (x y : ℕ) := planarEdgeSquare u ((x,y+1),(x+1,y))

noncomputable def wedgeTriangleEnergy (u : ConeNode 2→ℝ) (x y : ℕ) (down : Bool) : ℝ≥0∞ :=
  let U a b := u (pairNode a b)
  ENNReal.ofReal <| if down then planarTriangleEnergy (U (x+1) (y+1)) (U x (y+1)) (U (x+1) y)
  else planarTriangleEnergy (U x y) (U (x+1) y) (U x (y+1))

theorem wedge_triangle_sum_formula (u : ConeNode 2→ℝ) (x y : ℕ) :
    ENNReal.ofReal (Real.sqrt 3) * (wedgeTriangleEnergy u x y false+wedgeTriangleEnergy u x y true) =
      (2:ℝ≥0∞)⁻¹ * ((edgeH u x y+edgeV u x y+edgeD u x y)+
        (edgeH u x (y+1)+edgeV u (x+1) y+edgeD u x y)) := by
  have hs : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have he (a b c : ℝ) : 0≤planarTriangleEnergy a b c := by unfold planarTriangleEnergy; positivity
  have hhalf : (2:ℝ≥0∞)⁻¹=ENNReal.ofReal ((2:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  unfold wedgeTriangleEnergy edgeH edgeV edgeD planarEdgeSquare pairAsNode
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [hhalf,← ENNReal.ofReal_add (he ..) (he ..),← ENNReal.ofReal_mul hs.le]
  simp only [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp_rw [planar_triangle_energy_eq]
  field_simp
  ring

theorem sum_nat_head_tail (f : ℕ→ℝ≥0∞) : f 0 + ∑' n, f (n+1) = ∑' n, f n := by
  simpa using (ENNReal.summable (f := fun n : ℕ => f (n+1))).sum_add_tsum_nat_add'

theorem planar_energy_in_directions (u : ConeNode 2→ℝ) :
    coneEnergy u = (∑' x,∑' y, edgeH u x y) +
       (∑' x,∑' y, edgeV u x y) + (∑' x,∑' y, edgeD u x y) := by
  rw [planar_cone_energy,ENNReal.tsum_prod']
  simp only [tsum_fintype,Fin.sum_univ_three]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_prod']
      rfl
    · rw [ENNReal.tsum_prod']
      rfl
  · rw [ENNReal.tsum_prod']
    rfl

theorem full_planar_energy_identity (u : ConeNode 2→ℝ) :
    coneEnergy u =
      ENNReal.ofReal (Real.sqrt 3)* (∑' x,∑' y,
        (wedgeTriangleEnergy u x y false+wedgeTriangleEnergy u x y true)) +
      (2:ℝ≥0∞)⁻¹*((∑' x,edgeH u x 0)+(∑' y,edgeV u 0 y)) := by
  let H := ∑' x,∑' y,edgeH u x y
  let V := ∑' x,∑' y,edgeV u x y
  let D := ∑' x,∑' y,edgeD u x y
  let H' := ∑' x,∑' y,edgeH u x (y+1)
  let V' := ∑' x,∑' y,edgeV u (x+1) y
  let BH := ∑' x,edgeH u x 0
  let BV := ∑' y,edgeV u 0 y
  have hH : H=BH+H' := by
    dsimp only [H,BH,H']
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun x => (sum_nat_head_tail (edgeH u x)).symm
  have hV : V=BV+V' := by
    dsimp only [V,BV,V']
    exact (sum_nat_head_tail (fun x => ∑' y,edgeV u x y)).symm
  rw [planar_energy_in_directions]
  change H+V+D = _ + (2:ℝ≥0∞)⁻¹*(BH+BV)
  simp_rw [← ENNReal.tsum_mul_left, wedge_triangle_sum_formula, ENNReal.tsum_mul_left,ENNReal.tsum_add]
  change H+V+D = (2:ℝ≥0∞)⁻¹*((H+V+D)+(H'+V'+D))+(2:ℝ≥0∞)⁻¹*(BH+BV)
  rw [← mul_add, show (H+V+D+(H'+V'+D)+(BH+BV))=2*(H+V+D) by rw [two_mul,hH,hV]; abel,
    ← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
end CHKClock
