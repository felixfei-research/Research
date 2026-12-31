import FA1FFlatConditionedBinding
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem namedFlatBlockGap_proved {q : ℝ} (hq : 0<q) (hQ : q<1) : NamedFlatBlockGap q := by
  obtain ⟨C,hC,HC⟩ := pinned_right_uniform_gap hq hQ
  let m := pinMinWeight q
  have hm : 0<m := pinMinWeight_pos hq hQ
  refine ⟨q*m/(8*C),div_pos (mul_pos hq hm) (by positivity),?_⟩
  intro w hw f
  cases w with
  | zero => omega
  | succ k =>
    let Z := flatNormalizer q (k+1)
    let V := finVar (flatWeight q (k+1)) f
    let D := gatedDirichlet q flatNonempty flatEnabled f
    let B := weightedMean (productWeight (spinWeight q) k) (fun z=>f (Fin.cons true z))
    let R := flatTotalRaw q f
    have hZ : 0<Z := flatNormalizer_pos hq hQ (Nat.succ_pos k)
    have H1 : Z*V≤flatCenteredRaw q f B := flat_conditioned_variance_raw hq hQ (Nat.succ_pos k) f B
    have H2 := flat_pivot_variance_raw hq.le hQ.le f
    change flatCenteredRaw q f B≤2*weightedVariance (productWeight (spinWeight q) k)
      (fun z=>f (Fin.cons true z))+2*flatCrossRaw q f at H2
    have H3 := flat_pivot_true_energy_bound hq hQ hC.le HC f
    have H4 := flat_cross_energy_bound hq hQ hC.le HC f
    have H12 := mul_le_mul_of_nonneg_left (H1.trans H2) hq.le
    have HB : q*(Z*V)≤4*C*R := by
      dsimp [R];linarith only [H12,H3,H4]
    have HE : m*R≤2*Z*D := flat_raw_edge_dirichlet hq hQ (Nat.succ_pos k) f
    have HB' := mul_le_mul_of_nonneg_left HB hm.le
    have HE' := mul_le_mul_of_nonneg_left HE (show 0≤4*C by positivity)
    have P : Z*(q*m*V)≤Z*(8*C*D) := by nlinarith only [HB',HE']
    have Q := (mul_le_mul_left hZ).mp P
    change q*m/(8*C)*V≤D
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (show 0<8*C by positivity)).mpr (by convert Q using 1 <;> ring)

#print axioms namedFlatBlockGap_proved
end FA1FLine
