import BoseResumFixed
import BoseTotalCounting

open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1100000
local instance (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) : Decidable (validShuffle m n p) := Classical.propDecidable _

theorem mixed_history_partition (Q R : ℕ) (β U μ J : ℝ) (hβJ : 0≤β*J) :
    (∫⁻ x : BondHistory × BondHistory, ENNReal.ofReal
      (bondKernel Q β U μ J x.1 x.2 * bondKernel R β U μ J x.1 x.2)
      ∂(bondMeasure.prod bondMeasure)) =
    ∑' mn : ℕ × ℕ, ∑' _ : ValidPairShuffle mn.1 mn.2,
      physicalMoment Q R β U μ J (mn.1+mn.2) := by
  classical
  rw [pair_measure_expansion]
  simp_rw [sector_integral_chambers Q R β U μ J _ _ hβJ]
  change (∑' st : MarkShape × MarkShape, ∑' p, chamberContribution Q R β U μ J st.1 st.2 p) = _
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_sigma']
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro m
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  let D (a : Fin m → Bool) (b : Fin n → Bool) (p : Equiv.Perm (Fin (m+n))) :=
    chamberContribution Q R β U μ J ⟨m,a⟩ ⟨n,b⟩ p
  change (∑' a, ∑' b, ∑' p, D a b p) = _
  calc
    _ = ∑' p, ∑' ab : (Fin m → Bool) × (Fin n → Bool), D ab.1 ab.2 p := by
      simp only [ENNReal.tsum_prod']
      calc
        (∑' a, ∑' b, ∑' p, D a b p) = ∑' a, ∑' p, ∑' b, D a b p :=
          tsum_congr fun _ => ENNReal.tsum_comm
        _ = _ := ENNReal.tsum_comm
    _ = _ := by
      simp_rw [tsum_fintype (f := fun ab : (Fin m → Bool) × (Fin n → Bool) => D ab.1 ab.2 _)]
      simp_rw [D,sum_chamber_marks Q R β U μ J hβJ m n]
      exact tsum_subtype _ _ |>.symm

def splitEquiv (k : ℕ) : {mn : ℕ × ℕ // mn.1+mn.2=k} ≃ LengthSplits k :=
  { toFun := fun ⟨⟨m,n⟩,h⟩ => ⟨(⟨m,by omega⟩,⟨n,by omega⟩),h⟩
    invFun := fun ⟨⟨m,n⟩,h⟩ => ⟨(m.val,n.val),h⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by
      rintro ⟨⟨⟨m,hm⟩,⟨n,hn⟩⟩,h⟩
      rfl }

theorem regroup_shuffles (F : ℕ → ℝ≥0∞) :
    (∑' mn : ℕ × ℕ, ∑' _ : ValidPairShuffle mn.1 mn.2, F (mn.1+mn.2)) ≤
      ∑' k : ℕ, (2:ℝ≥0∞)^k * F k := by
  let e := Equiv.sigmaFiberEquiv (fun mn : ℕ × ℕ => mn.1+mn.2)
  rw [← e.tsum_eq,ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro k
  have re (mn : {mn : ℕ × ℕ // mn.1+mn.2=k}) :
      (∑' _ : ValidPairShuffle (e ⟨k,mn⟩).1 (e ⟨k,mn⟩).2, F ((e ⟨k,mn⟩).1+(e ⟨k,mn⟩).2)) =
      ∑' _ : ValidPairShuffle (splitEquiv k mn).val.1.val (splitEquiv k mn).val.2.val, F k := by
    change (∑' _ : ValidPairShuffle mn.val.1 mn.val.2, F (mn.val.1+mn.val.2)) = _
    rw [mn.property]
    rfl
  simp_rw [re]
  rw [← (splitEquiv k).symm.tsum_eq]
  rw [← ENNReal.tsum_sigma,tsum_fintype,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_right' (by exact_mod_cast fullShuffle_count_le k) _

end BoseTransfer
