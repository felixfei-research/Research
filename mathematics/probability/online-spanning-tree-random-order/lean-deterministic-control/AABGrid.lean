import AABRational
import AABAverage
import Mathlib.MeasureTheory.Function.Floor
open Set Finset MeasureTheory
noncomputable section
namespace OnlineTreeControl

abbrev Grid (K N Q : ℕ) := Fin N → (Fin K × Fin K ⊕ Fin K) → Fin (Q+1)

def ratGridControl {K N Q : ℕ} (M : ℚ) (w : Grid K N Q) (j : ℕ) : RatRates K :=
  fun i => if hj : j < N then M * (w ⟨j,hj⟩ i).val / Q else 0

def realGridControl {K N Q : ℕ} (M : ℝ) (w : Grid K N Q) (j : ℕ) : Rates K :=
  fun i => if hj : j < N then M * (w ⟨j,hj⟩ i).val / Q else 0

theorem realGridControl_bounds {K N Q : ℕ} (M : ℝ) (hM : 0 ≤ M) (hQ : 0 < Q)
    (w : Grid K N Q) (j : ℕ) : realGridControl M w j ∈ Icc 0 (fun _=>M) := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  constructor
  · intro i
    unfold realGridControl
    split <;> positivity
  · intro i
    unfold realGridControl
    split
    · rename_i hj
      apply (div_le_iff₀ hQ').2
      apply mul_le_mul_of_nonneg_left _ hM
      exact_mod_cast (show (w ⟨j,hj⟩ i).val ≤ Q by have := (w ⟨j,hj⟩ i).isLt; omega)
    · exact hM

theorem realGridControl_cast {K N Q : ℕ} (M : ℚ) (w : Grid K N Q) :
    (fun j i => (ratGridControl M w j i:ℝ)) = realGridControl M w := by
  funext j i
  unfold ratGridControl realGridControl
  split <;> push_cast <;> rfl

def floorGrid {K N Q : ℕ} (M : ℝ) (hM : 0 < M) (v : ℕ → Rates K)
    (hv : ∀ j, v j ∈ Icc 0 (fun _ => M)) : Grid K N Q :=
  fun j i => ⟨⌊v j i/M*(Q:ℝ)⌋₊, by
    have ht : 0 ≤ v j i / M * (Q:ℝ) :=
      mul_nonneg (div_nonneg ((hv j).1 i) hM.le) (Nat.cast_nonneg _)
    have hle : v j i / M * (Q:ℝ) ≤ Q := by
      simpa using mul_le_mul_of_nonneg_right ((div_le_one hM).2 ((hv j).2 i)) (Nat.cast_nonneg Q)
    have hh := (Nat.floor_le ht).trans hle
    exact (Nat.cast_le.mp hh).trans_lt (Nat.lt_succ_self _)⟩

theorem floorGrid_approx {K N Q : ℕ} (M : ℝ) (hM : 0 < M) (hQ : 0 < Q)
    (v : ℕ → Rates K) (hv : ∀ j, v j ∈ Icc 0 (fun _ => M))
    (j : ℕ) (hj : j < N) :
    ‖v j-realGridControl M (floorGrid (N:=N) (Q:=Q) M hM v hv) j‖ ≤ M/Q := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let x := v j i/M*(Q:ℝ)
  have hx : 0 ≤ x := mul_nonneg (div_nonneg ((hv j).1 i) hM.le) hQ'.le
  have hfloor := Nat.floor_le hx
  have hs := Nat.lt_floor_add_one x
  have he : realGridControl M (floorGrid (N:=N) (Q:=Q) M hM v hv) j i =
      M * (⌊x⌋₊:ℝ) / Q := by simp [realGridControl, floorGrid, hj, x]
  change |v j i-realGridControl M (floorGrid (N:=N) (Q:=Q) M hM v hv) j i| ≤ _
  rw [he, abs_le]
  have hvx : v j i = M*x/(Q:ℝ) := by unfold x; field_simp
  rw [hvx]
  constructor <;> field_simp [hQ'.ne'] <;>
    nlinarith [mul_le_mul_of_nonneg_left hfloor hM.le, mul_le_mul_of_nonneg_left hs.le hM.le]

def stepControl {K : ℕ} (dt : ℝ) (v : ℕ → Rates K) (t : ℝ) : Rates K := v ⌊t/dt⌋₊

theorem stepControl_admissible {K : ℕ} {M dt : ℝ} {v : ℕ → Rates K}
    (hv : ∀ j, v j ∈ Icc 0 (fun _=>M)) : isControl M (stepControl dt v) := by
  refine ⟨(Measurable.of_discrete : Measurable v).comp ?_,fun t => hv _⟩
  exact (measurable_id.div_const dt).nat_floor

theorem stepControl_open_cell {K : ℕ} {dt : ℝ} {v : ℕ → Rates K} (hdt : 0 < dt)
    {j : ℕ} {t : ℝ} (ht : t ∈ Ioo ((j:ℝ)*dt) (((j:ℝ)+1)*dt)) :
    stepControl dt v t = v j := by
  unfold stepControl
  congr 1
  have hp : 0 ≤ t/dt := div_nonneg ((mul_nonneg (Nat.cast_nonneg j) hdt.le).trans ht.1.le) hdt.le
  rw [Nat.floor_eq_iff hp]
  exact ⟨(le_div_iff₀ hdt).2 ht.1.le,(div_lt_iff₀ hdt).2 ht.2⟩

#print axioms floorGrid_approx
#print axioms stepControl_open_cell
end OnlineTreeControl
