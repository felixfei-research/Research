import BrownianSpanBoundary
import Mathlib.Algebra.Order.Floor.Ring
open Set Filter Topology MeasureTheory Finset
namespace BrownianSpan

abbrev CellIdx (n : ℕ) := Fin (2^n)
noncomputable def invScale (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
noncomputable def cellLeft {n : ℕ} (i : CellIdx n) : ℝ := (i:ℕ)*invScale n
noncomputable def cellRight {n : ℕ} (i : CellIdx n) : ℝ := ((i:ℕ)+1)*invScale n
noncomputable def cell {n : ℕ} (i : CellIdx n) : Set ℝ := Icc (cellLeft i) (cellRight i)

theorem invScale_pos (n : ℕ) : 0 < invScale n := by unfold invScale; positivity

theorem cell_right_unit {n : ℕ} (i : CellIdx n) : cellRight i ∈ timeUnit := by
  have hM : 0<(2:ℝ)^n := by positivity
  have hi : ((i:ℕ):ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine ⟨?_,?_⟩
  · unfold cellRight
    exact mul_nonneg (by positivity) (invScale_pos n).le
  · unfold cellRight invScale
    rw [← div_eq_mul_inv,div_le_one₀ hM]
    exact hi

noncomputable def endpoint {n : ℕ} (i : CellIdx n) : Lag := ⟨cellRight i,cell_right_unit i⟩

theorem dyad_cover (n : ℕ) {x : ℝ} (hx : x∈timeUnit) :
    ∃ i : CellIdx n, x∈cell i := by
  let N : ℕ := 2^n
  let k := ⌊(N:ℝ)*x⌋₊
  have hN : 0<(N:ℝ) := by dsimp [N]; positivity
  have hNk : k≤N := by
    have h := Nat.floor_le (show 0≤(N:ℝ)*x from mul_nonneg hN.le hx.1)
    apply (Nat.cast_le (α := ℝ)).mp
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hx.2 hN.le)
  by_cases hk : k<N
  · let i : CellIdx n := ⟨k,hk⟩
    have hf := Nat.floor_le (show 0≤(N:ℝ)*x from mul_nonneg hN.le hx.1)
    have hu := Nat.lt_floor_add_one ((N:ℝ)*x)
    change (k:ℝ) ≤ (N:ℝ)*x at hf
    change (N:ℝ)*x < (k:ℝ)+1 at hu
    refine ⟨i,?_⟩
    show (k:ℝ)*invScale n≤x ∧ x≤((k:ℝ)+1)*invScale n
    have hCast : (N:ℝ)=(2:ℝ)^n := by simp [N]
    rw [invScale,← hCast,← div_eq_mul_inv,← div_eq_mul_inv]
    exact ⟨(div_le_iff₀ hN).2 (by simpa [mul_comm] using hf),
      (le_div_iff₀ hN).2 (by simpa [mul_comm] using hu.le)⟩
  · have hkN : k=N := le_antisymm hNk (le_of_not_gt hk)
    have hNnat : 0<N := by exact_mod_cast hN
    let i : CellIdx n := ⟨N-1,Nat.sub_lt hNnat zero_lt_one⟩
    have hx1 : x=1 := by
      have hf := Nat.floor_le (show 0≤(N:ℝ)*x from mul_nonneg hN.le hx.1)
      change (k:ℝ)≤(N:ℝ)*x at hf
      rw [hkN] at hf
      refine le_antisymm hx.2 ?_
      by_contra! ht
      linarith [mul_lt_mul_of_pos_left ht hN]
    refine ⟨i,?_⟩
    rw [hx1]
    have hCast : (N:ℝ)=(2:ℝ)^n := by simp [N]
    have hpred : ((N-1:ℕ):ℝ)+1=(N:ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1≤N from hNnat)
    show (((N-1:ℕ):ℝ)*invScale n ≤ 1) ∧ 1≤(((N-1:ℕ):ℝ)+1)*invScale n
    simp only [invScale,← hCast,hpred,← div_eq_mul_inv,div_self hN.ne',div_le_one₀ hN]
    exact ⟨by linarith,le_rfl⟩

theorem cell_length {n : ℕ} (i : CellIdx n) : cellRight i-cellLeft i=invScale n := by
  unfold cellRight cellLeft
  ring

theorem cell_separation {n : ℕ} {i : CellIdx n} {x y : ℝ} (hx : x∈cell i) (hy : y∈cell i) :
    |x-y| ≤ invScale n := by
  rw [abs_le,← cell_length i]
  exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

noncomputable def endpointCandidates (W : ℝ→ℝ) (a ω : ℝ) (n : ℕ) : Finset (CellIdx n) := by
  classical
  exact univ.filter (fun i => a≤cellRight i ∧
    (|upperInc W (endpoint i)|≤2*ω ∨ |lowerInc W (endpoint i)|≤2*ω))

theorem boundary_dyad_candidates {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    (a ω : ℝ) (n : ℕ) (hmod : modulusAt W (invScale n) ω)
    {h : Lag} (hh : h∈frontier (spanSet W)) (ha : a≤(h:ℝ)) :
    ∃ i ∈ endpointCandidates W a ω n, (h:ℝ)∈cell i := by
  obtain ⟨i,hi⟩ := dyad_cover n h.property
  have hright : cellRight i ∈ cell i := ⟨by linarith [cell_length i,invScale_pos n],le_rfl⟩
  obtain ⟨hU,hL⟩ := lag_extrema_modulus hW hmod h (endpoint i) (cell_separation hright hi)
  refine ⟨i,?_ ,hi⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,ha.trans hi.2,?_⟩
  rcases boundary_extremum_zero hW hh with hU₀ | hL₀
  · exact Or.inl (by simpa [hU₀] using hU)
  · exact Or.inr (by simpa [hL₀] using hL)

end BrownianSpan
