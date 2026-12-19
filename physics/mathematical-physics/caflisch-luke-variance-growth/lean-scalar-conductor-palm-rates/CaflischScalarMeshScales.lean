import CaflischScalarShellGeometry
open Set Finset Filter
open scoped BigOperators
namespace CaflischScalar

noncomputable def cellScale (d : ℕ) (L δ : ℝ) : ℝ := δ/(2*L*Real.sqrt (d:ℝ))
noncomputable def cellWidth (d : ℕ) (L δ R : ℝ) : ℕ := ⌊cellScale d L δ*R⌋₊
noncomputable def shellCeiling (L R : ℝ) : ℕ := ⌈4*R/L⌉₊
noncomputable def meshCeiling (d : ℕ) (L δ : ℝ) : ℕ := ⌈8/(cellScale d L δ*L)⌉₊

theorem shell_mesh_quantities {d : ℕ} (hd : 0<d) {L δ R : ℝ} (hL : 0<L) (hδ : 0<δ)
    (hR : 8≤R) (hδR : 2≤δ*R) (hScR : 2≤cellScale d L δ*R) :
    let m := cellWidth d L δ R
    let N := shellCeiling L R
    let M := meshCeiling d L δ
    0<m ∧ 4*R≤(N:ℝ)*L ∧ 4*R≤(M:ℝ)*(L*m) ∧
      Real.sqrt (d:ℝ)*(L*m)+1≤δ*R ∧
      ((cellScale d L δ/2)*R)^d≤(m:ℝ)^d ∧
      ((physicalShell d N L R).card:ℝ)≤(8/L+3)^d*R^d := by
  dsimp only
  let m := cellWidth d L δ R
  let N := shellCeiling L R
  let M := meshCeiling d L δ
  let c := cellScale d L δ
  have hR0 : 0<R := by linarith
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hroot : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hdR
  have hc : 0<c := by unfold c cellScale; positivity
  have hmL : c*R/2 ≤ (m:ℝ) := by
    have h := Nat.lt_floor_add_one (c*R)
    change c*R<(↑m:ℝ)+1 at h
    change 2≤c*R at hScR
    linarith
  have hmU : (m:ℝ)≤c*R := Nat.floor_le (by positivity)
  have hm : 0<m := by exact_mod_cast (show 0<(m:ℝ) from (by positivity : 0<c*R/2).trans_le hmL)
  have hN : 4*R≤(N:ℝ)*L := (div_le_iff₀ hL).mp (Nat.le_ceil (4*R/L))
  have hNu : (N:ℝ)≤4*R/L+1 := (Nat.ceil_lt_add_one (show 0≤4*R/L by positivity)).le
  have hM : 8≤(M:ℝ)*(c*L) := (div_le_iff₀ (mul_pos hc hL)).mp (Nat.le_ceil (8/(c*L)))
  have hM4 : 4*R≤(M:ℝ)*(L*m) := by
    have h₁ := mul_le_mul_of_nonneg_right hM (show 0≤R/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hmL (show 0≤(M:ℝ)*L by positivity)
    nlinarith only [h₁,h₂]
  have hLower : ((c/2)*R)^d≤(m:ℝ)^d := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hmL]
  have hcd : Real.sqrt (d:ℝ)*L*c = δ/2 := by
    unfold c cellScale
    field_simp [hL.ne',hroot.ne']
  have hSpace := mul_le_mul_of_nonneg_left hmU (show 0≤Real.sqrt (d:ℝ)*L by positivity)
  have hb : Real.sqrt (d:ℝ)*(L*m)+1≤δ*R := by
    have he : Real.sqrt (d:ℝ)*L*(c*R)=δ*R/2 := by rw [←mul_assoc,hcd]; ring
    rw [he] at hSpace
    nlinarith only [hSpace,hδR]
  have hC : ((physicalShell d N L R).card:ℝ)≤((2:ℝ)*N+1)^d := by
    exact_mod_cast physical_shell_card_bound d N L R
  have hB : (2:ℝ)*N+1≤(8/L+3)*R := by
    have hh : R/L≥0 := by positivity
    have hu : R/L≥1/L := div_le_div_of_nonneg_right (show 1≤R by linarith) hL.le
    rw [add_mul,show 8/L*R=2*(4*R/L) by ring]
    linarith
  refine ⟨hm,hN,hM4,hb,hLower,hC.trans ?_⟩
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hB _

end CaflischScalar
