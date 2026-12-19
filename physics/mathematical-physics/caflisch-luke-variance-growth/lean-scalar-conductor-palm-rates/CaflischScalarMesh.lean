import CaflischScalarPlateau
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
open Set Finset Filter MeasureTheory
open scoped BigOperators
namespace CaflischScalar

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def gridPoint {d : ℕ} (L : ℝ) (j : Lattice d) : Position d :=
  WithLp.toLp 2 (fun i => L*(j i:ℝ))

def coarseCells {d : ℕ} (m : ℕ) (k : Lattice d) : Finset (Lattice d) :=
  univ.image (fun j : Fin d → Fin m => fun i=> (m:ℤ)*k i+(j i:ℕ))

theorem coarse_card {d : ℕ} (m : ℕ) (k : Lattice d) : (coarseCells m k).card=m^d := by
  have hinj : Function.Injective (fun j : Fin d → Fin m => fun i=> (m:ℤ)*k i+(j i:ℕ)) := by
    intro x y h
    funext i
    have hh := congrFun h i
    apply Fin.ext
    exact_mod_cast (add_left_cancel hh)
  rw [coarseCells,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fun]
  simp

noncomputable def coarseAnchor {d : ℕ} (L : ℝ) (m : ℕ) (x : Position d) : Lattice d :=
  fun i=> ⌊x i/(L*m)⌋

theorem norm_le_sqrt_dim_mul {d : ℕ} (x : Position d) {B : ℝ} (hB : 0≤B)
    (h : ∀ i, |x i|≤B) : ‖x‖ ≤ Real.sqrt (d:ℝ)*B := by
  have hd : 0≤(d:ℝ) := by positivity
  have hsum : ‖x‖^2≤(d:ℝ)*B^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖x i‖^2 ≤ ∑ _i : Fin d,B^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = _ := by simp
  have hs : (Real.sqrt (d:ℝ)*B)^2=(d:ℝ)*B^2 := by rw [mul_pow,Real.sq_sqrt hd]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hs ▸ hsum)

theorem coarse_mesh_distance {d m : ℕ} {L : ℝ} (hL : 0<L) (hm : 0<m)
    (x : Position d) {j : Lattice d} (hj : j∈coarseCells m (coarseAnchor L m x)) :
    ‖gridPoint L j-x‖≤ Real.sqrt (d:ℝ)*(L*m) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hLm : 0<L*m := mul_pos hL hmR
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hj
  apply norm_le_sqrt_dim_mul _ hLm.le
  intro i
  have hlo := (le_div_iff₀ hLm).mp (Int.floor_le (x i/(L*m)))
  have hhi := (div_lt_iff₀ hLm).mp (Int.lt_floor_add_one (x i/(L*m)))
  have hu : 0≤((u i:ℕ):ℝ) := by positivity
  have hu' : ((u i:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast (u i).isLt.le
  have hh₁ := mul_nonneg hL.le hu
  have hh₂ := mul_le_mul_of_nonneg_left hu' hL.le
  change |L*(((m:ℤ)*(coarseAnchor L m x) i+(u i:ℕ):ℤ):ℝ)-x i|≤L*(m:ℝ)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  unfold coarseAnchor
  rw [abs_le]
  constructor <;> nlinarith only [hlo,hhi,hh₁,hh₂]

theorem coarse_ghost_inside_plateau {d m : ℕ} {L R : ℝ} (hL : 0<L) (hm : 0<m)
    (x z : Position d) {j : Lattice d} (hj : j∈coarseCells m (coarseAnchor L m x))
    (hGhost : ‖z-gridPoint L j‖≤1) (hr : Real.sqrt (d:ℝ)*(L*m)+1≤R) :
    ‖z-x‖≤R := by
  exact (show ‖z-x‖≤‖z-gridPoint L j‖+‖gridPoint L j-x‖ from by simpa [dist_eq_norm] using dist_triangle z (gridPoint L j) x).trans
    ((add_le_add hGhost (coarse_mesh_distance hL hm x hj)).trans (by linarith))

theorem coarse_anchor_bounded {d m : ℕ} {L : ℝ} {N : ℕ}
    (hL : 0<L) (hm : 0<m) (x : Position d)
    (hR : ‖x‖≤(N:ℝ)*(L*m)) (i : Fin d) :
    -(N:ℤ) ≤ coarseAnchor L m x i ∧ coarseAnchor L m x i≤(N:ℤ) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hLm : 0<L*m := mul_pos hL hmR
  have h := (PiLp.norm_apply_le x i).trans hR
  rw [Real.norm_eq_abs,abs_le] at h
  unfold coarseAnchor
  constructor
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ hLm).mpr
    push_cast
    linarith [h.1]
  · apply Int.floor_le_iff.mpr
    apply (div_lt_iff₀ hLm).mpr
    push_cast
    nlinarith only [h.2,hLm]

end CaflischScalar
