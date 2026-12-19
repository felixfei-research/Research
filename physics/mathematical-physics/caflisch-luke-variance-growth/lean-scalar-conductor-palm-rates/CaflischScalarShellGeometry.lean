import CaflischScalarMesh
open Set Finset
open scoped BigOperators
namespace CaflischScalar

def latticeCube (d N : ℕ) : Finset (Lattice d) :=
  univ.image (fun j : Fin d → Fin (2*N+1) => fun i=> ((j i:ℕ):ℤ)-(N:ℤ))

theorem latticeCube_card (d N : ℕ) : (latticeCube d N).card=(2*N+1)^d := by
  have hi : Function.Injective
      (fun j : Fin d → Fin (2*N+1) => fun i=> ((j i:ℕ):ℤ)-(N:ℤ)) := by
    intro u v h
    funext i
    have h' := congrFun h i
    change ((u i:ℕ):ℤ)-(N:ℤ)=((v i:ℕ):ℤ)-(N:ℤ) at h'
    apply Fin.ext
    have hh : ((u i:ℕ):ℤ)=((v i:ℕ):ℤ) := by omega
    exact_mod_cast hh
  rw [latticeCube,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fun]
  simp

theorem latticeCube_mem {d N : ℕ} (j : Lattice d)
    (h : ∀ i, -(N:ℤ)≤j i ∧ j i≤(N:ℤ)) :
    j∈latticeCube d N := by
  classical
  let u (i : Fin d) : Fin (2*N+1) := ⟨(j i+(N:ℤ)).toNat,by
    have hh : 0≤j i+(N:ℤ) := by linarith [(h i).1]
    have hk := Int.toNat_of_nonneg hh
    have hle : ((j i+(N:ℤ)).toNat:ℤ) ≤ 2*(N:ℤ) := by linarith [(h i).2]
    have h' : (j i+(N:ℤ)).toNat≤2*N := by exact_mod_cast hle
    omega⟩
  refine Finset.mem_image.mpr ⟨u,mem_univ _,?_⟩
  funext i
  dsimp [u]
  have hh : 0≤j i+(N:ℤ) := by linarith [(h i).1]
  rw [Int.toNat_of_nonneg hh]
  ring

theorem physical_shell_inside_grid_cube {d N : ℕ} {L R : ℝ} (hL : 0<L)
    (hN : 4*R≤(N:ℝ)*L) {j : Lattice d} (hj : ‖gridPoint L j‖≤4*R) :
    j∈latticeCube d N := by
  apply latticeCube_mem
  intro i
  have hcoord := (PiLp.norm_apply_le (gridPoint L j) i).trans (hj.trans hN)
  change ‖L*(j i:ℝ)‖≤(N:ℝ)*L at hcoord
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hL,mul_comm L] at hcoord
  have hh : |(j i:ℝ)|≤(N:ℝ) := le_of_mul_le_mul_right hcoord hL
  exact ⟨by exact_mod_cast (abs_le.mp hh).1,by exact_mod_cast (abs_le.mp hh).2⟩

noncomputable def physicalShell (d N : ℕ) (L R : ℝ) : Finset (Lattice d) :=
  (latticeCube d N).filter fun j=>R/4≤‖gridPoint L j‖ ∧ ‖gridPoint L j‖≤4*R

theorem physical_shell_card_bound (d N : ℕ) (L R : ℝ) :
    (physicalShell d N L R).card≤(2*N+1)^d :=
  (Finset.card_filter_le _ _).trans_eq (latticeCube_card d N)

theorem physical_shells_disjoint {d N N' : ℕ} {L R R' : ℝ}
    (hR : 4*R<R'/4) : Disjoint (physicalShell d N L R) (physicalShell d N' L R') := by
  apply Finset.disjoint_left.mpr
  intro j h h'
  have hu := (Finset.mem_filter.mp h).2.2
  have hl := (Finset.mem_filter.mp h').2.1
  linarith

/-- Coarse cubes really are inside the broadened integer shell and every
ghost-source point stays inside the same random Green plateau ball. -/
theorem chosen_mesh_is_physical {d m N M : ℕ} {L R δ : ℝ}
    (hL : 0<L) (hm : 0<m) (hR : 8≤R) (hδ : δ≤1/8)
    (hN : 4*R≤(N:ℝ)*L) (hM : 4*R≤(M:ℝ)*(L*m))
    (hScale : Real.sqrt (d:ℝ)*(L*m)+1≤δ*R)
    (x obs : Position d) (hObs : ‖obs‖≤1)
    (hRadial : R≤‖x-obs‖ ∧ ‖x-obs‖≤2*R)
    (ghost : Lattice d→Position d) (hGhost : ∀ j, ‖ghost j-gridPoint L j‖≤1) :
    ∃ k∈latticeCube d M, coarseCells m k ⊆ physicalShell d N L R ∧
      ∀ j∈coarseCells m k, ‖ghost j-x‖≤δ*R := by
  let k := coarseAnchor L m x
  have ht : ‖x‖≤2*R+1 := by
    calc
      ‖x‖ = ‖(x-obs)+obs‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hRadial.2 hObs)
  have hlow : R-1≤‖x‖ := by
    have h := hRadial.1.trans (norm_sub_le x obs)
    linarith
  have hδR := mul_le_mul_of_nonneg_right hδ (show 0≤R by linarith)
  refine ⟨k,latticeCube_mem k (coarse_anchor_bounded hL hm x (by linarith)),?_,?_⟩
  · intro j hj
    have hD := coarse_mesh_distance hL hm x hj
    have hp : ‖gridPoint L j‖≤4*R := by
      have hs : ‖gridPoint L j‖≤‖gridPoint L j-x‖+‖x‖ := by
        rw [←sub_add_cancel (gridPoint L j) x] at ⊢
        simpa only [sub_add_cancel] using (norm_add_le (gridPoint L j-x) x)
      linarith
    have hp' : R/4≤‖gridPoint L j‖ := by
      have hs : ‖x‖≤‖gridPoint L j-x‖+‖gridPoint L j‖ := by
        have h := norm_add_le (x-gridPoint L j) (gridPoint L j)
        simpa [norm_sub_rev x (gridPoint L j)] using h
      linarith
    exact Finset.mem_filter.mpr ⟨physical_shell_inside_grid_cube hL hN hp,hp',hp⟩
  · intro j hj
    exact coarse_ghost_inside_plateau hL hm x _ hj (hGhost j) hScale

end CaflischScalar
