import LiebActualFiniteSpinFibre

/-! Exact physical spin-channel tube cut and orthogonal scalar filler sewing.
Each identity is about the full finite spin Hilbert fibre, not a formal
partition of auxiliary coefficient symbols. -/
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap WithLp
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff
namespace LiebFiniteSpinSewing
variable {N s d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
local notation "V" => ActualSpinFibre N s K
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualSpinTubeRetained (θ : ℝ) (v : V) : V :=
  v-(1-Real.sin θ) • actualSpinAllOneProjection v

def actualSpinTubeRemoved (θ : ℝ) (v : V) : V :=
  Real.cos θ • actualSpinAllOneProjection v

theorem actual_spin_tube_retained_apply (θ : ℝ) (v : V) (a : ActualSpinString N s) :
    actualSpinTubeRetained θ v a=if a=actualAllOneSpin N s then Real.sin θ • v a else v a := by
  classical
  unfold actualSpinTubeRetained
  rw [PiLp.sub_apply,PiLp.smul_apply,actual_spin_projection_apply]
  split_ifs with h
  · rw [sub_smul,one_smul,sub_sub_cancel]
  · rw [smul_zero,sub_zero]

theorem actual_spin_tube_removed_apply (θ : ℝ) (v : V) (a : ActualSpinString N s) :
    actualSpinTubeRemoved θ v a=if a=actualAllOneSpin N s then Real.cos θ • v a else 0 := by
  classical
  unfold actualSpinTubeRemoved
  rw [PiLp.smul_apply,actual_spin_projection_apply]
  split_ifs <;> simp

theorem actual_spin_tube_exact_partition (θ : ℝ) (v : V) :
    ‖actualSpinTubeRetained θ v‖^2+‖actualSpinTubeRemoved θ v‖^2=‖v‖^2 := by
  classical
  simp only [PiLp.norm_sq_eq_of_L2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_spin_tube_retained_apply,actual_spin_tube_removed_apply]
  split_ifs with h
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,←add_mul,Real.sin_sq_add_cos_sq,one_mul]
  · simp

theorem actual_spin_tube_retained_allone_zero (θ : ℝ) (hθ : θ=0) (v : V) :
    actualSpinTubeRetained θ v (actualAllOneSpin N s)=0 := by
  rw [actual_spin_tube_retained_apply,if_pos rfl,hθ,Real.sin_zero,zero_smul]

theorem actual_spin_sewing_no_interference (v : V) (u : K) (hu : ‖u‖=1)
    (f : ℝ) (h : v (actualAllOneSpin N s)=0 ∨ f=0) :
    ‖v+actualSpinFillerInjection u f‖^2=‖v‖^2+f^2 := by
  rcases h with h|rfl
  · have hi : inner ℝ v (actualSpinFillerInjection u f)=0 := by
      rw [PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro a _
      change inner ℝ (v a) (actualSpinSingle (actualAllOneSpin N s) (f • u) a)=0
      rw [actual_spin_single_apply]
      split_ifs with ha
      · rw [ha,h,inner_zero_left]
      · rw [inner_zero_right]
    rw [norm_add_sq_real,hi,actual_spin_filler_norm u hu,sq_abs]
    ring
  · simp

theorem actual_spin_tube_sewn_pointwise (θ : X→ℝ) (v : X→V) (u : K) (hu : ‖u‖=1)
    (F : X→ℝ) (ell : ℝ) (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→θ x=0)
    (hF : ∀ x,ell<actualPhysicalConfigRadius x→F x=0) (x : X) :
    ‖actualSpinTubeRetained (θ x) (v x)+actualSpinFillerInjection u (F x)‖^2=
      ‖actualSpinTubeRetained (θ x) (v x)‖^2+(F x)^2 := by
  apply actual_spin_sewing_no_interference _ u hu
  by_cases hx : actualPhysicalConfigRadius x≤ell
  · exact Or.inl (actual_spin_tube_retained_allone_zero _ (hTube x hx) _)
  · exact Or.inr (hF x (lt_of_not_ge hx))

theorem actual_spin_embedded_filler_smooth_Dirichlet [CompleteSpace K]
    (Ω : Set (Fin (d+1)→ℝ)) (hΩ : IsOpen Ω) (A : ActualPhysicalRootApprox d)
    (hA : ActualRootDirichletSupported Ω A) (ell : ℝ) (hℓ : 0<ell) (u : K) :
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (fun x=>actualSpinFillerInjection (N:=N) (s:=s) u (actualCanonicalLatticeFiller N A ell hℓ x))
      (fun i x=>actualSpinFillerInjection (N:=N) (s:=s) u (actualCanonicalLatticeFillerJet N A ell hℓ i x)) :=
  actual_smooth_Dirichlet_map_CLM _ _ _ _ (actual_canonical_filler_smooth_Dirichlet_graph Ω hΩ A hA ell hℓ)

theorem actual_spin_embedded_filler_alternates
    (A : ActualPhysicalRootApprox d) (ell : ℝ) (hℓ : 0<ell) (u : K)
    (σ : Equiv.Perm (Fin (N+1))) (x : X) (a : ActualSpinString N s) :
    actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ (fun i=>x (σ i))) (fun i=>a (σ i))=
      actualRealPermutationSign σ • actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x) a := by
  obtain ⟨C,hC,h⟩ := actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  have hAlt := (h A ell hℓ).2.2.2.2.1 σ x
  rw [hAlt]
  change actualSpinSingle (actualAllOneSpin N s) ((actualRealPermutationSign σ*actualCanonicalLatticeFiller N A ell hℓ x) • u) _=
    actualRealPermutationSign σ • actualSpinSingle (actualAllOneSpin N s) (actualCanonicalLatticeFiller N A ell hℓ x • u) a
  rw [actual_spin_single_apply,actual_spin_single_apply]
  have he : (fun j=>a (σ j))=actualAllOneSpin N s ↔ a=actualAllOneSpin N s := by
    constructor
    · intro h'
      funext i
      have hj := congrFun h' (σ.symm i)
      simpa [actualAllOneSpin] using hj
    · rintro rfl; rfl
  by_cases ha : a=actualAllOneSpin N s
  · rw [if_pos ha,if_pos (he.mpr ha),mul_smul]
  · rw [if_neg ha,if_neg (fun h'=>ha (he.mp h')),smul_zero]

#print axioms actual_spin_tube_retained_apply
#print axioms actual_spin_tube_removed_apply
#print axioms actual_spin_tube_exact_partition
#print axioms actual_spin_tube_retained_allone_zero
#print axioms actual_spin_sewing_no_interference
#print axioms actual_spin_tube_sewn_pointwise
#print axioms actual_spin_embedded_filler_smooth_Dirichlet
#print axioms actual_spin_embedded_filler_alternates
end LiebFiniteSpinSewing
