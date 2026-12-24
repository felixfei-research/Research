import LiebActualLatticeUniformGradient

/-! The actual spatial dilation to the original Lemma 3 radii, in
Euclidean configuration-space coordinates. Joint parameter continuity
holds away from zero scale, with derivative-square sums O(ell⁻²). -/
open Set Filter
open scoped Topology BigOperators ENNReal ENat
namespace LiebFiniteSpinSewing
noncomputable section

def latticeCoordinates (d : ℕ) : Position d→L[ℝ](Fin d→ℝ) :=
  (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

def scaledLatticeCoordinates {d : ℕ} (h : ℝ) : Position d→L[ℝ](Fin d→ℝ) :=
  h⁻¹ • latticeCoordinates d

def scaledLatticeEta {d : ℕ} (h : ℝ) (z : Fin d→ℤ) (x : Position d) : ℝ :=
  latticeEta actualLatticeBump z (scaledLatticeCoordinates h x)

def scaledLatticeCenter {d : ℕ} (h : ℝ) (z : Fin d→ℤ) : Position d :=
  h • (EuclideanSpace.equiv (Fin d) ℝ).symm (latticeRealCenter z)

theorem actual_scaled_lattice_coordinates {d : ℕ} (h : ℝ) (x : Position d) (i : Fin d) :
    scaledLatticeCoordinates h x i=h⁻¹*x i := by
  rfl

theorem actual_scaled_lattice_center {d : ℕ} (h : ℝ) (z : Fin d→ℤ) (i : Fin d) :
    scaledLatticeCenter h z i=h*(z i:ℝ) := by
  rfl

theorem actual_scaled_lattice_fderiv {d : ℕ} (h : ℝ) (z : Fin d→ℤ) (x : Position d) :
    fderiv ℝ (scaledLatticeEta h z) x =
      (fderiv ℝ (latticeEta actualLatticeBump z) (scaledLatticeCoordinates h x)).comp
        (scaledLatticeCoordinates h) := by
  have hC := (actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).1 z
  exact ((hC.differentiable (by norm_num) _).hasFDerivAt.comp x
    (scaledLatticeCoordinates h).hasFDerivAt).fderiv

theorem actual_scaled_lattice_smooth_joint {d : ℕ} (h : ℝ) (x : Position d)
    (hh : h≠0) (z : Fin d→ℤ) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ×Position d=>scaledLatticeEta p.1 z p.2) (h,x) := by
  have hP : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ×Position d=>p.1⁻¹) (h,x) :=
    contDiff_fst.contDiffAt.inv hh
  have hX : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ×Position d=>latticeCoordinates d p.2) (h,x) :=
    ((latticeCoordinates d).contDiff.comp contDiff_snd).contDiffAt
  exact ((actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).1 z).contDiffAt.comp _
    (hP.smul hX)

theorem actual_scaled_lattice_joint_deriv_continuity {d : ℕ} (h : ℝ) (x : Position d)
    (hh : h≠0) (z : Fin d→ℤ) :
    ContinuousAt (fun p : ℝ×Position d=>fderiv ℝ (scaledLatticeEta p.1 z) p.2) (h,x) := by
  simp_rw [actual_scaled_lattice_fderiv]
  have hInv : ContinuousAt (fun p : ℝ×Position d=>p.1⁻¹) (h,x) :=
    continuous_fst.continuousAt.inv₀ hh
  have hMap : ContinuousAt (fun p : ℝ×Position d=>scaledLatticeCoordinates (d:=d) p.1) (h,x) :=
    hInv.smul (continuousAt_const (y:=latticeCoordinates d))
  have hCoord : ContinuousAt (fun p : ℝ×Position d=>scaledLatticeCoordinates p.1 p.2) (h,x) := by
    have hX : Continuous (fun p : ℝ×Position d=>latticeCoordinates d p.2) :=
      (latticeCoordinates d).continuous.comp continuous_snd
    exact hInv.smul hX.continuousAt
  have hOuter : ContinuousAt (fderiv ℝ (latticeEta actualLatticeBump z)) (scaledLatticeCoordinates h x) :=
    (((actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).1 z).continuous_fderiv (by norm_num)).continuousAt
  have hComp : ContinuousAt (fun p : ℝ×Position d=>fderiv ℝ (latticeEta actualLatticeBump z)
    (scaledLatticeCoordinates p.1 p.2)) (h,x) := by
    exact hOuter.tendsto.comp hCoord.tendsto
  have hPair := hComp.tendsto.prodMk_nhds hMap.tendsto
  have hC : Continuous (fun p : ((Fin d→ℝ)→L[ℝ]ℝ)×(Position d→L[ℝ](Fin d→ℝ))=>p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (hC.tendsto _).comp hPair

theorem actual_scaled_lattice_gradient_bound (d : ℕ) :
    ∃ K : ℝ,0≤K ∧ ∀ h>0,∀ (x : Position d) (A : Finset (Fin d→ℤ)),
      (∑ z∈A,‖fderiv ℝ (scaledLatticeEta h z) x‖^2)≤K*h⁻¹^2 := by
  obtain ⟨C,hC,hBound⟩ := actual_lattice_uniform_gradient_sum d
  refine ⟨C*‖latticeCoordinates d‖^2,by positivity,?_⟩
  intro h hh x A
  have hEach (z : Fin d→ℤ) : ‖fderiv ℝ (scaledLatticeEta h z) x‖^2≤
      ‖fderiv ℝ (latticeEta actualLatticeBump z) (scaledLatticeCoordinates h x)‖^2*
        (h⁻¹*‖latticeCoordinates d‖)^2 := by
    rw [actual_scaled_lattice_fderiv,←mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    have h := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (latticeEta actualLatticeBump z) (scaledLatticeCoordinates h x))
      (scaledLatticeCoordinates h)
    rw [scaledLatticeCoordinates,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hh.le)] at h
    exact h
  calc
    _ ≤ ∑ z∈A,‖fderiv ℝ (latticeEta actualLatticeBump z) (scaledLatticeCoordinates h x)‖^2*
        (h⁻¹*‖latticeCoordinates d‖)^2 := Finset.sum_le_sum (fun z _=>hEach z)
    _ = (∑ z∈A,‖fderiv ℝ (latticeEta actualLatticeBump z) (scaledLatticeCoordinates h x)‖^2)*
        (h⁻¹*‖latticeCoordinates d‖)^2 := by rw [Finset.sum_mul]
    _ ≤ C*(h⁻¹*‖latticeCoordinates d‖)^2 :=
      mul_le_mul_of_nonneg_right (hBound (scaledLatticeCoordinates h x) A) (sq_nonneg _)
    _ = _ := by ring

theorem actual_scaled_lattice_support {d : ℕ} (h : ℝ) (hh : 0<h)
    (z : Fin d→ℤ) (x : Position d) (hne : scaledLatticeEta h z x≠0) :
    ‖x-scaledLatticeCenter h z‖≤2*h*Real.sqrt (d:ℝ) := by
  have hC (i : Fin d) : |scaledLatticeCoordinates h x i-(z i:ℝ)|<2 := by
    by_contra hi
    exact hne (actual_lattice_eta_zero_outside_cell z (scaledLatticeCoordinates h x) i (le_of_not_gt hi)).1
  have hBound (i : Fin d) : ‖(x-scaledLatticeCenter h z) i‖≤2*h := by
    rw [PiLp.sub_apply,actual_scaled_lattice_center,Real.norm_eq_abs]
    have he : x i-h*(z i:ℝ)=h*(scaledLatticeCoordinates h x i-(z i:ℝ)) := by
      rw [actual_scaled_lattice_coordinates]
      field_simp [hh.ne']
    rw [he,abs_mul,abs_of_nonneg hh.le]
    exact (mul_le_mul_of_nonneg_left (hC i).le hh.le).trans_eq (mul_comm h 2)
  have hSum : (∑ i,‖(x-scaledLatticeCenter h z) i‖^2)≤(d:ℝ)*(2*h)^2 := by
    calc
      _ ≤ ∑ i : Fin d,(2*h)^2 := Finset.sum_le_sum (fun i _=>(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hBound i))
      _ = _ := by simp [nsmul_eq_mul]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [mul_comm ((d:ℝ)) ((2*h)^2)] using hSum

def actualFillerScale (d N : ℕ) (ell : ℝ) : ℝ :=
  ell/(4*Real.sqrt (d:ℝ)*Real.sqrt (N:ℝ))

theorem actual_filler_partition_radius (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (ell : ℝ) (hℓ : 0<ell) (z : Fin d→ℤ) (x : Position d)
    (hAct : scaledLatticeEta (actualFillerScale d N ell) z x≠0) :
    ‖x-scaledLatticeCenter (actualFillerScale d N ell) z‖≤ell/(2*Real.sqrt (N:ℝ)) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hS : 0<actualFillerScale d N ell := div_pos hℓ (by positivity)
  have h := actual_scaled_lattice_support (actualFillerScale d N ell) hS z x hAct
  have he : 2*actualFillerScale d N ell*Real.sqrt (d:ℝ)=ell/(2*Real.sqrt (N:ℝ)) := by
    unfold actualFillerScale
    field_simp [(Real.sqrt_pos.mpr hd').ne',(Real.sqrt_pos.mpr hN').ne'] <;> norm_num
  exact h.trans_eq he

theorem actual_filler_partition_gradient (d N : ℕ) (hd : 0<d) (hN : 0<N) :
    ∃ C : ℝ,0≤C ∧ ∀ ell>0,∀ (x : Position d) (A : Finset (Fin d→ℤ)),
      (∑ z∈A,‖fderiv ℝ (scaledLatticeEta (actualFillerScale d N ell) z) x‖^2)≤C*ell⁻¹^2 := by
  obtain ⟨K,hK,hBound⟩ := actual_scaled_lattice_gradient_bound d
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  let b := 4*Real.sqrt (d:ℝ)*Real.sqrt (N:ℝ)
  have hb : 0<b := by positivity
  refine ⟨K*b^2,by positivity,?_⟩
  intro ell hℓ x A
  have hS : 0<actualFillerScale d N ell := div_pos hℓ hb
  have h := hBound _ hS x A
  have he : (actualFillerScale d N ell)⁻¹=b*ell⁻¹ := by
    change (ell/b)⁻¹=b*ell⁻¹
    field_simp [hℓ.ne',hb.ne']
  rw [he] at h
  exact h.trans_eq (by ring)

#print axioms actual_scaled_lattice_coordinates
#print axioms actual_scaled_lattice_center
#print axioms actual_scaled_lattice_fderiv
#print axioms actual_scaled_lattice_smooth_joint
#print axioms actual_scaled_lattice_joint_deriv_continuity
#print axioms actual_scaled_lattice_gradient_bound
#print axioms actual_scaled_lattice_support
#print axioms actual_filler_partition_radius
#print axioms actual_filler_partition_gradient
end
end LiebFiniteSpinSewing
