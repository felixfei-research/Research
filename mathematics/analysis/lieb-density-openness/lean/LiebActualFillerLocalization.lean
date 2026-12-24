import LiebActualHarrimanOrbitalGradient
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Actual localization of each determinant to the thin configuration
tube, and the genuine finite/tail energy estimate of the square
partition. The partition derivatives and support are explicit inputs;
constructing the smooth normalized lattice bumps is separate. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_center_in_common_ball
    {d N : ℕ} (hn : 0<N) (X : Config d N) (z : Position d) (r : ℝ) (hr : 0≤r)
    (hX : ∀ j,‖X j-z‖≤r) : ‖center X-z‖≤r := by
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hEq : center X-z=((N:ℝ)⁻¹) • (∑ j : Fin N,(X j-z)) := by
    unfold center
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ←Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,inv_mul_cancel₀ hN.ne',one_smul]
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hN.le)]
  calc
    _ ≤ (N:ℝ)⁻¹*(∑ j : Fin N,‖X j-z‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (N:ℝ)⁻¹*(∑ _j : Fin N,r) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _=>hX _) (inv_nonneg.mpr hN.le)
    _ = r := by simp [nsmul_eq_mul,←mul_assoc,hN.ne']

theorem actual_common_ball_configuration_tube
    {d N : ℕ} (hn : 0<N) (X : Config d N) (z : Position d) (ell : ℝ) (hℓ : 0<ell)
    (hX : ∀ j,‖X j-z‖≤ell/(2*Real.sqrt (N:ℝ))) : radius X≤ell := by
  let r := ell/(2*Real.sqrt (N:ℝ))
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hr : 0≤r := div_nonneg hℓ.le (by positivity)
  have hC := actual_center_in_common_ball hn X z r hr hX
  have hDist (j) : ‖X j-center X‖≤2*r := by
    have he : X j-center X=(X j-z)+(z-center X) := by abel
    rw [he]
    have h := norm_add_le (X j-z) (z-center X)
    rw [show ‖z-center X‖=‖center X-z‖ from norm_sub_rev _ _] at h
    have hh : ‖X j-z‖≤r := hX j
    linarith only [h,hh,hC]
  have hSum : (∑ j : Fin N,‖X j-center X‖^2)≤(N:ℝ)*(2*r)^2 := by
    calc
      _ ≤ ∑ _j : Fin N,(2*r)^2 :=
        Finset.sum_le_sum fun j _=>(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hDist j)
      _ = _ := by simp [nsmul_eq_mul]
  have he : (N:ℝ)*(2*r)^2=ell^2 := by
    unfold r
    have hS : Real.sqrt (N:ℝ)≠0 := (Real.sqrt_pos.mpr hN).ne'
    field_simp [hS]
    rw [Real.sq_sqrt hN.le]
  unfold radius
  rw [he] at hSum
  exact (Real.sqrt_le_iff).2 ⟨hℓ.le,hSum⟩

theorem actual_localized_slater_support
    {d N : ℕ} (hn : 0<N) (X : Config d N) (z : Position d) (ell : ℝ) (hℓ : 0<ell)
    (f : Position d→ℝ) (u : Fin N→Position d→ℂ)
    (hSupp : ∀ x,ell/(2*Real.sqrt (N:ℝ))<‖x-z‖→f x=0)
    (hU : ∀ k x,f x=0→u k x=0)
    (hR : ell<radius X) : rawSlater u X=0 := by
  have hNo : ¬∀ j,‖X j-z‖≤ell/(2*Real.sqrt (N:ℝ)) := by
    intro h
    exact hR.not_ge (actual_common_ball_configuration_tube hn X z ell hℓ h)
  push_neg at hNo
  obtain ⟨j,hj⟩ := hNo
  unfold rawSlater
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hz : (∏ i : Fin N, (Matrix.of (fun k l=>u k (X l)) : Matrix (Fin N) (Fin N) ℂ) (σ i) i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hU (σ j) (X j) (hSupp _ hj))
  rw [hz,mul_zero]

theorem actual_partition_gradient_finite_budget
    {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Finset ι) (η : ι→ℝ) (Dη : ι→G) (w : ℝ) (Dw : G)
    (L : ℝ) (hPartition : (∑ j∈A,(η j)^2)≤1)
    (hGrad : (∑ j∈A,‖Dη j‖^2)≤L) :
    (∑ j∈A,‖η j • Dw+w • Dη j‖^2)≤2*‖Dw‖^2+2*w^2*L := by
  have hPoint (j : ι) : ‖η j • Dw+w • Dη j‖^2≤2*(η j)^2*‖Dw‖^2+2*w^2*‖Dη j‖^2 := by
    have h := norm_add_le (η j • Dw) (w • Dη j)
    simp only [norm_smul,Real.norm_eq_abs] at h
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤|η j| * ‖Dw‖+|w| * ‖Dη j‖)).mpr h
    have hd := sq_nonneg (|η j| * ‖Dw‖-|w| * ‖Dη j‖)
    have h1 : (|η j| * ‖Dw‖)^2=(η j)^2*‖Dw‖^2 := by rw [mul_pow,sq_abs]
    have h2 : (|w| * ‖Dη j‖)^2=w^2*‖Dη j‖^2 := by rw [mul_pow,sq_abs]
    nlinarith only [hh,hd,h1,h2]
  have hS : (∑ j∈A,‖η j • Dw+w • Dη j‖^2)≤
      ∑ j∈A,(2*(η j)^2*‖Dw‖^2+2*w^2*‖Dη j‖^2) := Finset.sum_le_sum (fun j _=>hPoint j)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,←Finset.mul_sum] at hS
  have hP := mul_le_mul_of_nonneg_right hPartition (by positivity : 0≤2*‖Dw‖^2)
  have hg := mul_le_mul_of_nonneg_left hGrad (by positivity : 0≤2*w^2)
  nlinarith only [hP,hg,hS]

#print axioms actual_center_in_common_ball
#print axioms actual_common_ball_configuration_tube
#print axioms actual_localized_slater_support
#print axioms actual_partition_gradient_finite_budget
end
end LiebFiniteSpinSewing
