import LLLLandauSpinActual
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 800000

theorem landau_lp_finite_sum_ae {L : ℝ} {ι : Type*} (t : Finset ι) (f : ι → LandauL2 L) :
    (fun p => (∑ i ∈ t, f i : LandauL2 L) p) =ᵐ[landauSquareMeasure L]
      (fun p => ∑ i ∈ t, f i p) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,Pi.zero_apply] using (Lp.coeFn_zero (α:=ℝ × ℝ) (E:=ℂ) (p:=2) (μ:=landauSquareMeasure L))
  | @insert i t hi H =>
    simp only [Finset.sum_insert hi]
    filter_upwards [H,Lp.coeFn_add (f i) (∑ j ∈ t, f j)] with p hp hq
    rw [hq]
    change f i p + (∑ j ∈ t, f j : LandauL2 L) p = _
    rw [hp]

def landauSpinWave (m : ℕ) (a L : ℝ) (c : spinOrb m → ℂ) (x : physicalSpinPoint) : ℂ :=
  ∑ u, c u * thetaSpinBasis m a L u x

theorem landau_spin_wave_slice_ae (m : ℕ) {a L : ℝ} (hL : 1≤L)
    (c : spinOrb m → ℂ) (s : Fin 2) :
    (fun p => landauSpinWave m a L c (p,s)) =ᵐ[landauSquareMeasure L]
      (fun p => (∑ i : Fin (m+1), c (i,s) • landauSpinOrbitalLp m a L i : LandauL2 L) p) := by
  have H : ∀ᵐ p ∂landauSquareMeasure L, ∀ u : spinOrb m,
      thetaSpinBasis m a L u (p,s) =
      (if u.2=s then landauSpinOrbitalLp m a L u.1 else 0 : LandauL2 L) p :=
    ae_all_iff.mpr fun u=>landau_spin_basis_ae m hL u s
  have HS : ∀ᵐ p ∂landauSquareMeasure L, ∀ i : Fin (m+1),
      (c (i,s) • landauSpinOrbitalLp m a L i : LandauL2 L) p =
      c (i,s) * landauSpinOrbitalLp m a L i p :=
    ae_all_iff.mpr fun i=>Lp.coeFn_smul _ _
  have H0 := Lp.coeFn_zero (α:=ℝ × ℝ) (E:=ℂ) (p:=2) (μ:=landauSquareMeasure L)
  filter_upwards [H,HS,H0,landau_lp_finite_sum_ae Finset.univ (fun i=>c (i,s) • landauSpinOrbitalLp m a L i)] with p hp hq hz hsum
  change _ = _ at hsum
  rw [hsum]
  unfold landauSpinWave
  simp_rw [hp,hq]
  change (∑ u : Fin (m+1) × Fin 2, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  have T (j : Fin 2) : c (i,j) * (if (i,j).2=s then landauSpinOrbitalLp m a L (i,j).1 else 0 : LandauL2 L) p =
      if j=s then c (i,j) * landauSpinOrbitalLp m a L i p else 0 := by
    by_cases h : j=s
    · simp [h]
    · simp only [Prod.snd,if_neg h]
      change c (i,j) * (0 : LandauL2 L) p = 0
      rw [hz]
      simp
  simp_rw [T]
  simp

theorem landau_spin_all_actual_waves (m : ℕ) {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : ((m+1:ℕ):ℝ)*a=L)
    (harea : ((m+1:ℕ):ℝ)*a^2=2*Real.pi) (v : Fin 2 → LandauL2 L) :
    landauSpinEigenOne L v ↔ ∃ c : spinOrb m → ℂ,
      ∀ s, v s=∑ i : Fin (m+1),c (i,s) • landauSpinOrbitalLp m a L i ∧
      (fun p=>landauSpinWave m a L c (p,s)) =ᵐ[landauSquareMeasure L] (v s : ℝ × ℝ → ℂ) := by
  rw [landau_spin_eigen_one_coefficients m hL ha hd hgrid harea]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun s=>⟨hc s,?_⟩⟩
    rw [hc s]
    exact landau_spin_wave_slice_ae m hL c s
  · rintro ⟨c,hc⟩
    exact ⟨c,fun s=>(hc s).1⟩

/-- The full finite Hilbert tensor span of the physical lowest eigenstates
is exactly the old product-basis span, before imposing antisymmetry. -/
def landauTensorWaveSpan (m N : ℕ) (a L : ℝ) :
    Submodule ℂ ((Fin N → physicalSpinPoint) → ℂ) :=
  Submodule.span ℂ (range (fun c : Fin N → spinOrb m → ℂ =>
    fun x => ∏ j, landauSpinWave m a L (c j) (x j)))

theorem landau_tensor_span_eq (m N : ℕ) (a L : ℝ) :
    landauTensorWaveSpan m N a L =
      Submodule.span ℂ (range (tensorWave (I:=Fin N) (thetaSpinBasis m a L))) := by
  classical
  unfold landauTensorWaveSpan
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun u=>∏ j,c j (u j),?_⟩
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    unfold tensorWave landauSpinWave
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.prod_mul_distrib]
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    apply Submodule.subset_span
    refine ⟨fun j i=>if i=u j then 1 else 0,?_⟩
    funext x
    unfold tensorWave landauSpinWave
    apply Finset.prod_congr rfl
    intro j hj
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem landau_full_fermionic_sector (m N : ℕ) (a L : ℝ)
    (f : (Fin N → physicalSpinPoint) → ℂ) :
    (f ∈ landauTensorWaveSpan m N a L ∧ physicalAlternating f) ↔
      inPhysicalProjectedSector m N a L f := by
  rw [landau_tensor_span_eq,Submodule.mem_span_range_iff_exists_fun ℂ]
  unfold inPhysicalProjectedSector
  constructor
  · rintro ⟨⟨c,hc⟩,ha⟩
    refine ⟨⟨c,?_⟩,ha⟩
    funext x
    have H := congrFun hc x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensorSynthesis] using H
  · rintro ⟨⟨c,hc⟩,ha⟩
    refine ⟨⟨c,?_⟩,ha⟩
    funext x
    have H := congrFun hc x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensorSynthesis] using H

#print axioms landau_spin_all_actual_waves
#print axioms landau_tensor_span_eq
#print axioms landau_full_fermionic_sector
end
end LLLCharge
