import CaflischScalarGreen
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CaflischScalar
variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {μ : Measure Ω} {ν : Measure Ψ} {d : ℕ} {p : ℝ}

noncomputable def afterRemove (E : ScalarMarkedRows μ ν d p)
    (Z : Ω×Ψ→Lattice d→ℝ) (j : Lattice d) (z : Ω×Ψ) :=
  bothWeight E.A₀ E.A z.1 j *
    (if (E.L z.1).bit j z.2 then Z (z.1,(E.L z.1).setBit j false z.2) j else 0)

noncomputable def whenAbsent (E : ScalarMarkedRows μ ν d p)
    (Z : Ω×Ψ→Lattice d→ℝ) (j : Lattice d) (z : Ω×Ψ) :=
  bothWeight E.A₀ E.A z.1 j * (if (E.L z.1).bit j z.2 then 0 else Z z j)

def HasRemovalIntegrals (E : ScalarMarkedRows μ ν d p)
    (Z : Ω×Ψ→Lattice d→ℝ) : Prop :=
  (∀ j, Integrable (afterRemove E Z j) (μ.prod ν)) ∧
  (∀ j, Integrable (whenAbsent E Z j) (μ.prod ν)) ∧
  (∀ j ω, Integrable (fun z=>if (E.L ω).bit j z then Z (ω,(E.L ω).setBit j false z) j else 0) ν) ∧
  (∀ j ω, Integrable (fun z=>if (E.L ω).bit j z then 0 else Z (ω,z) j) ν)

theorem erased_branch_in_original_law [SFinite μ] [SFinite ν]
    (E : ScalarMarkedRows μ ν d p) (hp : p<1)
    (Z : Ω×Ψ→Lattice d→ℝ) (hZ : HasRemovalIntegrals E Z) (j : Lattice d) :
    (∫ z,afterRemove E Z j z ∂μ.prod ν) =
      (p/(1-p))*(∫ z,whenAbsent E Z j z ∂μ.prod ν) := by
  rw [integral_prod _ (hZ.1 j),integral_prod _ (hZ.2.1 j),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  change (∫ z,bothWeight E.A₀ E.A ω j*
    (if (E.L ω).bit j z then Z (ω,(E.L ω).setBit j false z) j else 0) ∂ν) =
    (p/(1-p))*(∫ z,bothWeight E.A₀ E.A ω j*
      (if (E.L ω).bit j z then 0 else Z (ω,z) j) ∂ν)
  rw [integral_const_mul,integral_const_mul,
    actual_removal_odds hp (E.L ω) (fun z=>Z (ω,z) j) j (hZ.2.2.1 j ω) (hZ.2.2.2 j ω)]
  ring

theorem actual_shell_insertion_sum [SFinite μ] [SFinite ν]
    (E : ScalarMarkedRows μ ν d p) (hp : 0<p) (hp1 : p<1)
    (J : Finset (Lattice d)) (G : Ω×Ψ → Position d→ℝ)
    (ghost : Ω×Ψ → Lattice d→Position d)
    (Z₁ Z₂ : Ω×Ψ→Lattice d→ℝ)
    (hZ₁ : HasRemovalIntegrals E Z₁) (hZ₂ : HasRemovalIntegrals E Z₂)
    {b u v D₁ D₂ : ℝ} (hb : 0<b) (hu : 0≤u) (hv : 0≤v)
    (hM₁ : ∀ j∈J, (∫ z,whenAbsent E Z₁ j z ∂μ.prod ν) ≤ D₁)
    (hM₂ : ∀ j∈J, (∫ z,whenAbsent E Z₂ j z ∂μ.prod ν) ≤ D₂)
    (hGreenInt : Integrable (E.greenCharge G ghost J) (μ.prod ν))
    (hInsert : ∀ z,∀ j∈J, z∈E.obs → E.accepted z j=true →
      b*G z (ghost z j) -
       u*Z₁ (z.1,(E.L z.1).setBit j false z.2) j -
       v*Z₂ (z.1,(E.L z.1).setBit j false z.2) j ≤
        E.Y z.1 ((E.L z.1).setBit j false z.2)-E.Y z.1 z.2) :
    b*(∫ z,E.greenCharge G ghost J z ∂μ.prod ν) -
      (J.card:ℝ)*(p/(1-p))*(u*D₁+v*D₂) ≤
      p*(∑ j∈J,meanInfluence μ ν E.A₀ E.A E.L E.Y j) := by
  have hpOdds : 0≤p/(1-p) := div_nonneg hp.le (sub_nonneg.mpr hp1.le)
  let Err₁ z := ∑ j∈J,afterRemove E Z₁ j z
  let Err₂ z := ∑ j∈J,afterRemove E Z₂ j z
  let Tot z := ∑ j∈J,actualToggle ν E.A₀ E.A E.L E.Y j z
  have he₁ : Integrable Err₁ (μ.prod ν) := integrable_finset_sum _ (fun j _=>hZ₁.1 j)
  have he₂ : Integrable Err₂ (μ.prod ν) := integrable_finset_sum _ (fun j _=>hZ₂.1 j)
  have hTot : Integrable Tot (μ.prod ν) := integrable_finset_sum _ (fun j _=>E.toggleInt j)
  have hpt (z : Ω×Ψ) : b*E.greenCharge G ghost J z-u*Err₁ z-v*Err₂ z≤Tot z := by
    unfold Err₁ Err₂ Tot ScalarMarkedRows.greenCharge
    by_cases hA₀ : E.A₀ z.1=true
    · have ho : z∈E.obs := hA₀
      rw [indicator_of_mem ho,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j hj
      cases hA : E.A z.1 j <;> cases hbit : (E.L z.1).bit j z.2
      all_goals simp [ScalarMarkedRows.accepted,acceptedWeight,hA,hbit,afterRemove,actualToggle,branchInfluence,bothWeight,activeWeight,hA₀]
      linarith [hInsert z j hj ho (by simp [ScalarMarkedRows.accepted,hA,hbit])]
    · have ho : z∉E.obs := hA₀
      simp [indicator_of_notMem ho,actualToggle,afterRemove,bothWeight, activeWeight,hA₀]
  have hI := integral_mono (((hGreenInt.const_mul b).sub (he₁.const_mul u)).sub (he₂.const_mul v))
    hTot hpt
  change (∫ z,b*E.greenCharge G ghost J z-u*Err₁ z-v*Err₂ z ∂μ.prod ν)≤ _ at hI
  have hs := integral_sub ((hGreenInt.const_mul b).sub (he₁.const_mul u)) (he₂.const_mul v)
  simp only [Pi.sub_apply] at hs
  rw [hs,integral_sub (hGreenInt.const_mul b) (he₁.const_mul u)] at hI
  simp only [integral_const_mul,Err₁,Err₂,Tot] at hI
  rw [integral_finset_sum _ (fun j _=>hZ₁.1 j),integral_finset_sum _ (fun j _=>hZ₂.1 j),
    integral_finset_sum _ (fun j _=> E.toggleInt j)] at hI
  simp_rw [actual_common_environment_mean E.A₀ E.A E.L E.Y _ (E.toggleInt _) (E.branchInt _) (E.absentInt _) (E.presentInt _),
    ←Finset.mul_sum] at hI
  have h1 : ∑ j∈J,∫ z,afterRemove E Z₁ j z ∂μ.prod ν ≤ (J.card:ℝ)*(p/(1-p))*D₁ := by
    calc
      _ = ∑ j∈J,(p/(1-p))*(∫ z,whenAbsent E Z₁ j z ∂μ.prod ν) := by
        apply Finset.sum_congr rfl
        intro j _
        exact erased_branch_in_original_law E hp1 Z₁ hZ₁ j
      _ ≤ ∑ _j∈J,(p/(1-p))*D₁ := Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (hM₁ j hj) hpOdds
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  have h2 : ∑ j∈J,∫ z,afterRemove E Z₂ j z ∂μ.prod ν ≤ (J.card:ℝ)*(p/(1-p))*D₂ := by
    calc
      _ = ∑ j∈J,(p/(1-p))*(∫ z,whenAbsent E Z₂ j z ∂μ.prod ν) := by
        apply Finset.sum_congr rfl
        intro j _
        exact erased_branch_in_original_law E hp1 Z₂ hZ₂ j
      _ ≤ ∑ _j∈J,(p/(1-p))*D₂ := Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (hM₂ j hj) hpOdds
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  have H1 := mul_le_mul_of_nonneg_left h1 hu
  have H2 := mul_le_mul_of_nonneg_left h2 hv
  nlinarith only [hI,H1,H2]

end CaflischScalar
