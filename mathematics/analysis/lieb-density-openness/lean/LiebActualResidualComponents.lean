import LiebActualSlackPartition

/-! Literal finite-coordinate partition and initial residual identity
(4), using the exact spin-summed marginal of the starting wave. The
components form one square-root list; no new mixed-state components
are inserted into the physical wave. -/

open Set MeasureTheory
open scoped BigOperators Topology

namespace LiebFiniteSpinSewing
noncomputable section

variable {d n q : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

def slackFactor (δ : ℝ) (r s : Position d→ℝ) (i : Fin 2) (x : Position d) : ℝ :=
  if i=0 then slackTheta δ (r x) (s x) else slackH δ (r x) (s x)

def headKeptFactor (δ : ℝ) (r s : Position d→ℝ) (β : Fin n→Fin 2)
    (X : Config d (n+1)) : ℝ :=
  slackTheta δ (r (X 0)) (s (X 0)) * ∏ j : Fin n,slackFactor δ r s (β j) (X j.succ)

def headKeptWave (δ : ℝ) (r s : Position d→ℝ) (β : Fin n→Fin 2)
    (Ψ : Config d (n+1)→Spin q (n+1)→K) (X : Config d (n+1)) (σ : Spin q (n+1)) : K :=
  headKeptFactor δ r s β X • Ψ X σ

theorem actual_slack_factor_nonnegative_le_one
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x) (i : Fin 2) (x : Position d) :
    0≤slackFactor δ r s i x ∧ slackFactor δ r s i x≤1 := by
  have h := actual_slack_partition_bounds δ (r x) (s x) hδ hδ₁ (hr x) (hs x)
  by_cases hi : i=0
  · simpa [slackFactor,hi] using ⟨h.1,h.2.1⟩
  · simpa [slackFactor,hi] using ⟨h.2.2.1,h.2.2.2.1⟩

theorem actual_head_kept_factor_bounds
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x) (β : Fin n→Fin 2) (X : Config d (n+1)) :
    0≤headKeptFactor δ r s β X ∧ headKeptFactor δ r s β X≤1 := by
  have hfac := actual_slack_factor_nonnegative_le_one δ r s hδ hδ₁ hr hs
  have hθ := actual_slack_partition_bounds δ (r (X 0)) (s (X 0)) hδ hδ₁ (hr _) (hs _)
  have hP₀ : 0≤∏ j : Fin n,slackFactor δ r s (β j) (X j.succ) :=
    Finset.prod_nonneg (fun j _=>(hfac _ _).1)
  have hP₁ : (∏ j : Fin n,slackFactor δ r s (β j) (X j.succ))≤1 :=
    Finset.prod_le_one (fun j _=>(hfac _ _).1) (fun j _=>(hfac _ _).2)
  exact ⟨mul_nonneg hθ.1 hP₀,by
    dsimp [headKeptFactor]
    simpa only [one_mul] using mul_le_mul hθ.2.1 hP₁ hP₀ (zero_le_one : (0:ℝ)≤1)⟩

omit [NormedSpace ℝ K] in
theorem actual_spinMass_nonnegative {N : ℕ} (v : Spin q N→K) : 0≤spinMass v :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem actual_spinMass_real_scaled {N : ℕ} (a : ℝ) (v : Spin q N→K) :
    spinMass (fun σ=>a • v σ)=a^2*spinMass v := by
  simp only [spinMass,real_smul_mass,Finset.mul_sum]

theorem actual_head_kept_components_partition
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (Ψ : Config d (n+1)→Spin q (n+1)→K) (X : Config d (n+1)) :
    (∑ β : Fin n→Fin 2,spinMass (headKeptWave δ r s β Ψ X)) =
      (slackTheta δ (r (X 0)) (s (X 0)))^2*spinMass (Ψ X) := by
  classical
  let θ := slackTheta δ (r (X 0)) (s (X 0))
  let P (β : Fin n→Fin 2) := ∏ j : Fin n,(slackFactor δ r s (β j) (X j.succ))^2
  have hsP : (∑ β : Fin n→Fin 2,P β)=1 := by
    dsimp [P]
    calc
      _ = ∏ j : Fin n,∑ i : Fin 2,(slackFactor δ r s i (X j.succ))^2 :=
        (Fintype.prod_sum (fun (j : Fin n) (i : Fin 2)=>(slackFactor δ r s i (X j.succ))^2)).symm
      _ = 1 := by
        apply Finset.prod_eq_one
        intro j _
        rw [Fin.sum_univ_two]
        have h := actual_slack_partition_bounds δ (r (X j.succ)) (s (X j.succ)) hδ hδ₁ (hr _) (hs _)
        simpa [slackFactor] using h.2.2.2.2.1
  have hPoint (β : Fin n→Fin 2) :
      spinMass (headKeptWave δ r s β Ψ X)=θ^2*P β*spinMass (Ψ X) := by
    unfold headKeptWave
    rw [actual_spinMass_real_scaled]
    dsimp [headKeptFactor,θ,P]
    rw [mul_pow,Finset.prod_pow]
  calc
    _ = ∑ β : Fin n→Fin 2,θ^2*P β*spinMass (Ψ X) :=
      Finset.sum_congr rfl (fun β _=>hPoint β)
    _ = θ^2*(∑ β : Fin n→Fin 2,P β)*spinMass (Ψ X) := by
      rw [Finset.mul_sum,Finset.sum_mul]
    _ = _ := by rw [hsP,mul_one]

theorem actual_head_kept_mass_le_original
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (β : Fin n→Fin 2) (Ψ : Config d (n+1)→Spin q (n+1)→K) (X : Config d (n+1)) :
    0≤spinMass (headKeptWave δ r s β Ψ X) ∧
      spinMass (headKeptWave δ r s β Ψ X)≤spinMass (Ψ X) := by
  have hF := actual_head_kept_factor_bounds δ r s hδ hδ₁ hr hs β X
  have hSq : (headKeptFactor δ r s β X)^2≤1 := by nlinarith [hF.1,hF.2,mul_nonneg hF.1 (sub_nonneg.mpr hF.2)]
  unfold headKeptWave
  rw [actual_spinMass_real_scaled]
  exact ⟨mul_nonneg (sq_nonneg _) (actual_spinMass_nonnegative _),
    mul_le_of_le_one_left (actual_spinMass_nonnegative _) hSq⟩

theorem actual_head_kept_component_marginals
    (μ : Measure (Config d n)) (δ : ℝ) (r s : Position d→ℝ)
    (hδ : 0≤δ) (hδ₁ : δ≤1) (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (Ψ : Config d (n+1)→Spin q (n+1)→K) (x : Position d)
    (hI : ∀ β : Fin n→Fin 2,Integrable (fun Y : Config d n=>
      spinMass (headKeptWave δ r s β Ψ (Fin.cons x Y))) μ) :
    (∑ β : Fin n→Fin 2,rho μ (headKeptWave δ r s β Ψ) x) =
      (slackTheta δ (r x) (s x))^2*rho μ Ψ x := by
  have hp (Y : Config d n) :=
    actual_head_kept_components_partition δ r s hδ hδ₁ hr hs Ψ (Fin.cons x Y)
  unfold rho
  rw [←Finset.mul_sum,←integral_finset_sum _ (fun β _=>hI β)]
  have h : (∫ Y : Config d n,∑ β : Fin n→Fin 2,
      spinMass (headKeptWave δ r s β Ψ (Fin.cons x Y)) ∂μ) =
      ∫ Y : Config d n,(slackTheta δ (r x) (s x))^2*spinMass (Ψ (Fin.cons x Y)) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun Y=>by simpa using hp Y
  rw [h,integral_const_mul]
  ring

theorem actual_initial_residual_identity
    (μ : Measure (Config d n)) (δ : ℝ) (r s : Position d→ℝ)
    (hδ : 0≤δ) (hδ₁ : δ≤1) (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (Ψ : Config d (n+1)→Spin q (n+1)→K) (x : Position d)
    (hDensity : (r x)^2=rho μ Ψ x)
    (hI : ∀ β : Fin n→Fin 2,Integrable (fun Y : Config d n=>
      spinMass (headKeptWave δ r s β Ψ (Fin.cons x Y))) μ) :
    (s x)^2-rho μ (headKeptWave δ r s (fun _=>0) Ψ) x =
      (slackB δ (r x) (s x))^2+
        ∑ β ∈ Finset.univ.erase (fun _ : Fin n=> (0:Fin 2)),
          rho μ (headKeptWave δ r s β Ψ) x := by
  classical
  have h := actual_head_kept_component_marginals μ δ r s hδ hδ₁ hr hs Ψ x hI
  have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin n→Fin 2))
    (fun β=>rho μ (headKeptWave δ r s β Ψ) x) (Finset.mem_univ (fun _ : Fin n=> (0:Fin 2)))
  have hSlack := (actual_slack_partition_bounds δ (r x) (s x) hδ hδ₁ (hr x) (hs x)).2.2.2.2.2.2.2.2
  rw [hDensity] at hSlack
  linarith only [h,hErase,hSlack]

#print axioms actual_head_kept_components_partition
#print axioms actual_head_kept_mass_le_original
#print axioms actual_head_kept_component_marginals
#print axioms actual_initial_residual_identity

end
end LiebFiniteSpinSewing
