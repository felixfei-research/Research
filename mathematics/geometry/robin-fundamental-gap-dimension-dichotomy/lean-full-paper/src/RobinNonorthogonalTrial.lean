import RobinPhysicalEigenMinmax
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
set_option maxHeartbeats 1000000
theorem prefix_nonorthogonal_trial {J : H→L[ℝ]F} (k : ℕ) (P : EndoEigenPrefix J (k+1)) {E : ℝ}
    (hE : 0≤E) (u : Fin (k+1)→H) (hinj : ∀ a : Fin (k+1)→ℝ,a≠0→(∑ i,a i•u i)≠0)
    (hq : ∀ a : Fin (k+1)→ℝ,‖∑ i,a i•u i‖^2≤(1+E)*‖J (∑ i,a i•u i)‖^2) :
    (P.μ (Fin.last k))⁻¹-1≤E := by
  let w : Fin k→H := fun i=>P.v i.castSucc
  let L : (Fin (k+1)→ℝ)→ₗ[ℝ](Fin k→ℝ) :=
    { toFun := fun a j=>∑ i,a i*⟪w j,u i⟫_ℝ
      map_add' := by intro a b;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨a,ha,hL⟩ := endo_codim_fin_kernel (Nat.lt_succ_self k) L
  let x:=∑ i,a i•u i
  have hx : x≠0 := hinj a ha
  have hO : ∀ j : Fin (k+1),j<Fin.last k→⟪P.v j,x⟫_ℝ=0 := by
    intro j hj
    have hj' : j.val<k := hj
    unfold x
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    exact congrFun hL ⟨j.val,hj'⟩
  have hM := P.maximal (Fin.last k) x hO
  have H := hq a
  change ‖x‖^2≤(1+E)*‖J x‖^2 at H
  have H' := H.trans (mul_le_mul_of_nonneg_left hM (by linarith : 0≤1+E))
  rw [←mul_assoc] at H'
  have h1 : 1≤(1+E)*P.μ (Fin.last k) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    simpa only [one_mul] using H'
  have hp := P.pos (Fin.last k)
  have h2 : (P.μ (Fin.last k))⁻¹≤1+E := by
    rw [←one_div]
    apply (div_le_iff₀ hp).2
    simpa only [one_div] using h1
  linarith

variable {dim : ℕ} [Nontrivial (Point dim)]
theorem robin_nonorthogonal_trial (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (k : ℕ) {E : ℝ}
    (hE : 0≤E) (u : Fin (k+1)→H1 K.region)
    (hinj : ∀ a : Fin (k+1)→ℝ,a≠0→(∑ i,a i•u i)≠0)
    (hq : ∀ a : Fin (k+1)→ℝ,robinActualQ K β (∑ i,a i•u i)≤E*‖H1Mass K.region (∑ i,a i•u i)‖^2) :
    robinEigenvalue K β k≤E := by
  let T:=robinEnergyEquiv K β
  apply prefix_nonorthogonal_trial k (robinEigenPrefix K β (k+1)) hE (fun i=>T (u i))
  · intro a ha hz
    have H : T (∑ i,a i•u i)=0 := by simpa only [map_sum,map_smul] using hz
    exact hinj a ha (T.map_eq_zero_iff.mp H)
  · intro a
    have H : (∑ i,a i•T (u i))=T (∑ i,a i•u i) := by simp
    rw [H]
    have H1 := robin_energy_equiv_norm K hβ (∑ i,a i•u i)
    change ‖T (∑ i,a i•u i)‖^2=_ at H1
    have H2 : robinEnergyMass K β (T (∑ i,a i•u i))=H1Mass K.region (∑ i,a i•u i) := by
      change H1Mass K.region (T.symm (T _))=_
      rw [T.symm_apply_apply]
    rw [H1,H2]
    linarith [hq a]
#print axioms prefix_nonorthogonal_trial
#print axioms robin_nonorthogonal_trial
end RobinFull
