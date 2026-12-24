import LiebActualMassBudget

/-! Integrate the actual all-kept mass loss over the head/tail product
measure. Coordinate symmetry identifies the weighted head marginal,
rather than stipulating the desired residual mass estimate. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

variable {d n q : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem actual_weighted_head_marginal
    (ν : Measure (Position d)) (μ : Measure (Config d n)) [SFinite ν] [SFinite μ]
    (a : Position d→ℝ) (Ψ : Config d (n+1)→Spin q (n+1)→K)
    (hI : Integrable (fun z : Position d×Config d n=>a z.1*spinMass (Ψ (Fin.cons z.1 z.2)))
      (ν.prod μ)) :
    ((n+1 : ℕ) : ℝ)*(∫ z : Position d×Config d n,a z.1*spinMass (Ψ (Fin.cons z.1 z.2)) ∂(ν.prod μ)) =
      ∫ x,a x*rho μ Ψ x ∂ν := by
  rw [integral_prod _ hI]
  have hInner : (fun x=>∫ Y : Config d n,a x*spinMass (Ψ (Fin.cons x Y)) ∂μ)=
      (fun x=>a x*(∫ Y : Config d n,spinMass (Ψ (Fin.cons x Y)) ∂μ)) := by
    funext x
    exact integral_const_mul _ _
  rw [hInner,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold rho
  ring

theorem actual_initial_residual_integrated_mass
    (ν : Measure (Position d)) (μ : Measure (Config d n)) [SFinite ν] [SFinite μ]
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (Ψ : Config d (n+1)→Spin q (n+1)→K)
    (hDensity : ∀ᵐ x ∂ν,(r x)^2=rho μ Ψ x)
    (hS : Integrable (fun x=>(s x)^2) ν)
    (hR : Integrable (fun x=>(r x)^2) ν)
    (hMass : (∫ x,(s x)^2 ∂ν)=∫ x,(r x)^2 ∂ν)
    (hI : Integrable (fun z : Position d×Config d n=>spinMass (Ψ (Fin.cons z.1 z.2))) (ν.prod μ))
    (hV : Integrable (fun z : Position d×Config d n=>spinMass (headKeptWave δ r s (fun _=>0) Ψ (Fin.cons z.1 z.2))) (ν.prod μ))
    (hWeighted : ∀ j : Fin (n+1),Integrable
      (fun z : Position d×Config d n=> (1-(slackTheta δ (r ((Fin.cons z.1 z.2 : Config d (n+1)) j)) (s ((Fin.cons z.1 z.2 : Config d (n+1)) j)))^2)*
      spinMass (Ψ (Fin.cons z.1 z.2))) (ν.prod μ))
    (hSym : ∀ j : Fin (n+1),
      (∫ z : Position d×Config d n,(1-(slackTheta δ (r ((Fin.cons z.1 z.2 : Config d (n+1)) j)) (s ((Fin.cons z.1 z.2 : Config d (n+1)) j)))^2)*
        spinMass (Ψ (Fin.cons z.1 z.2)) ∂(ν.prod μ)) =
      ∫ z : Position d×Config d n,(1-(slackTheta δ (r z.1) (s z.1))^2)*
        spinMass (Ψ (Fin.cons z.1 z.2)) ∂(ν.prod μ))
    (hB : Integrable (fun x=>(slackB δ (r x) (s x))^2) ν) :
    (∫ x,(s x)^2-rho μ (headKeptWave δ r s (fun _=>0) Ψ) x ∂ν)≤
      ((n+1 : ℕ) : ℝ)*(∫ x,(slackB δ (r x) (s x))^2 ∂ν) := by
  let M (z : Position d×Config d n) := spinMass (Ψ (Fin.cons z.1 z.2))
  let V (z : Position d×Config d n) := spinMass (headKeptWave δ r s (fun _=>0) Ψ (Fin.cons z.1 z.2))
  let a := fun (x : Position d)=>1-(slackTheta δ (r x) (s x))^2
  let W (j : Fin (n+1)) (z : Position d×Config d n) := a ((Fin.cons z.1 z.2 : Config d (n+1)) j)*M z
  let N : ℝ := (n+1 : ℕ)
  have hN : 0≤N := by positivity
  have hMW : (∫ z,M z-V z ∂(ν.prod μ))≤
      ∫ z,∑ j : Fin (n+1),W j z ∂(ν.prod μ) := by
    apply integral_mono (hI.sub hV) (integrable_finset_sum _ (fun j _=>hWeighted j))
    intro z
    exact actual_all_kept_mass_deficit δ r s hδ hδ₁ hr hs Ψ (Fin.cons z.1 z.2)
  rw [integral_sub hI hV,integral_finset_sum _ (fun j _=>hWeighted j)] at hMW
  have hsum : (∑ j : Fin (n+1),∫ z,W j z ∂(ν.prod μ))=N*(∫ z,a z.1*M z ∂(ν.prod μ)) := by
    calc
      _ = ∑ j : Fin (n+1),∫ z,a z.1*M z ∂(ν.prod μ) :=
        Finset.sum_congr rfl (fun j _=>hSym j)
      _ = _ := by simp [N,nsmul_eq_mul]
  rw [hsum] at hMW
  have hΨR := actual_weighted_head_marginal ν μ (fun _=>1) Ψ (by simpa using hI)
  simp only [one_mul] at hΨR
  change N*(∫ z,M z ∂(ν.prod μ))=∫ x,rho μ Ψ x ∂ν at hΨR
  have hVR := actual_weighted_head_marginal ν μ (fun _=>1) (headKeptWave δ r s (fun _=>0) Ψ) (by simpa using hV)
  simp only [one_mul] at hVR
  change N*(∫ z,V z ∂(ν.prod μ))=∫ x,rho μ (headKeptWave δ r s (fun _=>0) Ψ) x ∂ν at hVR
  have hVint : Integrable (rho μ (headKeptWave δ r s (fun _=>0) Ψ)) ν := by
    unfold rho
    exact (hV.integral_prod_left).const_mul N
  have hwInt : Integrable (fun x=>a x*rho μ Ψ x) ν := by
    have hh : Integrable (fun z : Position d×Config d n=>a z.1*M z) (ν.prod μ) := by
      simpa only [W,Fin.cons_zero] using hWeighted 0
    have hi := hh.integral_prod_left
    have hEq : (fun x=>N*(∫ Y : Config d n,a x*spinMass (Ψ (Fin.cons x Y)) ∂μ))=
        fun x=>a x*rho μ Ψ x := by
      funext x
      rw [integral_const_mul]
      unfold rho
      ring
    rw [←hEq]
    exact hi.const_mul N
  have hLoss := actual_weighted_head_marginal ν μ a Ψ
    (by simpa only [Fin.cons_zero] using hWeighted (0:Fin (n+1)))
  change N*(∫ z,a z.1*M z ∂(ν.prod μ))=∫ x,a x*rho μ Ψ x ∂ν at hLoss
  have hActual : (∫ x,rho μ Ψ x ∂ν)=∫ x,(s x)^2 ∂ν := by
    rw [hMass]
    exact integral_congr_ae (hDensity.mono fun x h=>h.symm)
  have hCost : (∫ x,a x*rho μ Ψ x ∂ν)=∫ x,(slackB δ (r x) (s x))^2 ∂ν := by
    have hEq : (∫ x,a x*rho μ Ψ x ∂ν)=
        ∫ x,(slackB δ (r x) (s x))^2+((r x)^2-(s x)^2) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hDensity] with x hx
      have hh := (actual_slack_partition_bounds δ (r x) (s x) hδ hδ₁ (hr _) (hs _)).2.2.2.2.2.2.2.2
      dsimp [a]
      rw [←hx]
      nlinarith only [hh]
    have hRS : Integrable (fun x=>(r x)^2-(s x)^2) ν := hR.sub hS
    rw [hEq,integral_add hB hRS,integral_sub hR hS,hMass,sub_self,add_zero]
  rw [integral_sub hS hVint]
  have hscaled := mul_le_mul_of_nonneg_left hMW hN
  rw [mul_sub,hΨR,hVR,hActual,hLoss,hCost] at hscaled
  exact hscaled

#print axioms actual_weighted_head_marginal
#print axioms actual_initial_residual_integrated_mass
end
end LiebFiniteSpinSewing
