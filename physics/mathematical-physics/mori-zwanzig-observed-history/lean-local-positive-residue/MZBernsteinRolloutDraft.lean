import MZBernsteinMatrixModelDraft

open Set Filter MeasureTheory
open scoped ENNReal Interval Matrix Matrix.Norms.Elementwise Topology BigOperators
namespace MZResidue.Bernstein
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

open FiniteAuxiliary Weighted
variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E →L[ℂ] E)
local notation "asOp" => TimeJet.timeJetToOp

private theorem primal_norm_le_operator (B : Op) : ‖asMatrix B‖≤‖B‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg B)).mpr
  intro i j
  rw [asMatrix_entry]
  refine (PiLp.norm_apply_le _ i).trans ?_
  exact (B.le_opNorm _).trans_eq (by simp)

private theorem approximant_uniform_bound (R : J→Mat) (ω : J→ℂ) (hω : ∀ j,(ω j).re=0)
    (β : ℝ) (hβ : 0≤β) (n : ℕ) (T : ℝ→Op) (t : ℝ) (ht : 0≤t) :
    ‖modelMatrixKernel R ω β n T t‖≤
      (∑ j : J,‖asOp (R j)‖)+(∑ j : Fin (n+1),‖T (bernstein.z j)‖) := by
  unfold modelMatrixKernel
  refine (primal_norm_le_operator _).trans ((norm_add_le _ _).trans ?_)
  apply add_le_add
  · refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hω j,zero_mul,mul_zero,
      sub_zero,Real.exp_zero,one_mul]
    rfl
  · unfold reducedKernel
    obtain ⟨hp,hs⟩ := impulse_mass_nonnegative β t hβ ht n
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp j)]
    have hle := Finset.single_le_sum (f := fun j : Fin (n+1) => impulse β n j t)
      (fun k _ => hp k) (Finset.mem_univ j)
    rw [hs] at hle
    exact mul_le_of_le_one_left (norm_nonneg _) (hle.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) ht)))

private theorem laplaceWeight_integrable (A : ℝ→Mat) (M γ : ℝ)
    (hA : ContinuousOn A (Ici 0)) (hB : ∀ t≥0,‖A t‖≤M*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • A t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      ).continuousOn.smul (hA.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_left (hB t ht.le) (Real.exp_nonneg _)).trans_eq (by
      rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
      ring)

private theorem model_tail_exact (R : J → Mat) (ω : J→ℂ) (β α : ℝ) (n : ℕ)
    (g : ℝ→Op) (K : ℝ→Mat)
    (hmode : ∀ t,asOp (K t)=(∑ j : J,Complex.exp (ω j*(t:ℂ)) • asOp (R j))+g t) :
    let L := modelMatrixKernel R ω β n (logScale β 1 g)
    ∀ t,weight α (fun s => K s-L s) t =
      Real.exp (α*t) • (g t-reducedKernel β n (logScale β 1 g) t) := by
  intro L t
  have he : asOp (K t-L t)=g t-reducedKernel β n (logScale β 1 g) t := by
    rw [map_sub,hmode]
    unfold L modelMatrixKernel
    rw [asMatrix_toOp]
    unfold explicitBernsteinKernel
    dsimp only [Function.comp_apply]
    abel
  unfold weight
  rw [he]
  rfl

/-- Same-model §6.3 rollout in true Euclidean operator norm.
The original causal symbol and M.6 jet estimates are used below,
not an assumed perturbation equation for the finite approximation. -/
theorem same_model_bernstein_rollout (D : Mat) (C K : ℝ→Mat)
    (R : J→Mat) (ω : J→ℂ) (hω : ∀ j,(ω j).re=0)
    (g g₁ g₂ : ℝ→Op) (a γ F₀ F₁ F₂ MC MK : ℝ)
    (hγ : 0<γ) (hMC : 0≤MC)
    (hc : ContinuousOn C (Ici 0)) (hk : Continuous K)
    (hCb : ∀ t≥0,‖C t‖≤MC*Real.exp (-γ*t))
    (hKb : ∀ t≥0,‖K t‖≤MK)
    (hmode : ∀ t,asOp (K t)=(∑ j : J,Complex.exp (ω j*(t:ℂ)) • asOp (R j))+g t)
    (hSym : ∀ z : ℂ,0<z.re → vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+D)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0)
    (hF₀ : 0≤F₀) (hF₁ : 0≤F₁) (hF₂ : 0≤F₂)
    (hd : ∀ t,HasDerivAt g (g₁ t) t) (hd₁ : ∀ t,HasDerivAt g₁ (g₂ t) t)
    (h₀ : ∀ t≥0,‖g t‖≤F₀*Real.exp (-a*t))
    (h₁ : ∀ t≥0,‖g₁ t‖≤F₁*Real.exp (-a*t))
    (h₂ : ∀ t≥0,‖g₂ t‖≤F₂*Real.exp (-a*t))
    (β : ℝ) (hβ : 0<β) (hmargin : 3*β<a) (n : ℕ) (hn : n≠0) :
    let T := logScale β 1 g
    let A := modelGenerator (asOp D) (asOp ∘ R) ω β n T
    let hA := model_generator_complex (asOp D) (asOp ∘ R) ω β n T
    let X := flowMatrix A hA
    let L := modelMatrixKernel R ω β n T
    let H := 2*F₀+3*F₁/β+F₂/β^2
    (∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C (fun s => K s-L s)) X t) ∧
    ∀ α≥0,α<min β γ →
      let q := weightedL1 α C*weightedL1 α (fun s => K s-L s)
      let N := (weightedLInf α C).toReal
      q≤weightedL1 α C*(H/(2*n))*((2*β-α)⁻¹-(3*β-α)⁻¹) ∧
      (q<1 → weightedLInf α X≤ENNReal.ofReal (N/(1-q)) ∧
        weightedLInf α (fun t => X t-C t)≤ENNReal.ofReal (q*N/(1-q))) := by
  intro T A hA X L H
  let E₀ := fun s => K s-L s
  let Z : ℕ → ℝ → Mat := fun k => if k=0 then X else flowMatrixDeriv A hA
  let M : ℕ→ℝ := fun k => if k=0 then 1 else ‖A‖
  obtain ⟨hM,hEntries,hDy,hBy⟩ := matrix_flow_jets A hA
  have hL : Continuous L := model_matrix_kernel_continuous _ _ _ _ _
  have hE : Continuous E₀ := hk.sub hL
  have hx : Continuous X := flowMatrix_continuous A hA
  have hODE (t : ℝ) (ht : 0<t) : Z 1 t=D*X t-forwardMatrix L X t := by
    simpa only [Z,Nat.one_ne_zero,if_false] using actual_matrix_model_ode D R ω β n T t ht.le
  let Q := ‖A‖+1
  have hQ : 0<Q := by positivity
  have hvar : ∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C E₀) X t := by
    apply actual_ordered_variation_from_ode C X K L Z D M (-‖A‖) Q
      (by dsimp [Q]; linarith) (by simp [Z]) (flowMatrix_zero A hA) hM hc hk hL hEntries
      (fun i j t _ => hDy i j t) (fun k hk i j t ht => by simpa only [neg_neg] using hBy k hk i j t ht)
      hODE _ hSym hDet
    intro z hz
    have hr : 0<z.re := hQ.trans hz
    refine ⟨laplaceWeight_integrable C MC γ hc hCb z (add_pos hγ hr),?_,?_⟩
    · exact laplaceWeight_integrable K MK 0 hk.continuousOn
        (fun t ht => by simpa using hKb t ht) z (by simpa)
    · exact laplaceWeight_integrable L _ 0 hL.continuousOn
        (fun t ht => by simpa using approximant_uniform_bound R ω hω β hβ.le n T t ht) z (by simpa)
  refine ⟨hvar,?_⟩
  intro α hα hαmin
  have hαβ := hαmin.trans_le (min_le_left β γ)
  have hαγ := hαmin.trans_le (min_le_right β γ)
  obtain ⟨hCi,hCfinite⟩ := observed_weighted_response_input C MC γ α hMC hαγ hc hCb
  obtain ⟨hEi,hEb⟩ := bernstein_weighted_L1_error β α a F₀ F₁ F₂ n hn g g₁ g₂
    hβ hmargin hαβ hF₀ hF₁ hF₂ hd hd₁ h₀ h₁ h₂
  have heq := model_tail_exact R ω β α n g K hmode
  have hEi' : IntegrableOn (fun t => ‖weight α E₀ t‖) (Ioi 0) := by
    simp_rw [show ∀ t,weight α E₀ t =
      Real.exp (α*t) • (g t-reducedKernel β n T t) from heq]
    exact hEi
  have hEb' : weightedL1 α E₀≤H/(2*n)*((2*β-α)⁻¹-(3*β-α)⁻¹) := by
    unfold weightedL1 causalL1
    simp_rw [show ∀ t,weight α E₀ t =
      Real.exp (α*t) • (g t-reducedKernel β n T t) from heq]
    exact hEb
  refine ⟨?_,?_⟩
  · have hc₀ : 0≤weightedL1 α C := integral_nonneg (fun t => norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hEb' hc₀).trans_eq (by ring)
  · intro hq
    exact (weighted_continuous_variation_bounds α C E₀ X hc hE.continuousOn hx.continuousOn
      (forward_matrix_continuous_positive C E₀ hc hE.continuousOn) hCi hEi' hCfinite hvar hq).2

#print axioms same_model_bernstein_rollout

end MZResidue.Bernstein
