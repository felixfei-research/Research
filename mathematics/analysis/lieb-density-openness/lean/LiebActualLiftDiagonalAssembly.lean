import LiebActualTubeIntegratedCosts

/-! The literal scale in (7) and the endpoint norm estimate in
Theorem 1. This assembles the strong diagonal convergence from the
actual residual mass, tube and filler Sobolev interfaces. No assertion
of weak Sobolev chain-rule realization or filler continuity is hidden
in the statements. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_residual_equation7
    (E m0 g0 bm bg wm wg : ℕ→ℝ) (N C : ℝ)
    (hE : ∀ n,0<E n) (hElim : Tendsto E atTop (𝓝 0))
    (hN : 0≤N) (hC : 0≤C)
    (hm0 : ∀ n,0≤m0 n ∧ m0 n≤C*E n)
    (hg0 : Tendsto g0 atTop (𝓝 0))
    (hbm : ∀ n,0≤bm n)
    (hB : Tendsto (fun n=>bm n/(Real.sqrt (Real.sqrt (E n)))^2) atTop (𝓝 0))
    (hbg : Tendsto bg atTop (𝓝 0))
    (hMass : ∀ n,wm n=m0 n+N*bm n)
    (hGrad : ∀ n,0≤wg n ∧ wg n≤g0 n+N*bg n) :
    Tendsto wm atTop (𝓝 0) ∧ Tendsto wg atTop (𝓝 0) ∧
    Tendsto (fun n=>wm n/(Real.sqrt (Real.sqrt (E n)))^2) atTop (𝓝 0) := by
  let ell (n : ℕ) := Real.sqrt (Real.sqrt (E n))
  have hℓ (n) : 0<ell n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hE n))
  have hℓlim : Tendsto ell atTop (𝓝 0) := (actual_slack_scale_rates E hE hElim).2.2.1
  have h0 : Tendsto (fun n=>m0 n/(ell n)^2) atTop (𝓝 0) :=
    actual_scaled_residual_mass_vanishes E m0 C hE hElim hm0
  have hwm : Tendsto (fun n=>wm n/(ell n)^2) atTop (𝓝 0) := by
    have h := h0.add ((tendsto_const_nhds (x:=N)).mul hB)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    rw [hMass n,add_div,mul_div_assoc]
  have hW : Tendsto wm atTop (𝓝 0) := by
    have h := hwm.mul (hℓlim.pow 2)
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [] with n
    exact div_mul_cancel₀ _ (sq_pos_of_pos (hℓ n)).ne'
  have hGL : Tendsto (fun n=>g0 n+N*bg n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hg0.add ((tendsto_const_nhds (x:=N)).mul hbg)
  exact ⟨hW,squeeze_zero (fun n=>(hGrad n).1) (fun n=>(hGrad n).2) hGL,hwm⟩

theorem actual_norm_vanishes_from_square_budget
    {H : Type*} [NormedAddCommGroup H] (u : ℕ→H) (e : ℕ→ℝ)
    (h : ∀ n,‖u n‖^2≤e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp he
  rw [Real.sqrt_zero] at hs
  have hn : Tendsto (fun n=>‖u n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>norm_nonneg _) _ hs
    intro n
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (h n))).mpr (h n)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

theorem actual_filler_norm_diagonal
    {H : Type*} [NormedAddCommGroup H]
    (E wm wg : ℕ→ℝ) (N C : ℝ)
    (hE : ∀ n,0<E n) (hN : 0<N) (hC : 0≤C)
    (hW : Tendsto wm atTop (𝓝 0)) (hG : Tendsto wg atTop (𝓝 0))
    (hScale : Tendsto (fun n=>wm n/(Real.sqrt (Real.sqrt (E n)))^2) atTop (𝓝 0))
    (F : ℕ→H) (hF : ∀ n,‖F n‖^2≤wm n/N+C*(wg n+wm n/(Real.sqrt (Real.sqrt (E n)))^2)) :
    Tendsto F atTop (𝓝 0) := by
  have h := (hW.div_const N).add ((tendsto_const_nhds (x:=C)).mul (hG.add hScale))
  simp only [zero_div,add_zero,mul_zero] at h
  exact actual_norm_vanishes_from_square_budget F _ hF h

theorem actual_sewn_strong_diagonal_limit
    {H : Type*} [NormedAddCommGroup H] (V C F T : ℕ→H) (Ψ : H)
    (hV : Tendsto V atTop (𝓝 Ψ))
    (hC : Tendsto C atTop (𝓝 0))
    (hF : Tendsto F atTop (𝓝 0))
    (hT : ∀ n,T n=V n-C n+F n) :
    Tendsto T atTop (𝓝 Ψ) := by
  have h := (hV.sub hC).add hF
  simp only [sub_zero,add_zero] at h
  rw [show T=(fun n=>V n-C n+F n) from funext hT]
  exact h

theorem actual_continuous_lift_implies_open
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (p : X→S) (T : X×S→X) (hT : Continuous T)
    (hDensity : ∀ x s,p (T (x,s))=s)
    (hFix : ∀ x,T (x,p x)=x) :
    IsOpenMap p := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨x,hx,rfl⟩
  let f : S→X := fun t=>T (x,t)
  have hf : Continuous f := hT.comp (continuous_const.prodMk continuous_id)
  have hMem : p x∈f ⁻¹' U := by simpa [f,hFix] using hx
  have hOpen : IsOpen (f ⁻¹' U) := hf.isOpen_preimage U hU
  apply Filter.mem_of_superset (hOpen.mem_nhds hMem)
  intro t ht
  exact ⟨f t,ht,hDensity x t⟩

theorem actual_parametric_homotopy_lift
    {X S A I : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace A] [TopologicalSpace I]
    (p : X→S) (T : X×S→X) (hT : Continuous T)
    (hDensity : ∀ x s,p (T (x,s))=s)
    (hFix : ∀ x,T (x,p x)=x)
    (f : A→X) (h : A×I→S) (zero : I)
    (hf : Continuous f) (hh : Continuous h) (hStart : ∀ a,h (a,zero)=p (f a)) :
    ∃ H : A×I→X,Continuous H ∧ (∀ a,H (a,zero)=f a) ∧ ∀ q,p (H q)=h q := by
  refine ⟨fun q=>T (f q.1,h q), hT.comp ((hf.comp continuous_fst).prodMk hh),?_,?_⟩
  · intro a
    change T (f a,h (a,zero))=f a
    rw [hStart,hFix]
  · intro q
    exact hDensity _ _

#print axioms actual_residual_equation7
#print axioms actual_norm_vanishes_from_square_budget
#print axioms actual_filler_norm_diagonal
#print axioms actual_sewn_strong_diagonal_limit
#print axioms actual_continuous_lift_implies_open
#print axioms actual_parametric_homotopy_lift
end
end LiebFiniteSpinSewing
