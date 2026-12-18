import FA1FFrontL1Generator
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

/-- A quadratic form of Cauchy–Schwarz for the actual front transition.
No reversibility assumption on its stationary law is used. -/
lemma actual_markov_quad {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (F g : FrontContinuumObs) (x : State) (lam σ : ℝ) :
    0≤ lam^2 * actualFrontOperator hq hQ ht (g*g) x +
        2*lam*σ*(F x*actualFrontOperator hq hQ ht g x -
                   actualFrontOperator hq hQ ht (F*g) x) +
       σ^2 * (actualFrontOperator hq hQ ht (F*F) x-
               2*F x*actualFrontOperator hq hQ ht F x + (F x)^2) := by
  let P := fun f => actualFrontOperator hq hQ ht f
  let obs : FrontContinuumObs := ((lam^2) • (g*g) +
    ((2*lam*σ) • (F x • g - F*g))) +
    (σ^2) • ((F*F) - ((2*F x) • F) + (((F x)^2) • 1))
  have H (y : State) : 0≤obs y := by
    simp only [obs,BoundedContinuousFunction.coe_mul,BoundedContinuousFunction.coe_add,
      BoundedContinuousFunction.coe_sub,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.coe_one,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,smul_eq_mul]
    change 0≤lam^2*(g y*g y)+(2*lam*σ)*(F x*g y-F y*g y) +
      σ^2*(F y*F y-(2*F x)*F y+(F x)^2*1)
    have E : lam^2*(g y*g y)+(2*lam*σ)*(F x*g y-F y*g y) +
      σ^2*(F y*F y-(2*F x)*F y+(F x)^2*1) = (lam*g y+σ*(F x-F y))^2 := by ring
    rw [E]
    exact sq_nonneg _
  have HP := actual_markov_positive hq hQ ht obs H x
  dsimp only [obs] at HP
  simp only [actual_markov_add,actual_markov_smul,actual_markov_sub,actual_markov_one,
    BoundedContinuousFunction.coe_add,BoundedContinuousFunction.coe_sub,
    BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.coe_one,
    Pi.add_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul] at HP
  change 0≤ lam^2 * P (g*g) x + (2*lam*σ)*(F x*P g x-P (F*g) x) +
     σ^2*(P (F*F) x-(2*F x)*P F x+(F x)^2*1) at HP
  simpa only [mul_one] using HP

theorem actual_stationary_asymmetry_bound {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (F g : FrontContinuumObs) {lam : ℝ} (hlam : 0<lam) :
    |(∫ x,F x*actualFrontOperator hq hQ ht g x ∂ρ) - ∫ x,F x*g x ∂ρ| ≤
      lam/2 * (∫ x,(g x)^2 ∂ρ) + (1/lam)*(∫ x,F x*(F x-actualFrontOperator hq hQ ht F x) ∂ρ) := by
  let P := fun f => actualFrontOperator hq hQ ht f
  let G := ∫ x,g x*g x ∂ρ
  let D := (∫ x,F x*P g x ∂ρ) - ∫ x,F x*g x ∂ρ
  let K := ∫ x,F x*(F x-P F x) ∂ρ
  have H (σ : ℝ) : 0≤lam^2*G+2*lam*σ*D+σ^2*(2*K) := by
    let a : FrontContinuumObs := P (g*g)
    let b : FrontContinuumObs := F*P g-P (F*g)
    let c : FrontContinuumObs := P (F*F)-(2:ℝ) • (F*P F)+(F*F)
    have HP (x : State) : 0 ≤ lam^2*a x+(2*lam*σ)*b x+σ^2*c x := by
      have h := actual_markov_quad hq hQ ht F g x lam σ
      simp only [a,b,c,BoundedContinuousFunction.coe_mul,BoundedContinuousFunction.coe_add,
        BoundedContinuousFunction.coe_sub,BoundedContinuousFunction.smul_apply,Pi.add_apply,
        Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
      change 0≤lam^2*P (g*g) x+(2*lam*σ)*(F x*P g x-P (F*g) x) +
        σ^2*(P (F*F) x- (2:ℝ)*(F x*P F x)+F x*F x)
      convert h using 1
      ring
    have H0 : (0 : State → ℝ) ≤ (fun x => lam^2*a x+(2*lam*σ)*b x+σ^2*c x) := HP
    have HI := integral_nonneg H0 (μ:=ρ)
    have hA := (a.integrable ρ).const_mul (lam^2)
    have hB := (b.integrable ρ).const_mul (2*lam*σ)
    have hC := (c.integrable ρ).const_mul (σ^2)
    have hAB : Integrable (fun x => lam^2*a x+(2*lam*σ)*b x) ρ := hA.add hB
    rw [integral_add hAB hC,integral_add hA hB,
      integral_const_mul,integral_const_mul,integral_const_mul] at HI
    have Ea : (∫ x,a x ∂ρ)=G := hρ hq hQ t ht (g*g)
    have Eb : (∫ x,b x ∂ρ)=D := by
      change (∫ x,(F*P g) x-(P (F*g)) x ∂ρ)=_
      rw [integral_sub ((F*P g).integrable ρ) ((P (F*g)).integrable ρ),
        hρ hq hQ t ht (F*g)]
      rfl
    have Ec : (∫ x,c x ∂ρ)=2*K := by
      have h₁ := ((F*P F).integrable ρ).const_mul (2:ℝ)
      have h₂ : Integrable (fun x => (P (F*F)) x-2*(F*P F) x) ρ := ((P (F*F)).integrable ρ).sub h₁
      change (∫ x,(P (F*F)) x-2*(F*P F) x+(F*F) x ∂ρ)=_
      rw [integral_add h₂ ((F*F).integrable ρ), integral_sub ((P (F*F)).integrable ρ) h₁,
        integral_const_mul,hρ hq hQ t ht (F*F)]
      unfold K
      simp_rw [mul_sub]
      change _=2*(∫ x,(F*F) x-(F*P F) x ∂ρ)
      rw [integral_sub ((F*F).integrable ρ) ((F*P F).integrable ρ)]
      ring
    rwa [Ea,Eb,Ec] at HI
  have h1 := H 1
  have h2 := H (-1)
  change |D| ≤ lam/2*(∫ x,(g x)^2 ∂ρ)+(1/lam)*K
  have hg : (∫ x,(g x)^2 ∂ρ)=G := by
    unfold G
    simp_rw [pow_two]
  rw [hg]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0<2*lam by positivity)
    field_simp [hlam.ne']
    nlinarith only [h1]
  · apply le_of_mul_le_mul_left _ (show 0<2*lam by positivity)
    field_simp [hlam.ne']
    nlinarith only [h2]

#print axioms actual_stationary_asymmetry_bound

/-- Genuine nonreversible weighted-stationary transfer for the actual Feller front.
A sequence of bounded cylinders with vanishing literal generator L¹
has asymptotically stationary weighted marginals. -/
theorem actual_stationary_weighted_transfer {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (F : ℕ → FrontContinuumObs) (m : ℕ → ℕ) (hF : ∀ n x, |F n x|≤1)
    (hC : ∀ n, prefixObservable (m n) (F n))
    (hG : Tendsto (fun n=>∫ x,|frontGenerator (m n) q (F n) x| ∂ρ) atTop (𝓝 0))
    (g : FrontContinuumObs) :
    Tendsto (fun n=> |(∫ x,F n x*actualFrontOperator hq hQ ht g x ∂ρ) -
              ∫ x,F n x*g x ∂ρ|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha=>Eventually.of_forall (fun _=>ha.trans_le (abs_nonneg _)),
    fun ε hε=>?_⟩
  let G : ℝ := ∫ x,(g x)^2 ∂ρ
  have hG0 : 0≤G := integral_nonneg (fun x=>sq_nonneg (g x))
  let lam := ε/(1+G)
  have hlam : 0<lam := div_pos hε (by linarith)
  have hLG : lam/2*G < ε/2 := by
    unfold lam
    have h0 : 0<1+G := by linarith
    rw [div_div,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos h0 (by norm_num : (0:ℝ)<2))]
    nlinarith only [hε]
  let P := fun f => actualFrontOperator hq hQ ht f
  have hR : Tendsto (fun n => t * (∫ x,|frontGenerator (m n) q (F n) x| ∂ρ)) atTop (𝓝 0) := by
    simpa using hG.const_mul t
  have hRε : 0 < ε/2*lam := mul_pos (by linarith) hlam
  filter_upwards [hR.eventually_lt_const hRε] with n hn
  have H := actual_stationary_asymmetry_bound hq hQ ht ρ hρ (F n) g hlam
  apply H.trans_lt
  change lam/2*G + 1/lam*(∫ x,F n x*(F n x-P (F n) x) ∂ρ)<ε
  have HC := actual_front_generator_L1_bound (m n) hq hQ ht ρ hρ (F n) (hC n)
  have hK : (∫ x,F n x*(F n x-P (F n) x) ∂ρ) ≤ obsL1 ρ (P (F n)-F n) := by
    have HH (x : State) : F n x*(F n x-P (F n) x)≤|P (F n) x-F n x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF n x)
    exact integral_mono ((F n*(F n-P (F n))).integrable ρ)
      ((obsAbs (P (F n)-F n)).integrable ρ) HH
  have hm := (hK.trans HC).trans_lt hn
  have hk := mul_lt_mul_of_pos_left hm (one_div_pos.mpr hlam)
  have E : 1/lam*(ε/2*lam)=ε/2 := by field_simp
  rw [E] at hk
  linarith only [hLG,hk]

#print axioms actual_stationary_weighted_transfer
end FA1FFront
