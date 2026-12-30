import ASEPGenericMartingaleCompensatedStepIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepCompensatedCharacteristicRow {Ω:Type*} (x d:ℕ→Ω→ℝ) (n:ℕ) (a:Ω):ℂ:=
  asepCharacteristicPhase (∑k∈Finset.range n,x k a)*Complex.exp ((∑k∈Finset.range n,d k a:ℝ):ℂ)

theorem asepCompensatedCharacteristicRowStep {Ω:Type*} (x d:ℕ→Ω→ℝ) (n:ℕ) (a:Ω):
    asepCompensatedCharacteristicRow x d (n+1) a-asepCompensatedCharacteristicRow x d n a=
      asepCompensatedCharacteristicRow x d n a*asepCompensatedCharacteristicStep (x n a) (d n a):=by
  unfold asepCompensatedCharacteristicRow asepCompensatedCharacteristicStep
  rw [Finset.sum_range_succ,Finset.sum_range_succ,asepCharacteristicPhaseAdd,Complex.ofReal_add,Complex.exp_add]
  ring

theorem asepCompensatedCharacteristicRowNorm {Ω:Type*} (x d:ℕ→Ω→ℝ) (n:ℕ) (a:Ω):
    ‖asepCompensatedCharacteristicRow x d n a‖=Real.exp (∑k∈Finset.range n,d k a):=by
  unfold asepCompensatedCharacteristicRow
  rw [norm_mul,asepCharacteristicPhaseNorm,one_mul,Complex.norm_exp_ofReal]

theorem asepGenericCompensatedRowError {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (x d:ℕ→Ω→ℝ) (n:ℕ) (B:ℝ) (hB:0≤B)
    (past:ℕ→MeasurableSpace Ω) (hpast:∀k,past k≤‹MeasurableSpace Ω›)
    (hx:∀k<n,Integrable (x k) μ) (hd:∀k<n,Integrable (d k) μ)
    (hx2:∀k<n,Integrable (fun a=>(x k a)^2) μ)
    (herr:∀k<n,Integrable (fun a=>4*|x k a|^3+4*d k a*|x k a|+(d k a)^2) μ)
    (hd0:∀k<n,∀ᵐa∂μ,0≤d k a∧d k a≤1)
    (hMean:∀k<n,∀A:Set Ω,@MeasurableSet Ω (past k) A→∫a in A,x k a ∂μ=0)
    (hVar:∀k<n,∀A:Set Ω,@MeasurableSet Ω (past k) A→∫a in A,d k a-(x k a)^2/2 ∂μ=0)
    (hF:∀k≤n,@StronglyMeasurable Ω ℂ _ (past k) (asepCompensatedCharacteristicRow x d k))
    (hSum:∀k≤n,∀ᵐa∂μ,∑j∈Finset.range k,d j a≤B):
    ‖(∫a,asepCompensatedCharacteristicRow x d n a ∂μ)-1‖≤
      Real.exp B*∑k∈Finset.range n,∫a,4*|x k a|^3+4*d k a*|x k a|+(d k a)^2 ∂μ:=by
  let F:=asepCompensatedCharacteristicRow x d
  have hbound(k:ℕ) (hk:k≤n):∀ᵐa∂μ,‖F k a‖≤Real.exp B:=
    (hSum k hk).mono fun a ha=>by rw [asepCompensatedCharacteristicRowNorm];exact Real.exp_le_exp.mpr ha
  have hI(k:ℕ) (hk:k≤n):Integrable (F k) μ:=Integrable.of_bound ((hF k hk).mono (hpast k)).aestronglyMeasurable _ (hbound k hk)
  have H(k:ℕ) (hk:k<n):
      ‖(∫a,F (k+1) a ∂μ)-(∫a,F k a ∂μ)‖≤Real.exp B*(∫a,4*|x k a|^3+4*d k a*|x k a|+(d k a)^2 ∂μ):=by
    rw [←integral_sub (hI (k+1) (Nat.succ_le_of_lt hk)) (hI k hk.le)]
    change ‖∫a,asepCompensatedCharacteristicRow x d (k+1) a-asepCompensatedCharacteristicRow x d k a ∂μ‖≤_
    simp_rw [asepCompensatedCharacteristicRowStep]
    exact asepGenericCompensatedStepIntegralBound (hpast k) μ (x k) (d k) (hx k hk) (hd k hk) (hx2 k hk) (herr k hk)
      (hd0 k hk) (hMean k hk) (hVar k hk) (F k) (hF k hk.le) _ (Real.exp_nonneg _) (hbound k hk.le)
  have H0:(∫a,F 0 a ∂μ)=1:=by simp [F,asepCompensatedCharacteristicRow,asepCharacteristicPhase,integral_const]
  have Hsum(k:ℕ) (hk:k≤n):
      ‖(∫a,F k a ∂μ)-1‖≤Real.exp B*∑j∈Finset.range k,∫a,4*|x j a|^3+4*d j a*|x j a|+(d j a)^2 ∂μ:=by
    induction k with
    | zero=>simp [H0]
    | succ k ih=>
      have hkn:k<n:=Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ,mul_add]
      have he:(∫a,F (k+1) a ∂μ)-1=((∫a,F (k+1) a ∂μ)-(∫a,F k a ∂μ))+((∫a,F k a ∂μ)-1):=by ring
      rw [he]
      exact (norm_add_le _ _).trans (by rw [add_comm];exact add_le_add (ih hkn.le) (H k hkn))
  exact Hsum n le_rfl

#print axioms asepCompensatedCharacteristicRowStep
#print axioms asepCompensatedCharacteristicRowNorm
#print axioms asepGenericCompensatedRowError
end
end ASEPTwoPin
