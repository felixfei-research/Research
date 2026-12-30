import ASEP1DActualRankJointCharacteristicReal
import ASEPGenericMartingaleCompensatedRow
open Classical Finset BigOperators MeasureTheory Set Filter Topology ProbabilityTheory ENNReal
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem genericCompensatedRowInitialError {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (x d:ℕ→Ω→ℝ) (n:ℕ) (B:ℝ) (hB:0≤B)
    (past:ℕ→MeasurableSpace Ω) (hpast:∀k,past k≤‹MeasurableSpace Ω›)
    (hx:∀k<n,Integrable (x k) μ) (hd:∀k<n,Integrable (d k) μ)
    (hx2:∀k<n,Integrable (fun a=>(x k a)^2) μ)
    (herr:∀k<n,Integrable (fun a=>4*|x k a|^3+4*d k a*|x k a|+(d k a)^2) μ)
    (hd0:∀k<n,∀ᵐa∂μ,0≤d k a∧d k a≤1)
    (hMean:∀k<n,∀A:Set Ω,@MeasurableSet Ω (past k) A→∫a in A,x k a ∂μ=0)
    (hVar:∀k<n,∀A:Set Ω,@MeasurableSet Ω (past k) A→∫a in A,d k a-(x k a)^2/2 ∂μ=0)
    (hF:∀k≤n,@StronglyMeasurable Ω ℂ _ (past k) (asepCompensatedCharacteristicRow x d k))
    (Z:Ω→ℂ) (hZ:∀k,@StronglyMeasurable Ω ℂ _ (past k) Z) (hZn:∀ᵐa∂μ,‖Z a‖≤1)
    (hSum:∀k≤n,∀ᵐa∂μ,∑j∈Finset.range k,d j a≤B):
    ‖(∫a,Z a*asepCompensatedCharacteristicRow x d n a ∂μ)-(∫a,Z a∂μ)‖≤
      Real.exp B*∑k∈Finset.range n,∫a,4*|x k a|^3+4*d k a*|x k a|+(d k a)^2 ∂μ:=by
  let F:=fun k a=>Z a*asepCompensatedCharacteristicRow x d k a
  have hFm(k:ℕ)(hk:k≤n):@StronglyMeasurable Ω ℂ _ (past k) (F k):=(hZ k).mul (hF k hk)
  have hbound(k:ℕ) (hk:k≤n):∀ᵐa∂μ,‖F k a‖≤Real.exp B:=
    by
      filter_upwards [hSum k hk,hZn] with a ha hz
      unfold F
      rw [norm_mul,asepCompensatedCharacteristicRowNorm]
      exact (mul_le_mul hz (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hI(k:ℕ) (hk:k≤n):Integrable (F k) μ:=Integrable.of_bound ((hFm k hk).mono (hpast k)).aestronglyMeasurable _ (hbound k hk)
  have H(k:ℕ) (hk:k<n):
      ‖(∫a,F (k+1) a ∂μ)-(∫a,F k a ∂μ)‖≤Real.exp B*(∫a,4*|x k a|^3+4*d k a*|x k a|+(d k a)^2 ∂μ):=by
    rw [←integral_sub (hI (k+1) (Nat.succ_le_of_lt hk)) (hI k hk.le)]
    have he:∀a,F (k+1) a-F k a=F k a*asepCompensatedCharacteristicStep (x k a) (d k a):=by
      intro a;unfold F
      rw [←mul_sub,asepCompensatedCharacteristicRowStep];ring
    simp_rw [he]
    exact asepGenericCompensatedStepIntegralBound (hpast k) μ (x k) (d k) (hx k hk) (hd k hk) (hx2 k hk) (herr k hk)
      (hd0 k hk) (hMean k hk) (hVar k hk) (F k) (hFm k hk.le) _ (Real.exp_nonneg _) (hbound k hk.le)
  have H0:(∫a,F 0 a ∂μ)=∫a,Z a∂μ:=by simp [F,asepCompensatedCharacteristicRow,asepCharacteristicPhase]
  have Hsum(k:ℕ) (hk:k≤n):
      ‖(∫a,F k a ∂μ)-(∫a,Z a∂μ)‖≤Real.exp B*∑j∈Finset.range k,∫a,4*|x j a|^3+4*d j a*|x j a|+(d j a)^2 ∂μ:=by
    induction k with
    | zero=>simp [H0]
    | succ k ih=>
      have hkn:k<n:=Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ,mul_add]
      have he:(∫a,F (k+1) a ∂μ)-(∫a,Z a∂μ)=((∫a,F (k+1) a ∂μ)-(∫a,F k a ∂μ))+((∫a,F k a ∂μ)-(∫a,Z a∂μ)):=by ring
      rw [he]
      exact (norm_add_le _ _).trans (by rw [add_comm];exact add_le_add (ih hkn.le) (H k hkn))
  exact Hsum n le_rfl

#print axioms genericCompensatedRowInitialError
end
end ASEP1D
