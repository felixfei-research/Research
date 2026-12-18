import AABExplicit
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped NNReal
open Real
noncomputable section
namespace OnlineTreeControl

def expMajorantQ (x : ℚ) : ℚ := 3 ^ ⌈x⌉₊

theorem expMajorantQ_valid (x : ℚ) : exp (x:ℝ) ≤ (expMajorantQ x:ℝ) := by
  have h : (x:ℝ) ≤ (⌈x⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil x
  have he3 : exp (1:ℝ) ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)
  unfold expMajorantQ
  push_cast
  refine (exp_le_exp.mpr h).trans ?_
  rw [show (⌈x⌉₊:ℝ) = (⌈x⌉₊:ℝ)*1 by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he3 _

def stateCoefficientQ (K : ℕ) (h M : ℚ) : ℚ :=
  explicitLd K M*h*(explicitB K M*h+M)*expMajorantQ (explicitLd K M*h)

def costCoefficientQ (K : ℕ) (h M A : ℚ) : ℚ :=
  h*(explicitLc K M*(stateCoefficientQ K h M+M)+explicitLc K M*explicitB K M*h) +
    A*(K:ℚ)*stateCoefficientQ K h M

def certifiedMeshIndex (K : ℕ) (h M A ε : ℚ) : ℕ :=
  ⌈max (h*M*(2*(K:ℚ)^3+(K:ℚ)^2)) (2*costCoefficientQ K h M A/ε)⌉₊ + 1

def certifiedGridValue (K : ℕ) (h M A ε : ℚ) : ℚ :=
  let N := certifiedMeshIndex K h M A ε
  finiteGridValue K N N (h/N) M A

def certifiedRadius (K : ℕ) (h M A ε : ℚ) : ℚ :=
  costCoefficientQ K h M A / certifiedMeshIndex K h M A ε

set_option maxHeartbeats 1200000 in
theorem effective_rational_control_enclosure (K : ℕ) (h M A ε : ℚ)
    (hh : 0 < h) (hM : 0 < M) (hA : 0 ≤ A) (hε : 0 < ε) :
    let q := certifiedGridValue K h M A ε
    let r := certifiedRadius K h M A ε
    0 ≤ r ∧ 2*r < ε ∧
      ((q-r:ℚ):ℝ) ≤ continuousValue K h M A ∧
        continuousValue K h M A ≤ ((q+r:ℚ):ℝ) := by
  let N := certifiedMeshIndex K h M A ε
  let dt : ℚ := h/N
  have hN : 0 < N := Nat.succ_pos _
  have hNQ : 0 < (N:ℚ) := by exact_mod_cast hN
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hdt : 0 < dt := div_pos hh hNQ
  let X : ℚ := max (h*M*(2*(K:ℚ)^3+(K:ℚ)^2)) (2*costCoefficientQ K h M A/ε)
  have hXN : (⌈X⌉₊:ℚ) < (N:ℚ) := by
    change (⌈X⌉₊:ℚ) < ((⌈X⌉₊+1:ℕ):ℚ)
    rw [Nat.cast_succ]
    exact lt_add_of_pos_right _ (by norm_num)
  have hN1 : h*M*(2*(K:ℚ)^3+(K:ℚ)^2) < N :=
    lt_of_le_of_lt ((le_max_left _ _).trans (Nat.le_ceil X)) hXN
  have hN2 : 2*costCoefficientQ K h M A/ε < N :=
    lt_of_le_of_lt ((le_max_right _ _).trans (Nat.le_ceil X)) hXN
  have hCFLQ : dt*(M*(2*(K:ℚ)^3+(K:ℚ)^2)) ≤ 1 := by
    unfold dt
    rw [div_mul_eq_mul_div]
    exact (div_le_one hNQ).2 (by simpa [mul_assoc] using hN1.le)
  have hCFL : (dt:ℝ)*((M:ℝ)*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1 := by exact_mod_cast hCFLQ
  have hclock : meshTime (dt:ℝ) N = (h:ℝ) := by
    unfold meshTime dt
    push_cast
    field_simp [hNR.ne']
  obtain ⟨L,Lc,B,C,hLe,hLce,hBe,_,hL,hLc,hB,hC⟩ := explicit_control_model K M
  have hh' : 0 ≤ (h:ℝ) := by exact_mod_cast hh.le
  have hM' : 0 ≤ (M:ℝ) := by exact_mod_cast hM.le
  have hA' : 0 ≤ (A:ℝ) := by exact_mod_cast hA
  have hState : ((stateCoefficientQ K h M:ℚ):ℝ) =
    (L:ℝ)*h*((B:ℝ)*h+M)*(expMajorantQ (explicitLd K M*h):ℝ) := by
    unfold stateCoefficientQ
    push_cast
    rw [hLe,hBe]
  have hD : ((costCoefficientQ K h M A:ℚ):ℝ) =
      h*((Lc:ℝ)*((stateCoefficientQ K h M:ℚ):ℝ)+(Lc:ℝ)*M+(Lc:ℝ)*B*h)+
        (A:ℝ)*K*(stateCoefficientQ K h M:ℝ) := by
    unfold costCoefficientQ
    push_cast
    rw [hLce,hBe]
    ring
  have hposS : 0 ≤ (stateCoefficientQ K h M:ℝ) := by
    rw [hState]
    have he := expMajorantQ_valid (explicitLd K M*h)
    have he' := (exp_pos ((explicitLd K M*h:ℚ):ℝ)).le.trans he
    positivity
  have hposD : 0 ≤ (costCoefficientQ K h M A:ℝ) := by rw [hD]; positivity
  have hExp : exp ((L:ℝ)*h) ≤ (expMajorantQ (explicitLd K M*h):ℝ) := by
    rw [hLe]
    exact_mod_cast expMajorantQ_valid (explicitLd K M*h)
  have hS : stateErr L B (dt:ℝ) ((M:ℝ)/N) h ≤ (stateCoefficientQ K h M:ℝ)/(N:ℝ) := by
    rw [hState]
    unfold stateErr dt
    push_cast
    have hm := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (L:ℝ)*h*((B:ℝ)*(h/(N:ℝ))+M/(N:ℝ)) by positivity)
    apply hm.trans_eq
    field_simp [hNR.ne']
  have hErr : costErr K (A:ℝ) L Lc B (dt:ℝ) ((M:ℝ)/N) h ≤
      (costCoefficientQ K h M A:ℝ)/(N:ℝ) := by
    unfold costErr
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_right hS _) Lc.coe_nonneg) _) hh')
      (mul_le_mul_of_nonneg_left hS (by positivity))).trans_eq ?_
    rw [hD]
    unfold dt
    push_cast
    field_simp [hNR.ne']

  have he := finite_enclosure_at_mesh K N N dt M A hdt hM hA hN hCFL L Lc B C hL hLc hB hC
  dsimp only at he
  rw [hclock] at he
  dsimp only
  have hrad : (certifiedRadius K h M A ε:ℝ) = (costCoefficientQ K h M A:ℝ)/(N:ℝ) := by
    simp [certifiedRadius,N]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 0 ≤ (certifiedRadius K h M A ε:ℝ) by rw [hrad]; positivity)
  · unfold certifiedRadius
    change 2*(costCoefficientQ K h M A/(N:ℚ)) < ε
    have hm := (div_lt_iff₀ hε).1 hN2
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hNQ).2 (hm.trans_eq (mul_comm _ _))
  · rw [Rat.cast_sub,Rat.cast_add,hrad]
    change (finiteGridValue K N N dt M A:ℝ)-_ ≤ _ ∧ _ ≤ (finiteGridValue K N N dt M A:ℝ)+_
    exact ⟨(sub_le_sub_left hErr _).trans he.1,he.2.trans (add_le_add_left hErr _)⟩

#print axioms effective_rational_control_enclosure
end OnlineTreeControl
