import ChargeEigenvalueError
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators InnerProductSpace
namespace CriticalChargeGevrey

variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Only the original Coulomb analytic inputs: weighted reduced inverse and
profile/source norms, exact quasimode recursion and actual eigenpair pairing.
No asymptotic coefficient or error bound is part of the input. -/
structure CoulombBoundBranch (J A W : D→ₗ[ℝ] H)
    (u : ℕ→D) (e : ℕ→ℝ)
    (φ : ℝ→H) (energy : ℝ→ℝ) (w F : ℝ→ℕ→ℝ) (a C S M r : ℝ) : Prop where
  aPos : 0<a
  cPos : 0<C
  sourceConstant : 1≤S
  initialConstant : 1≤M
  thresholdRadius : 0<r
  initialSize : w a 0≤M
  sizeNonnegative : ∀ b j,0≤w b j
  sizeMonotone : ∀ {b c},0<b→b≤c→c≤a→∀ j,w b j≤w c j
  coefficientPairing : ∀ j,e (j+1)=⟪J (u 0),W (u j)⟫_ℝ
  profileEmbedding : ∀ b,0<b→b≤a→∀ j,‖J (u j)‖≤w b j
  WBound : ∀ b,0<b→b≤a→∀ j,‖W (u j)‖≤S*w b j
  forcedNormBound : ∀ b j,0<b→b≤a→
    F b j≤S*w b j+∑ i∈Finset.range j,|e (i+1)| * w b (j-i)
  inverseLoss : ∀ {b c},0<b→b<c→c≤a→∀ j,
    w b (j+1)≤C*((c-b)⁻¹)^2*F c j
  thresholdEquation : A (u 0)=0
  recurrence : ∀ j,A (u (j+1))+W (u j)=∑ k∈Finset.range (j+1),e (k+1) • J (u (j-k))
  thresholdNormalized : ‖J (u 0)‖=1
  boundNormalized : ∀ z,0<z→z≤r→‖φ z‖=1
  boundOverlap : ∀ z,0<z→z≤r→‖φ z-J (u 0)‖≤1/4
  actualEigenEquation : ∀ z,0<z→z≤r→∀ v : D,
    ⟪φ z,A v+z • W v⟫_ℝ = energy z*⟪φ z,J v⟫_ℝ

namespace CoulombBoundBranch
variable {J A W : D→ₗ[ℝ] H} {u : ℕ→D} {e : ℕ→ℝ}
  {φ : ℝ→H} {energy : ℝ→ℝ} {w F : ℝ→ℕ→ℝ} {a C S M r : ℝ}
  (h : CoulombBoundBranch J A W u e φ energy w F a C S M r)
include h

theorem coefficientWeighted (b : ℝ) (hb : 0<b) (hba : b≤a) (j : ℕ) :
    |e (j+1)| ≤ S*w b j := by
  rw [h.coefficientPairing j]
  simpa only [h.thresholdNormalized,one_mul] using
    (abs_real_inner_le_norm (J (u 0)) (W (u j))).trans
      (mul_le_mul_of_nonneg_left (h.WBound b hb hba j) (norm_nonneg _))

noncomputable def scale (a C S M : ℝ) : ℝ := 4*M*(C*(2/a)^2*S)

theorem scale_pos : 0<scale a C S M := by
  have := h.aPos
  have := h.cPos
  have : 0<S := by linarith [h.sourceConstant]
  have : 0<M := by linarith [h.initialConstant]
  unfold scale
  positivity

theorem weight_mem {n j : ℕ} (hn : 0<n) (hj : j≤n) :
    0<weight a n j ∧ weight a n j≤a := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hjR : (j:ℝ)≤n := by exact_mod_cast hj
  have hd : (j:ℝ)/(2*n)≤(1:ℝ)/2 := (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2 (by linarith)
  unfold weight
  exact ⟨mul_pos h.aPos (by linarith),mul_le_of_le_one_right h.aPos.le (sub_le_self _ (by positivity))⟩

theorem profileBudget (n : ℕ) (hn : 0<n) (j : ℕ) (hj : j≤n) :
    w (weight a n j) j ≤ M*(scale a C S M*(n:ℝ)^2)^j :=
  weighted_coulomb_recursion w F e h.aPos h.cPos.le h.sourceConstant h.initialConstant
    h.initialSize h.sizeNonnegative h.sizeMonotone h.coefficientWeighted h.forcedNormBound h.inverseLoss n hn j hj

theorem coefficient_budget (j : ℕ) :
    |e (j+1)| ≤ S*M*(scale a C S M*(Real.exp 1)^2)^j*(j.factorial:ℝ)^2 := by
  rcases j with _|j
  · simpa using (h.coefficientWeighted a h.aPos le_rfl 0).trans
      (mul_le_mul_of_nonneg_left h.initialSize (by linarith [h.sourceConstant]))
  · let n := j+1
    have hn : 0<n := Nat.succ_pos j
    have H₁ := h.weight_mem hn (le_refl n)
    have H₂ := (h.coefficientWeighted _ H₁.1 H₁.2 n).trans
      (mul_le_mul_of_nonneg_left (h.profileBudget n hn n le_rfl) (by linarith [h.sourceConstant]))
    change |e (n+1)|≤_
    refine H₂.trans ?_
    have hSM : 0≤S*M := mul_nonneg (by linarith [h.sourceConstant]) (by linarith [h.initialConstant])
    have hF := mul_le_mul_of_nonneg_left (square_factorial_absorption n)
      (mul_nonneg hSM (pow_nonneg h.scale_pos.le n))
    calc
      S * (M * (scale a C S M * (n:ℝ)^2)^n) =
          (S*M*(scale a C S M)^n)*(n:ℝ)^(2*n) := by rw [mul_pow,pow_mul]; ring
      _ ≤ (S*M*(scale a C S M)^n)*((Real.exp 1)^(2*n)*(n.factorial:ℝ)^2) := hF
      _ = _ := by
        change _=S*M*(scale a C S M*(Real.exp 1)^2)^n*(n.factorial:ℝ)^2
        rw [mul_pow,pow_mul]
        ring

theorem fixed_order_actual_error {z : ℝ} (hz : 0<z) (hr : z≤r) (n : ℕ) (hn : 0<n)
    (hsmall : z*(scale a C S M*(n:ℝ)^2) ≤ 1/(8*M)) :
    |energy z-Quasimode.Λ e z n| ≤
      2*(S*M^2)*z*(4*scale a C S M*(Real.exp 1)^2*z)^n*(n.factorial:ℝ)^2 := by
  let G := scale a C S M*(n:ℝ)^2
  have hG : 0≤G := by unfold G; exact mul_nonneg h.scale_pos.le (sq_nonneg _)
  have hS : 0≤S := by linarith [h.sourceConstant]
  have hM0 : 0≤M := by linarith [h.initialConstant]
  have hNM (j : ℕ) (hj : j≤n) : ‖J (u j)‖≤M*G^j :=
    (h.profileEmbedding _ (h.weight_mem hn hj).1 (h.weight_mem hn hj).2 j).trans (h.profileBudget n hn j hj)
  have hWN (j : ℕ) (hj : j≤n) : ‖W (u j)‖≤ S*(M*G^j) :=
    (h.WBound _ (h.weight_mem hn hj).1 (h.weight_mem hn hj).2 j).trans
      (mul_le_mul_of_nonneg_left (h.profileBudget n hn j hj) hS)
  have hE (j : ℕ) (hj : j≤n) : |e (j+1)|≤S*(M*G^j) :=
    (h.coefficientWeighted _ (h.weight_mem hn hj).1 (h.weight_mem hn hj).2 j).trans
      (mul_le_mul_of_nonneg_left (h.profileBudget n hn j hj) hS)
  refine actual_ground_state_gevrey_remainder J A W u e (φ z) hz.le h.scale_pos.le
    (by positivity : 0≤S*M^2) h.initialConstant n hsmall h.thresholdEquation
    (fun j _=>h.recurrence j) hNM ?_ ?_
    (h.boundNormalized z hz hr) h.thresholdNormalized (h.boundOverlap z hz hr) (h.actualEigenEquation z hz hr)
  · refine (hWN n le_rfl).trans ?_
    have hMm : M≤M^2 := by nlinarith [h.initialConstant]
    have hT := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMm hS) (pow_nonneg hG n)
    nlinarith
  · intro i hi j hj
    have H₃ := mul_le_mul (hE i hi.le) (hNM j hj) (norm_nonneg _) (by positivity)
    exact H₃.trans_eq (by rw [pow_add]; ring)

noncomputable def optimizeScale (a C S M : ℝ) : ℝ :=
  1+(8*M+4*(Real.exp 1)^2)*scale a C S M

noncomputable def optimizeRadius (P : ℝ) : ℝ := (4*Real.sqrt P)⁻¹

theorem optimized_actual_error {z : ℝ} (hz : 0<z) (hr : z≤r) (hunit : z≤1)
    (hsmall : z≤(optimizeRadius (optimizeScale a C S M)/2)^2) :
    let d := optimizeRadius (optimizeScale a C S M)
    let n := ⌊d/Real.sqrt z⌋₊
    0<n ∧ |energy z-Quasimode.Λ e z n| ≤
      2*(S*M^2)*Real.exp (-(Real.log 4*d/2)/Real.sqrt z) := by
  let P := optimizeScale a C S M
  let d := optimizeRadius P
  let t := d/Real.sqrt z
  let n := ⌊t⌋₊
  have hM0 : 0<M := by linarith [h.initialConstant]
  have hS : 0≤S := by linarith [h.sourceConstant]
  have hL := h.scale_pos
  have hP : 0<P := by dsimp [P,optimizeScale]; positivity
  have hSP : 0<Real.sqrt P := Real.sqrt_pos.mpr hP
  have hd : 0<d := by dsimp [d,optimizeRadius]; positivity
  have hsz : 0<Real.sqrt z := Real.sqrt_pos.mpr hz
  have hdsq : P*d^2=1/16 := by
    dsimp [d,optimizeRadius]
    have H := Real.sq_sqrt hP.le
    field_simp
    nlinarith
  have hszle : Real.sqrt z≤d/2 :=
    Real.sqrt_le_iff.mpr ⟨(half_pos hd).le,hsmall⟩
  have ht : 2≤t := (le_div_iff₀ hsz).2 (by linarith)
  have hn : 0<n := (Nat.one_le_floor_iff t).2 (by linarith)
  have hnup : (n:ℝ)≤t := Nat.floor_le (by linarith)
  have hndown : t/2≤(n:ℝ) := by
    have H := Nat.lt_floor_add_one t
    change t < (n:ℝ)+1 at H
    linarith
  have hnsqrt : (n:ℝ)*Real.sqrt z≤d := (le_div_iff₀ hsz).1 hnup
  have hCost : P*z*(n:ℝ)^2≤1/16 := by
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)*Real.sqrt z) hnsqrt 2) hP.le
    rw [mul_pow,Real.sq_sqrt hz.le,hdsq] at H
    nlinarith
  have hLog : 0<Real.log 4 := Real.log_pos (by norm_num)
  have hPL : 8*M*scale a C S M≤P := by
    dsimp [P,optimizeScale]
    nlinarith [mul_nonneg (sq_nonneg (Real.exp 1)) hL.le]
  have hPG : 4*scale a C S M*(Real.exp 1)^2≤P := by
    dsimp [P,optimizeScale]
    nlinarith [mul_nonneg hM0.le hL.le]
  have hConstraint : z*(scale a C S M*(n:ℝ)^2)≤1/(8*M) := by
    apply (le_div_iff₀ (by positivity : 0<8*M)).2
    have H := (mul_le_mul_of_nonneg_right hPL (by positivity : 0≤z*(n:ℝ)^2)).trans
      (show P*(z*(n:ℝ)^2)≤1/16 by linarith)
    nlinarith
  have hActual := h.fixed_order_actual_error hz hr n hn hConstraint
  let B := S*M^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hsmallPower : (4*scale a C S M*(Real.exp 1)^2*z)^n*(n.factorial:ℝ)^2≤(1/4:ℝ)^n := by
    have H : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hN := pow_le_pow_left₀ (by positivity : 0≤(n.factorial:ℝ)) H 2
    have hX : (4*scale a C S M*(Real.exp 1)^2*z)^n≤(P*z)^n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hPG hz.le) _
    calc
      _ ≤ (P*z)^n*((n:ℝ)^n)^2 := mul_le_mul hX hN (by positivity) (by positivity)
      _ = (P*z*(n:ℝ)^2)^n := by simp only [mul_pow,←pow_mul]; rw [Nat.mul_comm n 2]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hCost.trans (by norm_num)) _
  have hPowerExp : (1/4:ℝ)^n≤Real.exp (-(Real.log 4*d/2)/Real.sqrt z) := by
    rw [show (1/4:ℝ)^n=Real.exp (-(n:ℝ)*Real.log 4) by
      rw [neg_mul,←mul_neg,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4),one_div]]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hndown hLog.le
    dsimp [t] at H
    rw [show -(Real.log 4*d/2)/Real.sqrt z= -(d/Real.sqrt z/2*Real.log 4) by ring]
    linarith
  change 0<n ∧ |energy z-Quasimode.Λ e z n|≤_
  refine ⟨hn,hActual.trans ?_⟩
  calc
    _ = (2*B*z)*((4*scale a C S M*(Real.exp 1)^2*z)^n*(n.factorial:ℝ)^2) := by dsimp [B]; ring
    _ ≤ (2*B*z)*(1/4:ℝ)^n := mul_le_mul_of_nonneg_left hsmallPower (by positivity)
    _ ≤ (2*B)*Real.exp (-(Real.log 4*d/2)/Real.sqrt z) :=
      mul_le_mul (by nlinarith [mul_nonneg hB (show 0≤1-z by linarith)]) hPowerExp (by positivity) (by positivity)

end CoulombBoundBranch

end CriticalChargeGevrey
