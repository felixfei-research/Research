import NeutralFrohlichActualShiftedFieldBound

/-! The two actual short-field costs of Eq. (4.3), with explicit Young
constants. The resulting pointwise cost bound is integrated separately;
the commutator identity itself is an integrated weak-form input. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram

section Local
variable {Y E ι : Type*} [MeasurableSpace Y] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

def commutatorCost (μ : Measure Y) (lam : ℝ) (p : ι → Fin 3 → E)
    (h : ι → Fin 3 → Y → ℝ) (g : Y → E) (bd : ι → Fin 3 → E) : ℝ :=
  ∑ i, ∑ l, 2*lam*‖p i l‖*‖actualSmear μ (h i l) g+bd i l‖

def localKinetic (p : ι → Fin 3 → E) : ℝ := ∑ i, ∑ l, ‖p i l‖^2

def shiftedNumber (μ : Measure Y) (g : Y → E) : ℝ := ∫ y, ‖g y‖^2 ∂μ

/-- Eq. (4.3) commutator cost from the actual short-field smearings. -/
theorem actual_commutator_cost_bound (μ : Measure Y) (s : ι → Set Y)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → Y → ℝ) (g : Y → E) (bd : ι → Fin 3 → E) (ψ : E)
    (p : ι → Fin 3 → E) (lam C : ℝ)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 μ) (hg : MemLp g 2 μ)
    (hC : 0 ≤ C)
    (htrace : ∀ i, ∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ) ≤ C)
    (hCCR : ∀ i l, ‖bd i l‖^2 = ‖actualSmear μ (h i l) g‖^2 +
      (∫ y, ‖h i l y‖^2 ∂μ)*‖ψ‖^2) :
    commutatorCost μ lam p h g bd ≤
      localKinetic p/4+16*lam^2*C*shiftedNumber μ g+
        8*lam^2*C*(Fintype.card ι:ℝ)*‖ψ‖^2 := by
  classical
  have hb := actual_field_gram_CCR_bound μ s hs hd h g bd ψ hzero hh hg C hC htrace hCCR
  have hYoung (i : ι) (l : Fin 3) :
      2*lam*‖p i l‖*‖actualSmear μ (h i l) g+bd i l‖ ≤
      ‖p i l‖^2/4+4*lam^2*‖actualSmear μ (h i l) g+bd i l‖^2 := by
    nlinarith [sq_nonneg (‖p i l‖/2-2*lam*‖actualSmear μ (h i l) g+bd i l‖)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun l _ => hYoung i l)
  unfold commutatorCost localKinetic shiftedNumber
  calc
    _ ≤ ∑ i, ∑ l, (‖p i l‖^2/4+4*lam^2*‖actualSmear μ (h i l) g+bd i l‖^2) := hsum
    _ = (∑ i, ∑ l, ‖p i l‖^2)/4+
        4*lam^2*(∑ i, ∑ l, ‖actualSmear μ (h i l) g+bd i l‖^2) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := by
      have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*lam^2 by positivity)
      linarith

def residualCost (μ : Measure Y) (lam : ℝ) (ψ : E) (r : ι → Y → ℝ)
    (g : Y → E) : ℝ := 2*lam*‖ψ‖*‖actualSmear μ (fun y => ∑ i, r i y) g‖

/-- Only the annihilation expectation enters the residual: no vacuum
term. The trace W is the sum of the individual residual square integrals. -/
theorem actual_residual_cost_bound (μ : Measure Y) (s : ι → Set Y)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (r : ι → Y → ℝ)
    (hr : ∀ i y, y ∉ s i → r i y = 0) (hLp : ∀ i, MemLp (r i) 2 μ)
    (g : Y → E) (hg : MemLp g 2 μ) (ψ : E) (lam W : ℝ)
    (hlam : 0 ≤ lam) (hW : 0 ≤ W)
    (hWbound : (∑ i, ∫ y, ‖r i y‖^2 ∂μ) ≤ W) :
    residualCost μ lam ψ r g ≤ shiftedNumber μ g/4+4*lam^2*W*‖ψ‖^2 := by
  have hG : 0 ≤ shiftedNumber μ g := integral_nonneg fun y => sq_nonneg _
  have hs := actual_residual_smear_sq_bound μ s hd r hr hLp g hg
  have hS : ‖actualSmear μ (fun y => ∑ i, r i y) g‖^2 ≤ W*shiftedNumber μ g :=
    hs.trans (mul_le_mul_of_nonneg_right hWbound hG)
  have hsqrt : ‖actualSmear μ (fun y => ∑ i, r i y) g‖ ≤ √W * √(shiftedNumber μ g) := by
    have h1 := Real.sq_sqrt hW
    have h2 := Real.sq_sqrt hG
    have hsq : ‖actualSmear μ (fun y => ∑ i, r i y) g‖^2 ≤
        (√W * √(shiftedNumber μ g))^2 := by rw [mul_pow,h1,h2]; exact hS
    exact le_of_sq_le_sq hsq (by positivity)
  unfold residualCost
  calc
    _ ≤ 2*lam*‖ψ‖*(√W * √(shiftedNumber μ g)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ _ := by
      have h := sq_nonneg (√(shiftedNumber μ g)/2-2*lam*‖ψ‖*√W)
      have h1 := Real.sq_sqrt hG
      have h2 := Real.sq_sqrt hW
      calc
        _ ≤ (√(shiftedNumber μ g))^2/4+
            4*lam^2*‖ψ‖^2*(√W)^2 := by nlinarith only [h]
        _ = _ := by rw [h1,h2]; ring

end Local

/-- Full Eq. (4.4) assembly with the exact relative coupling cap. Outer
physical integration has already converted the unnormalized masses
to the normalized configuration expectation Rcost. Inputs are the
exact weak-form identities/bounds and the just-proved local
commutator/residual bounds, not Eq. (4.4) itself. -/
theorem neutral_shifted_bound_assembly
    (α R T G N Rcost H Comm Res scalar C_h C_r C_s C : ℝ)
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hN : 0 ≤ N) (hG : 0 ≤ G) (hRcost : 0 ≤ Rcost)
    (hCh : 0 ≤ C_h) (hCr : 0 ≤ C_r) (hCs : 0 ≤ C_s)
    (hC1 : 16*C_h ≤ C) (hC2 : 4*C_r+C_s ≤ C)
    (hcap : C*α*R ≤ 1/4)
    (hComm : |Comm| ≤ T/4+16*α*C_h*R*G+8*α*C_h*R*N)
    (hRes : |Res| ≤ G/4+4*α*C_r*Rcost)
    (hScalar : |scalar| ≤ C_s*α*Rcost)
    (hExact : H = T+G-Comm+Res+scalar) :
    (3/4:ℝ)*T+(1/2:ℝ)*G-C*α*Rcost-C*α*R*N ≤ H := by
  have hCG : 16*α*C_h*R*G ≤ G/4 := by
    have h1 := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ α*R by positivity)
    have h2 : 16*α*C_h*R ≤ (1/4:ℝ) := by linarith only [h1,hcap]
    have h3 := mul_le_mul_of_nonneg_right h2 hG
    linarith only [h3]
  have hCN : 8*α*C_h*R*N ≤ C*α*R*N := by
    have h1 : 8*C_h ≤ C := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ α*R*N by positivity)
    linarith only [h2]
  have hCR : 4*α*C_r*Rcost+C_s*α*Rcost ≤ C*α*Rcost := by
    have h1 := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ α*Rcost by positivity)
    linarith only [h1]
  have hc := (abs_le.mp hComm).2
  have hr := (abs_le.mp hRes).1
  have hs := (abs_le.mp hScalar).1
  linarith only [hc,hr,hs,hCG,hCN,hCR,hExact]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_commutator_cost_bound
#print axioms NeutralFrohlichGram.actual_residual_cost_bound
#print axioms NeutralFrohlichGram.neutral_shifted_bound_assembly

