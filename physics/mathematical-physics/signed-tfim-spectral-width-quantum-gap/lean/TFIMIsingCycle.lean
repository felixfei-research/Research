import TFIMIsingChain
import Mathlib.Data.Matrix.Mul

namespace SignedTFIM
open scoped BigOperators Matrix

noncomputable def bondMatrix (K : ℝ) : Matrix Bool Bool ℝ :=
  fun a b => Real.exp (K*spinValue a*spinValue b)

noncomputable def fieldMatrix (v : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.diagonal (fun a => Real.exp (v*spinValue a))

noncomputable def segmentMatrix (K : ℝ) : List ℝ → Matrix Bool Bool ℝ
  | [] => bondMatrix K
  | v::t => bondMatrix K*fieldMatrix v*segmentMatrix K t

theorem bondMatrix_transpose (K : ℝ) : (bondMatrix K)ᵀ=bondMatrix K := by
  ext a b
  simp only [Matrix.transpose_apply,bondMatrix]
  congr 1
  ring

theorem fieldMatrix_transpose (v : ℝ) : (fieldMatrix v)ᵀ=fieldMatrix v := Matrix.diagonal_transpose _

theorem segmentMatrix_append_single (K : ℝ) (L : List ℝ) (v : ℝ) :
    segmentMatrix K (L++[v]) = segmentMatrix K L * fieldMatrix v * bondMatrix K := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    simp only [List.cons_append,segmentMatrix,ih,Matrix.mul_assoc]

theorem segmentMatrix_reverse (K : ℝ) (L : List ℝ) :
    segmentMatrix K L.reverse = (segmentMatrix K L)ᵀ := by
  induction L with
  | nil => rw [List.reverse_nil,segmentMatrix,bondMatrix_transpose]
  | cons h t ih =>
    rw [List.reverse_cons,segmentMatrix_append_single,ih,segmentMatrix,Matrix.transpose_mul,
      Matrix.transpose_mul,bondMatrix_transpose,fieldMatrix_transpose,Matrix.mul_assoc]

theorem bond_mul_field_apply (K v : ℝ) (a b : Bool) :
    (bondMatrix K*fieldMatrix v) a b = isingStepWeight K v a b := by
  rw [fieldMatrix,Matrix.mul_diagonal,bondMatrix,isingStepWeight,Real.exp_add]

theorem segmentMatrix_apply_pos (K : ℝ) (L : List ℝ) (a b : Bool) :
    0 < segmentMatrix K L a b := by
  induction L generalizing a with
  | nil => exact Real.exp_pos _
  | cons v t ih =>
    rw [segmentMatrix,Matrix.mul_apply,Fintype.sum_bool]
    simp only [bond_mul_field_apply]
    exact add_pos (mul_pos (Real.exp_pos _) (ih _)) (mul_pos (Real.exp_pos _) (ih _))


theorem segmentMatrix_cons_entry (K v : ℝ) (L : List ℝ) (a b : Bool) :
    segmentMatrix K (v::L) a b =
      ∑ z : Bool, isingStepWeight K v a z * segmentMatrix K L z b := by
  rw [segmentMatrix, Matrix.mul_apply]
  simp only [bond_mul_field_apply]

theorem isingPathZ_fixedRight (K : ℝ) (L : List ℝ) (a b : Bool) :
    isingPathZ K (fun x => bondMatrix K x b) L a=segmentMatrix K L a b := by
  induction L generalizing a with
  | nil => rfl
  | cons h t ih => simp only [isingPathZ,segmentMatrix_cons_entry,ih]

def terminalSelect (R : Bool → ℝ) (a : Bool) : ℝ := if a then R a else 0

theorem isingPathZLastPlus_eq (K : ℝ) (R : Bool → ℝ) (L : List ℝ) (a : Bool) :
    isingPathZLastPlus K R L a=isingPathZ K (terminalSelect R) L a := by
  induction L generalizing a with
  | nil => rfl
  | cons v t ih => simp only [isingPathZLastPlus,isingPathZ,ih]

theorem endpointWeight (K : ℝ) (L : List ℝ) (f : ℝ) (R : Bool → ℝ) (a : Bool) :
    isingPathZ K R (L++[f]) a = ∑ b : Bool, segmentMatrix K L a b * Real.exp (f*spinValue b)*R b := by
  induction L generalizing a with
  | nil =>
    simp only [List.nil_append,isingPathZ,segmentMatrix,isingStepWeight,bondMatrix,Real.exp_add]
  | cons h t ih =>
    simp only [List.cons_append,isingPathZ,segmentMatrix_cons_entry,ih]
    rw [show (∑ x : Bool, isingStepWeight K h a x *
      ∑ b : Bool, segmentMatrix K t x b * Real.exp (f*spinValue b) * R b) =
        ∑ x : Bool, ∑ b : Bool, isingStepWeight K h a x *
          (segmentMatrix K t x b * Real.exp (f*spinValue b) * R b) by
      simp only [Finset.mul_sum], Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Plus probability at the distinguished interior site in a fixed-endpoint Gibbs chain. -/
noncomputable def interiorPlus (K f : ℝ) (L R : List ℝ) (a b : Bool) : ℝ :=
  let w := fun s => segmentMatrix K L a s*Real.exp (f*spinValue s)*segmentMatrix K R s b
  w true/(∑ s, w s)

theorem interiorPlus_split (K f : ℝ) (L R : List ℝ) (a b : Bool) :
    interiorPlus K f L R a b =
      isingPathSplitPlus K (fun x => bondMatrix K x b) (L++[f]) R a := by
  unfold interiorPlus isingPathSplitPlus
  rw [isingPathZ_append,isingPathZLastPlus_eq,endpointWeight,endpointWeight]
  simp only [terminalSelect,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mul_zero,add_zero,
    isingPathZ_fixedRight]

theorem interiorPlus_endpointReversal (K f : ℝ) (L R : List ℝ) (a b : Bool) :
    interiorPlus K f L R a b = interiorPlus K f R.reverse L.reverse b a := by
  unfold interiorPlus
  simp only [segmentMatrix_reverse,Matrix.transpose_apply]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem interiorPlus_leftBoundary_forgetting (K f : ℝ) (hK : 0 ≤ K) (L R : List ℝ) (b : Bool) :
    |interiorPlus K f L R true b-interiorPlus K f L R false b| ≤
      (Real.tanh K)^(L.length+1) := by
  simp only [interiorPlus_split]
  simpa using isingPath_splitMarginal_leftBoundary_forgetting K hK (fun x => bondMatrix K x b)
    (fun _ => Real.exp_pos _) (L++[f]) R

theorem interiorPlus_rightBoundary_forgetting (K f : ℝ) (hK : 0 ≤ K) (L R : List ℝ) (a : Bool) :
    |interiorPlus K f L R a true-interiorPlus K f L R a false| ≤
      (Real.tanh K)^(R.length+1) := by
  rw [interiorPlus_endpointReversal K f L R a true,interiorPlus_endpointReversal K f L R a false]
  simpa using interiorPlus_leftBoundary_forgetting K f hK R.reverse L.reverse a

/-- Fixing one spin of a cycle fixes both endpoints to that spin. This is the actual
    two-arc covariance bound with arbitrary interior fields L, f, R. -/
theorem fixedSiteCycleCovariance_twoArcs (K f : ℝ) (hK : 0 ≤ K) (L R : List ℝ)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |4*p*(1-p)*(interiorPlus K f L R true true-interiorPlus K f L R false false)| ≤
      (Real.tanh K)^(L.length+1)+(Real.tanh K)^(R.length+1) := by
  exact binaryCycleCovariance_bound p _ _ (interiorPlus K f L R false true) _ _ hp
    (interiorPlus_leftBoundary_forgetting K f hK L R true)
    (interiorPlus_rightBoundary_forgetting K f hK L R false)


noncomputable def cycleJointWeight (K f₀ f₁ : ℝ) (L R : List ℝ) (a b : Bool) : ℝ :=
    Real.exp (f₀*spinValue a) *
      (segmentMatrix K L a b * Real.exp (f₁*spinValue b)*segmentMatrix K R b a)

theorem cycleJointWeight_pos (K f₀ f₁ : ℝ) (L R : List ℝ) (a b : Bool) :
    0 < cycleJointWeight K f₀ f₁ L R a b := by
  unfold cycleJointWeight
  exact mul_pos (Real.exp_pos _) (mul_pos
    (mul_pos (segmentMatrix_apply_pos K L a b) (Real.exp_pos _)) (segmentMatrix_apply_pos K R b a))

def pairNormalizer (w : Bool → Bool → ℝ) := w true true+w true false+w false true+w false false

noncomputable def plusFirst (w : Bool → Bool → ℝ) := (w true true+w true false)/pairNormalizer w

noncomputable def binaryPairCovariance (w : Bool → Bool → ℝ) :=
  (w true true-w true false-w false true+w false false)/pairNormalizer w -
  ((w true true+w true false-w false true-w false false)/pairNormalizer w) *
  ((w true true+w false true-w true false-w false false)/pairNormalizer w)

theorem binaryPairCovariance_eq_conditional (w : Bool → Bool → ℝ) (hw : ∀ a b, 0 < w a b) :
    binaryPairCovariance w =
      4*plusFirst w*(1-plusFirst w)*
        (w true true/(w true true+w true false)-w false true/(w false true+w false false)) := by
  have H (a : Bool) : 0 < w a true+w a false := add_pos (hw _ _) (hw _ _)
  have h : 0 < pairNormalizer w := by unfold pairNormalizer; linarith [hw true true,hw true false,hw false true,hw false false]
  unfold binaryPairCovariance plusFirst
  field_simp [(H true).ne',(H false).ne',h.ne']
  unfold pairNormalizer
  ring

theorem cycleRowConditional (K f₀ f₁ : ℝ) (L R : List ℝ) (a : Bool) :
    cycleJointWeight K f₀ f₁ L R a true/(cycleJointWeight K f₀ f₁ L R a true+
       cycleJointWeight K f₀ f₁ L R a false) = interiorPlus K f₁ L R a a := by
  unfold cycleJointWeight interiorPlus
  dsimp only
  rw [Fintype.sum_bool,← mul_add]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

theorem cycleJointCovariance_twoArcs (K f₀ f₁ : ℝ) (hK : 0 ≤ K) (L R : List ℝ) :
    |binaryPairCovariance (cycleJointWeight K f₀ f₁ L R)| ≤
      (Real.tanh K)^(L.length+1)+(Real.tanh K)^(R.length+1) := by
  let w := cycleJointWeight K f₀ f₁ L R
  have hw := cycleJointWeight_pos K f₀ f₁ L R
  change |binaryPairCovariance w| ≤ _
  rw [binaryPairCovariance_eq_conditional w hw]
  have q (a : Bool) : w a true/(w a true+w a false) = interiorPlus K f₁ L R a a :=
    cycleRowConditional K f₀ f₁ L R a
  rw [q true,q false]
  apply fixedSiteCycleCovariance_twoArcs K f₁ hK L R
  have h : 0 < pairNormalizer w := by unfold pairNormalizer; linarith [hw true true,hw true false,hw false true,hw false false]
  unfold plusFirst
  refine ⟨div_nonneg (add_nonneg (hw true true).le (hw true false).le) h.le,(div_le_iff₀ h).mpr ?_⟩
  unfold pairNormalizer
  linarith [hw false true,hw false false]

theorem trotterCycleJointCovariance_bound (B η δ f₀ f₁ : ℝ)
    (hη : 0 < η) (hB : η ≤ B) (hδ : 0 < δ) (L R : List ℝ) :
    |binaryPairCovariance (cycleJointWeight (trotterTimeCoupling (B*δ)) f₀ f₁ L R)| ≤
      Real.exp (-2*η*((L.length+1 : ℕ)*δ))+
      Real.exp (-2*η*((R.length+1 : ℕ)*δ)) := by
  obtain ⟨hk,ht⟩ := trotterTimeCoupling_exact_contraction (B*δ) (mul_pos (hη.trans_le hB) hδ)
  have H := cycleJointCovariance_twoArcs _ f₀ f₁ hk L R
  rw [ht] at H
  apply H.trans
  have hh : Real.exp (-2*(B*δ)) ≤ Real.exp (-2*(η*δ)) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hB hδ.le])
  have hc (x : ℕ) : (Real.exp (-2*(B*δ)))^x ≤ Real.exp (-2*η*(x*δ)) := by
    calc
      _ ≤ (Real.exp (-2*(η*δ)))^x := pow_le_pow_left₀ (Real.exp_pos _).le hh _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact add_le_add (hc _) (hc _)


theorem segmentMatrix_append_midpoint (K f : ℝ) (L R : List ℝ) :
    segmentMatrix K (L++f::R)=segmentMatrix K L*fieldMatrix f*segmentMatrix K R := by
  induction L with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,segmentMatrix,ih,Matrix.mul_assoc]

theorem cycleJointWeight_marginal (K f₀ f₁ : ℝ) (L R : List ℝ) (a : Bool) :
    (∑ b, cycleJointWeight K f₀ f₁ L R a b) =
      (fieldMatrix f₀ * segmentMatrix K (L++f₁::R)) a a := by
  simp only [cycleJointWeight,← Finset.mul_sum,fieldMatrix,Matrix.diagonal_mul,segmentMatrix_append_midpoint]
  congr 1
  conv_rhs => rw [Matrix.mul_apply]; enter [2,j]; rw [Matrix.mul_diagonal]

#print axioms cycleJointWeight_marginal
#print axioms trotterCycleJointCovariance_bound
#print axioms fixedSiteCycleCovariance_twoArcs
end SignedTFIM
