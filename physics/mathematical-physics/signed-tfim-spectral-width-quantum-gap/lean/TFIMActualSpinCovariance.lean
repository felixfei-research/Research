import TFIMIsingCycle
import TFIMCycleCoercivity

namespace SignedTFIM
open scoped Matrix BigOperators Topology
open Filter

def clockwiseInterior {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (k : ZMod M) (n : ℕ) : List ℝ :=
  List.ofFn (fun a : Fin n => f (k+((a.val+1 : ℕ) : ZMod M)))

noncomputable def cycleOneWeight {M : ℕ} [NeZero M]
    (K : ℝ) (f : ZMod M → ℝ) (k : ZMod M) (a : Bool) :=
  Real.exp (f k*spinValue a)*segmentMatrix K (clockwiseInterior f k (M-1)) a a

noncomputable def cycleVariance {M : ℕ} [NeZero M]
    (K : ℝ) (f : ZMod M → ℝ) (k : ZMod M) :=
  let p := cycleOneWeight K f k true/(cycleOneWeight K f k true+cycleOneWeight K f k false)
  4*p*(1-p)

noncomputable def cycleSpinCovariance {M : ℕ} [NeZero M]
    (K : ℝ) (f : ZMod M → ℝ) (k j : ZMod M) : ℝ :=
  if k=j then cycleVariance K f k else
  binaryPairCovariance (cycleJointWeight K (f k) (f j)
    (clockwiseInterior f k ((j-k).val-1)) (clockwiseInterior f j ((k-j).val-1)))

theorem covPair_transpose (w : Bool → Bool → ℝ) :
    binaryPairCovariance (fun a b => w b a)=binaryPairCovariance w := by
  unfold binaryPairCovariance pairNormalizer
  rw [show w true true+w false true+w true false+w false false =
    w true true+w true false+w false true+w false false by ring]
  rw [show w true true-w false true-w true false+w false false =
    w true true-w true false-w false true+w false false by ring]
  ring

theorem swap_cycleJointWeight (K f₀ f₁ : ℝ) (L R : List ℝ) (a b : Bool) :
    cycleJointWeight K f₀ f₁ L R a b=cycleJointWeight K f₁ f₀ R L b a := by
  unfold cycleJointWeight
  ring

theorem cycleSpinCovariance_symm {M : ℕ} [NeZero M] (K : ℝ) (f : ZMod M → ℝ) (k j : ZMod M) :
    cycleSpinCovariance K f k j = cycleSpinCovariance K f j k := by
  by_cases h : k=j
  · subst j; rfl
  · unfold cycleSpinCovariance
    rw [if_neg h,if_neg (Ne.symm h)]
    rw [← covPair_transpose (cycleJointWeight K (f j) (f k)
      (clockwiseInterior f j ((k-j).val-1)) (clockwiseInterior f k ((j-k).val-1)))]
    congr 1
    funext a b
    exact swap_cycleJointWeight K (f k) (f j) _ _ a b

theorem cycleVariance_abs_le_one {M : ℕ} [NeZero M] (K : ℝ) (f : ZMod M → ℝ) (k : ZMod M) :
    |cycleVariance K f k| ≤ 1 := by
  have hw (a : Bool) : 0 < cycleOneWeight K f k a :=
    mul_pos (Real.exp_pos _) (segmentMatrix_apply_pos K _ a a)
  let p := cycleOneWeight K f k true/(cycleOneWeight K f k true+cycleOneWeight K f k false)
  have hp0 : 0 ≤ p := div_nonneg (hw _).le (add_pos (hw _) (hw _)).le
  have hp1 : p ≤ 1 := (div_le_iff₀ (add_pos (hw _) (hw _))).mpr (by linarith [hw false])
  have hz : 0 ≤ 4*p*(1-p) := mul_nonneg (by linarith) (by linarith)
  change |4*p*(1-p)| ≤ 1
  rw [abs_of_nonneg hz]
  nlinarith [sq_nonneg (2*p-1)]

theorem trotterCycleSpinCovariance_bound {M : ℕ} [NeZero M] (B η δ : ℝ)
    (hη : 0 < η) (hB : η ≤ B) (hδ : 0 < δ) (f : ZMod M → ℝ) (k j : ZMod M) :
    |cycleSpinCovariance (trotterTimeCoupling (B*δ)) f k j| ≤
      Real.exp (-2*η*((j-k).val*δ))+Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)) := by
  by_cases h : k=j
  · subst j
    rw [cycleSpinCovariance,if_pos rfl]
    calc
      _ ≤ 1 := cycleVariance_abs_le_one _ _ _
      _ ≤ _ := by simp [sub_self,ZMod.val_zero]; positivity
  · rw [cycleSpinCovariance,if_neg h]
    have hk : j-k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hj : k-j ≠ 0 := sub_ne_zero.mpr h
    have hdj : 1 ≤ (j-k).val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero _).not.mpr hk)
    have hdk : 1 ≤ (k-j).val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero _).not.mpr hj)
    letI : NeZero (j-k) := ⟨hk⟩
    have hNeg : (k-j).val = M-(j-k).val := by
      rw [show k-j= -(j-k) by ring,ZMod.val_neg_of_ne_zero]
    have H := trotterCycleJointCovariance_bound B η δ (f k) (f j) hη hB hδ
      (clockwiseInterior f k ((j-k).val-1)) (clockwiseInterior f j ((k-j).val-1))
    have hl : (clockwiseInterior f k ((j-k).val-1)).length+1=(j-k).val := by
      simp [clockwiseInterior,Nat.sub_add_cancel hdj]
    have hr : (clockwiseInterior f j ((k-j).val-1)).length+1=M-(j-k).val := by
      simpa only [clockwiseInterior,List.length_ofFn,Nat.sub_add_cancel hdk] using hNeg
    rwa [hl,hr] at H

theorem actualCycleWeightedHessian_margin (η W γ : ℝ) (hW : 0 < W) (hη : W < η)
    (hγ : 0 ≤ γ) (hg : γ < 2*Real.sqrt (η*(η-W))) :
    ∃ c > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (N : Type*) [Fintype N] [DecidableEq N]
      (M : ℕ) [NeZero M] (Qinv : Matrix N N ℝ) (B : N → ℝ) (hB : ∀ i, η ≤ B i)
      (f : N → ZMod M → ℝ) (l : ZMod M) (x : (N × ZMod M) → ℝ)
      (_ : W⁻¹*(∑ a, (x a)^2) ≤ quadratic (sameTimeOperator Qinv) x),
      c*(∑ a, (x a)^2) ≤ quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2)
        (sameTimeOperator Qinv-blockCovariance δ
          (fun i => cycleSpinCovariance (trotterTimeCoupling (B i*δ)) (f i)))) x := by
  obtain ⟨c,hc,he⟩ := weightedHessian_uniform_margin η W γ hW hη hγ hg
  refine ⟨c,hc,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with δ hh hd
  intro N _ _ M _ Qinv B hB f l x hx
  exact hh N M Qinv (fun i => cycleSpinCovariance (trotterTimeCoupling (B i*δ)) (f i))
    (fun i => cycleSpinCovariance_symm _ _) (fun i => trotterCycleSpinCovariance_bound
      (B i) η δ (hW.trans hη) (hB i) hd (f i)) l x hx

#print axioms actualCycleWeightedHessian_margin
end SignedTFIM
