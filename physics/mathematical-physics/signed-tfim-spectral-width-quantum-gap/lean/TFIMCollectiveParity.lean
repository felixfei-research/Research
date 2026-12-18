import TFIMCollectiveLimit
import TFIMCollectiveMinMax

namespace SignedTFIM
open scoped BigOperators Matrix

theorem sum_range_even_odd_real (f : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (2*K), f k) = ∑ j ∈ Finset.range K, (f (2*j)+f (2*j+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1)=2*K+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    ring

noncomputable def parityWave (p : Bool) (u : ℕ → ℝ) (k : ℕ) :=
  if k%2 = (if p then 1 else 0) then u (k/2) else 0

theorem parityWave_pairs (p : Bool) (u : ℕ → ℝ) (j : ℕ) :
    parityWave p u (2*j) = (if p then 0 else u j) ∧
    parityWave p u (2*j+1) = (if p then u j else 0) := by
  have he : (2*j)%2=0 := by omega
  have ho : (2*j+1)%2=1 := by omega
  have hd : (2*j)/2=j := by omega
  have hd' : (2*j+1)/2=j := by omega
  cases p <;> simp [parityWave,he,ho,hd,hd']

theorem parityWave_norm (p : Bool) (u : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2*M+1+1), (parityWave p u k)^2) =
      truncatedParityNormSq u M := by
  rw [show 2*M+1+1=2*(M+1) by omega,sum_range_even_odd_real]
  unfold truncatedParityNormSq
  apply Finset.sum_congr rfl
  intro j _
  rw [(parityWave_pairs p u j).1,(parityWave_pairs p u j).2]
  cases p <;> simp

theorem parityWave_number (p : Bool) (u : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2*M+1+1), (k:ℝ)*(parityWave p u k)^2) =
      ∑ j ∈ Finset.range (M+1), (2*(j:ℝ)+parityOffset p)*(u j)^2 := by
  rw [show 2*M+1+1=2*(M+1) by omega,sum_range_even_odd_real]
  apply Finset.sum_congr rfl
  intro j _
  rw [(parityWave_pairs p u j).1,(parityWave_pairs p u j).2]
  cases p <;> simp [parityOffset]

#print axioms parityWave_number

theorem parityWave_product_zero (u v : ℕ → ℝ) (k : ℕ) :
    parityWave false u k * parityWave true v k = 0 := by
  have h : k%2=0 ∨ k%2=1 := by omega
  rcases h with h|h <;> simp [parityWave,h]

theorem shiftedParityWave_product_zero (a u v : ℕ → ℝ) (K k : ℕ) :
    shiftedDickeCoeffs a (parityWave false u) K k *
      shiftedDickeCoeffs a (parityWave true v) K k = 0 := by
  by_cases hk : k=0
  · subst k
    simp [shiftedDickeCoeffs,parityWave]
  · have h : (k-1)%2=0 ∨ (k-1)%2=1 := by omega
    have hh : (k+1)%2=(k-1)%2 := by omega
    rcases h with h|h <;> simp [shiftedDickeCoeffs,parityWave,h,hh]

theorem shiftedDickeCoeffs_add (a f g : ℕ → ℝ) (K k : ℕ) :
    shiftedDickeCoeffs a (fun l => f l+g l) K k =
      shiftedDickeCoeffs a f K k + shiftedDickeCoeffs a g K k := by
  unfold shiftedDickeCoeffs
  by_cases h0 : k=0 <;> by_cases h1 : k<K
  · simp only [if_pos h0, if_pos h1]; ring
  · simp only [if_pos h0, if_neg h1]; ring
  · simp only [if_neg h0, if_pos h1]; ring
  · simp only [if_neg h0, if_neg h1]; ring

theorem spinWalshDickeTrial_add (N K : ℕ) (f g : ℕ → ℝ) :
    spinWalshTransform (spinDickeTrial N (fun k => f k+g k) K) =
      fun s => spinWalshTransform (spinDickeTrial N f K) s +
        spinWalshTransform (spinDickeTrial N g K) s := by
  have h (τ : Fin N → Bool) :
      spinDickeTrial N (fun k => f k+g k) K τ =
        spinDickeTrial N f K τ + spinDickeTrial N g K τ := by
    simp only [spinDickeTrial,add_mul,Finset.sum_add_distrib]
  funext s
  simp only [spinWalshTransform,h,mul_add,Finset.sum_add_distrib]

theorem spinWalshDickeTrial_parities (N K : ℕ) (hK : K<N) (η w : ℝ) (u v : ℕ → ℝ) :
    let H := tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
    let V := spinWalshTransform (spinDickeTrial N (parityWave false u) K)
    let W := spinWalshTransform (spinDickeTrial N (parityWave true v) K)
    (∑ s, V s*W s)=0 ∧ V ⬝ᵥ (H *ᵥ W) + W ⬝ᵥ (H *ᵥ V)=0 := by
  let H := tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
  let f := parityWave false u
  let g := parityWave true v
  let V := spinWalshTransform (spinDickeTrial N f K)
  let W := spinWalshTransform (spinDickeTrial N g K)
  have hf (k) : f k*g k=0 := parityWave_product_zero u v k
  have hfg (k) : (f k+g k)^2=(f k)^2+(g k)^2 := by nlinarith [hf k]
  have hs (k) :
      (shiftedDickeCoeffs (scaledDickeEdge N) (fun l => f l+g l) K k)^2 =
      (shiftedDickeCoeffs (scaledDickeEdge N) f K k)^2+
      (shiftedDickeCoeffs (scaledDickeEdge N) g K k)^2 := by
    rw [shiftedDickeCoeffs_add]
    nlinarith [shiftedParityWave_product_zero (scaledDickeEdge N) u v K k]
  change collectiveDot V W = 0 ∧ _
  constructor
  · unfold V W
    rw [spinWalshTransform_isometry,spinDickeTrial_dot N K hK.le]
    simp_rw [hf,Finset.sum_const_zero]
  · have hA := collective_spinDickeTrial_energy N K hK η w (fun k => f k+g k)
    have hF := collective_spinDickeTrial_energy N K hK η w f
    have hG := collective_spinDickeTrial_energy N K hK η w g
    dsimp only at hA hF hG
    rw [spinWalshDickeTrial_add] at hA
    simp_rw [hfg,hs,mul_add,Finset.sum_add_distrib] at hA
    have hR := quadratic_linear_combination_real H V W 1 1
    simp only [one_mul,one_pow] at hR
    change quadratic H V + η*(N:ℝ)*(∑ k ∈ Finset.range (K+1), (f k)^2) = _ at hF
    change quadratic H W + η*(N:ℝ)*(∑ k ∈ Finset.range (K+1), (g k)^2) = _ at hG
    change V ⬝ᵥ (H *ᵥ W) + W ⬝ᵥ (H *ᵥ V)=0
    change quadratic H (fun s => V s+W s) + _ = _ at hA
    rw [hR] at hA
    linarith
#print axioms spinWalshDickeTrial_parities

theorem oscillatorShift_even_zero (u : ℕ → ℝ) (M j : ℕ) :
    shiftedDickeCoeffs oscillatorEdge (parityWave false u) (2*M+1) (2*j)=0 := by
  by_cases hj : j=0
  · subst j
    simp [shiftedDickeCoeffs,parityWave]
  · have hj0 : 0<j := Nat.pos_of_ne_zero hj
    have hh : 2*j-1=2*(j-1)+1 := by omega
    rw [shiftedDickeCoeffs,if_neg (by omega),hh,(parityWave_pairs false u (j-1)).2,
      (parityWave_pairs false u j).2]
    simp

theorem oscillatorShift_odd_zero (u : ℕ → ℝ) (M j : ℕ) :
    shiftedDickeCoeffs oscillatorEdge (parityWave true u) (2*M+1) (2*j+1)=0 := by
  unfold shiftedDickeCoeffs
  rw [if_neg (by omega),show 2*j+1-1=2*j by omega,(parityWave_pairs true u j).1,
    show 2*j+1+1=2*(j+1) by omega,(parityWave_pairs true u (j+1)).1]
  simp

theorem oscillatorShift_from_even (u : ℕ → ℝ) (M j : ℕ) :
    shiftedDickeCoeffs oscillatorEdge (parityWave false u) (2*M+1) (2*j+1)=
      Real.sqrt (2*(j:ℝ)+1)*u j+
      (if j<M then Real.sqrt (2*(j:ℝ)+2)*u (j+1) else 0) := by
  unfold shiftedDickeCoeffs
  rw [if_neg (by omega),show 2*j+1-1=2*j by omega,(parityWave_pairs false u j).1,
    show 2*j+1+1=2*(j+1) by omega,(parityWave_pairs false u (j+1)).1]
  simp only [Bool.false_eq_true,if_false,oscillatorEdge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have h : (2*j+1<2*M+1) ↔ j<M := by omega
  simp only [h]
  norm_num
  ring_nf

theorem oscillatorShift_from_odd (u : ℕ → ℝ) (M j : ℕ) :
    shiftedDickeCoeffs oscillatorEdge (parityWave true u) (2*M+1) (2*j)=
      (if j=0 then 0 else Real.sqrt (2*(j:ℝ))*u (j-1))+
      (if j≤M then Real.sqrt (2*(j:ℝ)+1)*u j else 0) := by
  have hf : 2*j<2*M+1 ↔ j≤M := by omega
  unfold shiftedDickeCoeffs
  simp only [hf,(parityWave_pairs true u j).2]
  simp only [if_true,oscillatorEdge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  congr 1
  by_cases hj : j=0
  · subst j; simp
  · have h : 2*j-1=2*(j-1)+1 := by omega
    rw [if_neg (by omega),if_neg hj,(show parityWave true u (2*j-1)=u (j-1) by
      rw [h,(parityWave_pairs true u (j-1)).2]; rfl)]
    have he : ((2*j-1:ℕ):ℝ)+1 = 2*(j:ℝ) := by exact_mod_cast (show 2*j-1+1=2*j by omega)
    rw [he]

#print axioms oscillatorShift_from_even
#print axioms oscillatorShift_from_odd
end SignedTFIM
