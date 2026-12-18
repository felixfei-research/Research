import TFIMCollectiveWalsh
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SignedTFIM
open scoped BigOperators

def toggle {N : ℕ} (s : Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  if i∈s then s.erase i else insert i s

noncomputable def dickeAmplitude (N k : ℕ) (s : Finset (Fin N)) : ℝ :=
  if s.card=k then (Real.sqrt (N.choose k : ℝ))⁻¹ else 0

noncomputable def collectiveFlip (N : ℕ) (v : Finset (Fin N) → ℝ) (s : Finset (Fin N)) : ℝ :=
  ∑ i : Fin N, v (toggle s i)

/-- Exact Dicke layer combinatorics in the X basis: downward flips number |s|,
    upward flips number N-|s|, before the exact binomial normalization. -/
theorem collectiveFlip_dickeAmplitude_apply (N k : ℕ) (s : Finset (Fin N)) :
    collectiveFlip N (dickeAmplitude N k) s =
      (if s.card-1=k then (s.card : ℝ) else 0)*(Real.sqrt (N.choose k : ℝ))⁻¹+
      (if s.card+1=k then ((N-s.card : ℕ):ℝ) else 0)*(Real.sqrt (N.choose k : ℝ))⁻¹ := by
  classical
  let a := (Real.sqrt (N.choose k : ℝ))⁻¹
  let pd := if s.card-1=k then a else 0
  let pu := if s.card+1=k then a else 0
  have H (i : Fin N) : dickeAmplitude N k (toggle s i) = if i∈s then pd else pu := by
    dsimp [toggle,dickeAmplitude,pd,pu,a]
    by_cases hi : i∈s
    · rw [if_pos hi,if_pos hi,Finset.card_erase_of_mem hi]
    · rw [if_neg hi,if_neg hi,Finset.card_insert_of_notMem hi]
  unfold collectiveFlip
  simp_rw [H]
  rw [Finset.sum_ite]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have HC : ((Finset.univ : Finset (Fin N)).filter (fun i => i ∉ s)).card=N-s.card := by
    rw [show ((Finset.univ : Finset (Fin N)).filter fun i => i ∉ s) = Finset.univ \ s by ext i; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_const,nsmul_eq_mul,HC]
  dsimp [pd,pu,a]
  split <;> split <;> ring

theorem choose_adjacent_sqrt_normalization (N k : ℕ) (hk : k<N) :
    ((k+1 : ℕ) : ℝ) * Real.sqrt (N.choose (k+1) : ℝ) / Real.sqrt (N.choose k : ℝ) =
      Real.sqrt (((k+1 : ℕ) : ℝ)*((N-k : ℕ) : ℝ)) := by
  have hp : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk)
  have hs : 0 < Real.sqrt (N.choose k : ℝ) := Real.sqrt_pos.mpr hp
  have hbin : ((k+1 : ℕ):ℝ)*(N.choose (k+1):ℝ) = ((N-k:ℕ):ℝ)*(N.choose k:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq N k :
      (k+1)*N.choose (k+1)=(N-k)*N.choose k)
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
  apply (eq_div_iff hp.ne').mpr
  linarith only [congrArg (fun u : ℝ => ((k+1 : ℕ):ℝ)*u) hbin]

#print axioms collectiveFlip_dickeAmplitude_apply
#print axioms choose_adjacent_sqrt_normalization

/-- Identify the physical Boolean spin configurations with their excitation subsets. -/
def spinExcitationEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun τ := Finset.univ.filter (fun i => τ i)
  invFun s := fun i => decide (i ∈ s)
  left_inv τ := by
    funext i
    cases h : τ i <;> simp [h]
  right_inv s := by ext i; simp

theorem spinExcitationEquiv_flip (N : ℕ) (τ : Fin N → Bool) (i : Fin N) :
    spinExcitationEquiv N (flipSite i τ) = toggle (spinExcitationEquiv N τ) i := by
  ext j
  by_cases hij : j = i
  · subst j
    cases hi : τ i <;> simp [spinExcitationEquiv,toggle,flipSite,hi]
  · have hne : i ≠ j := Ne.symm hij
    cases hi : τ i <;> simp [spinExcitationEquiv,toggle,flipSite,hi,hij,hne]

theorem dickeDot (N k l : ℕ) (hk : k ≤ N) :
    (∑ s : Finset (Fin N), dickeAmplitude N k s * dickeAmplitude N l s) =
      if k = l then 1 else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    have hf : (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card=k) =
        Finset.univ.powersetCard k := by
      ext s
      simp [Finset.mem_powersetCard]
    have hc : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hs : 0 < Real.sqrt (N.choose k : ℝ) := Real.sqrt_pos.mpr hc
    rw [if_pos rfl]
    calc
      _ = ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))), if s.card=k then
          (Real.sqrt (N.choose k : ℝ))⁻¹ * (Real.sqrt (N.choose k : ℝ))⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases he : s.card = k <;> simp [dickeAmplitude,he]
      _ = 1 := by
        rw [Finset.sum_ite,hf]
        simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
          Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
        rw [← mul_inv_rev,← pow_two,Real.sq_sqrt hc.le,mul_inv_cancel₀ hc.ne']
  · rw [if_neg hkl]
    apply Finset.sum_eq_zero
    intro s _
    unfold dickeAmplitude
    by_cases hsk : s.card = k
    · have hs : s.card ≠ l := by rwa [hsk]
      simp [hsk,hkl]
    · rw [if_neg hsk,zero_mul]

#print axioms spinExcitationEquiv_flip
#print axioms dickeDot

noncomputable def spinDicke (N k : ℕ) (τ : Fin N → Bool) : ℝ :=
  dickeAmplitude N k (spinExcitationEquiv N τ)

theorem spinDicke_orthonormal (N k l : ℕ) (hk : k ≤ N) :
    collectiveDot (spinDicke N k) (spinDicke N l) = if k ≤ N ∧ k = l then 1 else 0 := by
  unfold collectiveDot spinDicke
  rw [Equiv.sum_comp (spinExcitationEquiv N)
    (fun s => dickeAmplitude N k s * dickeAmplitude N l s)]
  simp [dickeDot N k l hk,hk]

theorem spinDicke_flip (N k : ℕ) (τ : Fin N → Bool) :
    collectSites pauliXReal (spinDicke N k) τ =
      collectiveFlip N (dickeAmplitude N k) (spinExcitationEquiv N τ) := by
  unfold collectSites pauliXReal spinDicke collectiveFlip
  exact Finset.sum_congr rfl (fun i _ => by rw [spinExcitationEquiv_flip])

theorem spinDicke_excitation_action (N k : ℕ) (τ : Fin N → Bool) :
    ((N:ℝ)-2*(excitationLayer τ:ℝ))*spinDicke N k τ = ((N:ℝ)-2*(k:ℝ))*spinDicke N k τ := by
  change ((N:ℝ)-2*(excitationLayer τ:ℝ))*spinDicke N k τ = _
  have hc : (spinExcitationEquiv N τ).card = excitationLayer τ := rfl
  by_cases hh : excitationLayer τ = k
  · rw [hh]
  · simp [spinDicke,dickeAmplitude,hc,hh]
#print axioms spinDicke_orthonormal
#print axioms spinDicke_flip
#print axioms spinDicke_excitation_action

/-- Exact finite volume neighbouring excitation coefficient of the physical flip operator. -/
theorem spinDicke_flip_next (N k : ℕ) (hk : k < N) :
    collectiveDot (collectSites pauliXReal (spinDicke N k)) (spinDicke N (k+1)) =
      Real.sqrt (((k+1 : ℕ) : ℝ)*((N-k : ℕ) : ℝ)) := by
  classical
  let v := Real.sqrt (((k+1 : ℕ) : ℝ)*((N-k : ℕ) : ℝ))
  have hs : 0 < Real.sqrt (N.choose (k+1) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hk)
  have hd : v * (Real.sqrt (N.choose (k+1) : ℝ))⁻¹ =
      ((k+1 : ℕ):ℝ) * (Real.sqrt (N.choose k : ℝ))⁻¹ := by
    unfold v
    rw [← choose_adjacent_sqrt_normalization N k hk]
    simp only [div_eq_mul_inv,mul_assoc]
    rw [mul_left_comm (Real.sqrt _) _ _,mul_inv_cancel₀ hs.ne',mul_one]
  calc
    _ = ∑ τ, v * (spinDicke N (k+1) τ * spinDicke N (k+1) τ) := by
      unfold collectiveDot
      apply Finset.sum_congr rfl
      intro τ _
      let s := spinExcitationEquiv N τ
      by_cases hτ : s.card = k+1
      · rw [spinDicke_flip,collectiveFlip_dickeAmplitude_apply]
        change ((if s.card-1=k then (s.card:ℝ) else 0)*_+
          (if s.card+1=k then ((N-s.card:ℕ):ℝ) else 0)*_) * dickeAmplitude N (k+1) s = _
        have h1 : s.card - 1 = k := by omega
        have h2 : s.card + 1 ≠ k := by omega
        have hD : spinDicke N (k+1) τ = (Real.sqrt (N.choose (k+1) : ℝ))⁻¹ := by
          change dickeAmplitude N (k+1) s = _
          simp [dickeAmplitude,hτ]
        rw [if_pos h1,if_neg h2,zero_mul,add_zero,show dickeAmplitude N (k+1) s = _ from hD,
          hD,hτ,← mul_assoc,hd]
      · have hD : spinDicke N (k+1) τ = 0 := by
          change dickeAmplitude N (k+1) s = _
          simp [dickeAmplitude,hτ]
        rw [hD,mul_zero,mul_zero,mul_zero]
    _ = v := by
      rw [← Finset.mul_sum]
      change v * collectiveDot (spinDicke N (k+1)) (spinDicke N (k+1)) = v
      rw [spinDicke_orthonormal N (k+1) (k+1) hk,if_pos ⟨hk,rfl⟩,mul_one]

#print axioms spinDicke_flip_next

theorem spinDicke_flip_far (N k l : ℕ) (h1 : l ≠ k+1) (h2 : k ≠ l+1) :
    collectiveDot (collectSites pauliXReal (spinDicke N k)) (spinDicke N l) = 0 := by
  unfold collectiveDot
  apply Finset.sum_eq_zero
  intro τ _
  let s := spinExcitationEquiv N τ
  by_cases hτ : s.card = l
  · rw [spinDicke_flip,collectiveFlip_dickeAmplitude_apply]
    change ((if s.card-1=k then (s.card:ℝ) else 0)*_+
      (if s.card+1=k then ((N-s.card:ℕ):ℝ) else 0)*_) * _ = _
    have ha : (if s.card-1=k then (s.card:ℝ) else 0) = 0 := by
      by_cases h0 : s.card = 0
      · simp [h0]
      · rw [if_neg (by omega)]
    have hb : s.card+1 ≠ k := by omega
    simp only [ha,if_neg hb,zero_mul,zero_add]
  · have hD : spinDicke N l τ = 0 := by
      change dickeAmplitude N l s = _
      simp [dickeAmplitude,hτ]
    rw [hD,mul_zero]

theorem collectSites_pauliX_adjoint (N : ℕ) (v w : (Fin N → Bool) → ℝ) :
    collectiveDot (collectSites pauliXReal v) w = collectiveDot v (collectSites pauliXReal w) := by
  unfold collectiveDot collectSites
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => pauliXReal_adjoint i v w)

theorem spinDicke_flip_prev (N k : ℕ) (hk : k < N) :
    collectiveDot (collectSites pauliXReal (spinDicke N (k+1))) (spinDicke N k) =
      Real.sqrt (((k+1 : ℕ) : ℝ)*((N-k : ℕ) : ℝ)) := by
  rw [collectSites_pauliX_adjoint,collectiveDot_comm]
  exact spinDicke_flip_next N k hk

#print axioms spinDicke_flip_far
#print axioms spinDicke_flip_prev

noncomputable def dickeEdge (N k : ℕ) : ℝ :=
  Real.sqrt (((k+1 : ℕ) : ℝ)*((N-k : ℕ) : ℝ))

theorem dickeEdge_right (N k : ℕ) (hk : k<N) :
    dickeEdge N k * (Real.sqrt (N.choose (k+1) : ℝ))⁻¹ =
      ((k+1 : ℕ):ℝ) * (Real.sqrt (N.choose k : ℝ))⁻¹ := by
  have hs : 0 < Real.sqrt (N.choose (k+1) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hk)
  unfold dickeEdge
  rw [← choose_adjacent_sqrt_normalization N k hk]
  simp only [div_eq_mul_inv,mul_assoc]
  rw [mul_left_comm (Real.sqrt _) _ _,mul_inv_cancel₀ hs.ne',mul_one]

theorem dickeEdge_left (N k : ℕ) (hk : k<N) :
    dickeEdge N k * (Real.sqrt (N.choose k : ℝ))⁻¹ =
      ((N-k:ℕ):ℝ) * (Real.sqrt (N.choose (k+1) : ℝ))⁻¹ := by
  have hp : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hq : 0 < (N.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hsp := Real.sqrt_pos.mpr hp
  have hsq := Real.sqrt_pos.mpr hq
  have hbin : ((k+1 : ℕ):ℝ)*(N.choose (k+1):ℝ) = ((N-k:ℕ):ℝ)*(N.choose k:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq N k :
      (k+1)*N.choose (k+1)=(N-k)*N.choose k)
  unfold dickeEdge
  rw [← choose_adjacent_sqrt_normalization N k hk]
  field_simp [hsp.ne',hsq.ne']
  nlinarith only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le,hbin]

theorem spinDicke_flip_action (N k : ℕ) (hk : k < N) (τ : Fin N → Bool) :
    collectSites pauliXReal (spinDicke N k) τ =
      dickeEdge N k * spinDicke N (k+1) τ +
      (if k=0 then 0 else dickeEdge N (k-1) * spinDicke N (k-1) τ) := by
  rw [spinDicke_flip,collectiveFlip_dickeAmplitude_apply]
  let s := spinExcitationEquiv N τ
  change ((if s.card-1=k then (s.card:ℝ) else 0)*(Real.sqrt (N.choose k:ℝ))⁻¹+
    (if s.card+1=k then ((N-s.card:ℕ):ℝ) else 0)*(Real.sqrt (N.choose k:ℝ))⁻¹) =
    dickeEdge N k*dickeAmplitude N (k+1) s+
    (if k=0 then 0 else dickeEdge N (k-1)*dickeAmplitude N (k-1) s)
  congr 1
  · by_cases h : s.card = k+1
    · rw [if_pos (by omega),dickeAmplitude,if_pos h,h,dickeEdge_right N k hk]
    · have hb : (if s.card-1=k then (s.card:ℝ) else 0) = 0 := by
        by_cases h0 : s.card = 0
        · simp [h0]
        · rw [if_neg (by omega)]
      rw [hb,zero_mul,dickeAmplitude,if_neg h,mul_zero]
  · by_cases h0 : k=0
    · rw [if_pos h0,if_neg (by omega),zero_mul]
    · rw [if_neg h0,dickeAmplitude]
      by_cases hl : s.card = k-1
      · rw [if_pos (by omega),if_pos hl,hl,dickeEdge_left N (k-1) (by omega),show k-1+1=k by omega]
      · rw [if_neg (by omega),if_neg hl,zero_mul,mul_zero]
#print axioms spinDicke_flip_action
end SignedTFIM
