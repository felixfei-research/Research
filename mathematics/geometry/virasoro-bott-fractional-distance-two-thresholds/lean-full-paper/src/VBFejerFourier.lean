import VBFejerSmooth
import VirasoroCollapse
open Complex Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff Topology ENNReal
noncomputable section
namespace VirasoroFull
open VirasoroCollapse
set_option maxHeartbeats 1200000

theorem vb_character_add (i j : ℤ) (x : ℝ) : vbCharacter (i+j) x=vbCharacter i x*vbCharacter j x := by
  unfold vbCharacter
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem vb_character_neg (i : ℤ) (x : ℝ) : vbCharacter (-i) x=(vbCharacter i x)⁻¹ := by
  unfold vbCharacter
  rw [←Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem vb_character_conj (i : ℤ) (x : ℝ) : conj (vbCharacter i x)=vbCharacter (-i) x := by
  rw [vb_character_neg]
  have H := Complex.mul_conj (vbCharacter i x)
  rw [Complex.normSq_eq_norm_sq,vb_character_norm,one_pow,Complex.ofReal_one] at H
  exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm];exact H))

theorem vb_character_twist (j : ℤ) (x : ℝ) : twist j x=vbCharacter (-j) x := by
  unfold twist vbCharacter
  push_cast
  rfl

theorem vb_coeff_character (i k : ℤ) : coeff (vbCharacter i) k=if i=k then 1 else 0 := by
  classical
  unfold coeff
  have H (x : ℝ) : vbCharacter i x*twist k x=vbCharacter (i-k) x := by
    rw [vb_character_twist,←vb_character_add,sub_eq_add_neg]
  simp_rw [H]
  by_cases h:i=k
  · subst k
    simp only [sub_self,if_true]
    unfold vbCharacter
    simp [period,intervalIntegral.integral_const,Real.pi_ne_zero]
  · rw [if_neg h]
    unfold vbCharacter
    have hn : ((i-k:ℤ):ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr h) Complex.I_ne_zero
    rw [integral_exp_mul_complex hn]
    have E : Complex.exp (((i-k:ℤ):ℂ)*Complex.I*(period:ℂ))=1 := by
      rw [show ((i-k:ℤ):ℂ)*Complex.I*(period:ℂ)=((i-k:ℤ):ℂ)*(2*Real.pi*Complex.I) by unfold period;push_cast;ring,
        Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
    rw [E]
    simp

theorem vb_fejer_char_sum {m : ℕ} (hm : 0<m) (x : ℝ) :
    (vbFejer m x:ℂ) = (m:ℂ)⁻¹^2 *
      ∑ i ∈ Finset.range m,∑ j ∈ Finset.range m,vbCharacter ((i:ℤ)-j) x := by
  unfold vbFejer
  rw [Complex.sq_norm,←Complex.mul_conj]
  rw [map_mul,map_inv₀,map_natCast,map_sum]
  simp_rw [vb_character_conj]
  rw [show ((m:ℂ)⁻¹ * ∑ j ∈ Finset.range m,vbCharacter (j:ℤ) x)*((m:ℂ)⁻¹ * ∑ j ∈ Finset.range m,vbCharacter (-(j:ℤ)) x)=
    (m:ℂ)⁻¹^2*((∑ j ∈ Finset.range m,vbCharacter (j:ℤ) x)*(∑ j ∈ Finset.range m,vbCharacter (-(j:ℤ)) x)) by ring]
  rw [Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←vb_character_add,sub_eq_add_neg]

theorem vb_coeff_sum {ι : Type*} (S : Finset ι) (f : ι→ℝ→ℂ)
    (hf : ∀ i∈S,Continuous (f i)) (k : ℤ) :
    coeff (fun x=>∑ i∈S,f i x) k=∑ i∈S,coeff (f i) k := by
  unfold coeff
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum (fun i hi=>((hf i hi).mul (by unfold twist;fun_prop)).intervalIntegrable ..),Finset.sum_div]

theorem vb_coeff_fejer {m : ℕ} (hm : 0<m) (k : ℤ) :
    coeff (fun x=>(vbFejer m x:ℂ)) k=
      (m:ℂ)⁻¹^2 * ∑ i ∈ Finset.range m,∑ j ∈ Finset.range m,(if (i:ℤ)-j=k then 1 else 0) := by
  rw [show (fun x=>(vbFejer m x:ℂ))=(fun x=>(m:ℂ)⁻¹^2*∑ i ∈ Finset.range m,∑ j ∈ Finset.range m,vbCharacter ((i:ℤ)-j) x) from funext (vb_fejer_char_sum hm)]
  rw [coeff_mul_const]
  congr 1
  rw [vb_coeff_sum _ _ (fun i _=>continuous_finset_sum _ fun j _=>(vb_character_smooth _).continuous)]
  apply Finset.sum_congr rfl
  intro i _
  rw [vb_coeff_sum _ _ (fun j _=>(vb_character_smooth _).continuous)]
  simp_rw [vb_coeff_character]

#print axioms vb_coeff_character
#print axioms vb_fejer_char_sum
#print axioms vb_coeff_fejer
end VirasoroFull
