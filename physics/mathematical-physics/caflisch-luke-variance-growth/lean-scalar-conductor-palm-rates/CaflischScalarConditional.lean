import CaflischScalarMark
import CaflischBitProjection

open Set Finset MeasureTheory Filter
open scoped BigOperators InnerProductSpace
namespace CaflischScalar

variable {ι Ψ : Type*} [MeasurableSpace Ψ]

def rawBit (p : ℝ) (b : Bool) : ℝ := if b then 1-p else -p
noncomputable def unitBit (p : ℝ) (b : Bool) : ℝ := rawBit p b / Real.sqrt (p*(1-p))

/-- The conditional marked Poisson representation on the remaining bits
after freezing the background and requiring the selected actual observer.
It supplies only one-coordinate product disintegration, not the Bessel
first moments or a variance assertion. Operations only toggle that bit. -/
structure ConditionalMarkLaw (ν : Measure Ψ) (p : ℝ) (ι : Type*) where
  bit : ι → Ψ → Bool
  setBit : ι → Bool → Ψ → Ψ
  own : ∀ j b z, bit j (setBit j b z)=b
  same : ∀ j b z, bit j z=b → setBit j b z=z
  overwrite : ∀ j b b' z, setBit j b (setBit j b' z)=setBit j b z
  other : ∀ i j, i≠j → ∀ b z, bit i (setBit j b z)=bit i z
  split : ∀ j (φ : Ψ → ℝ), Integrable φ ν →
    (∫ z,φ z ∂ν)=bern p false*(∫ z,φ (setBit j false z) ∂ν)+
      bern p true*(∫ z,φ (setBit j true z) ∂ν)

noncomputable def BranchDifference (ν : Measure Ψ) {p : ℝ}
    (L : ConditionalMarkLaw ν p ι) (Y : Ψ→ℝ) (j : ι) :=
  (∫ z,Y (L.setBit j false z) ∂ν)-(∫ z,Y (L.setBit j true z) ∂ν)

noncomputable def NormCoin (ν : Measure Ψ) {p : ℝ}
    (L : ConditionalMarkLaw ν p ι) (j : ι) (z : Ψ) := unitBit p (L.bit j z)

lemma unitBit_first_mean {p : ℝ} :
    bern p false*unitBit p false + bern p true*unitBit p true = 0 := by
  unfold unitBit rawBit
  have h := raw_centered_coin_mean p
  rw [←zero_div (Real.sqrt (p*(1-p))),←h]
  simp only [Bool.false_eq_true,if_false,if_true]
  ring

lemma unitBit_second_mean {p : ℝ} (hp : 0<p*(1-p)) :
    bern p false*(unitBit p false)^2+bern p true*(unitBit p true)^2=1 := by
  unfold unitBit rawBit
  rw [div_pow,div_pow,Real.sq_sqrt hp.le]
  have h := raw_centered_coin_norm p
  simp only [Bool.false_eq_true,if_false,if_true] at *
  calc
    _ = (bern p false*(-p)^2+bern p true*(1-p)^2)/(p*(1-p)) := by ring
    _ = _ := by rw [h,div_self hp.ne']

theorem actual_conditional_gram {ν : Measure Ψ} [IsProbabilityMeasure ν]
    [DecidableEq ι] {p : ℝ} (hp : 0<p*(1-p))
    (L : ConditionalMarkLaw ν p ι)
    (hcoin : ∀ j, MemLp (NormCoin ν L j) 2 ν) (i j : ι) :
    (∫ z,NormCoin ν L i z*NormCoin ν L j z ∂ν) = if i=j then 1 else 0 := by
  have hI := (hcoin i).integrable_mul (hcoin j)
  rw [L.split j (fun z=>NormCoin ν L i z*NormCoin ν L j z) hI]
  by_cases h : i=j
  · subst i
    simp only [NormCoin,L.own,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_mul,smul_eq_mul,if_true]
    simpa only [pow_two] using unitBit_second_mean hp
  · simp only [NormCoin,L.own,L.other i j h,if_neg h]
    rw [integral_mul_const,integral_mul_const]
    calc
      _ = (∫ z,unitBit p (L.bit i z) ∂ν)*(bern p false*unitBit p false +
        bern p true*unitBit p true) := by ring
      _ = _ := by rw [unitBit_first_mean,mul_zero]

theorem actual_conditional_first {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 0<p*(1-p)) (L : ConditionalMarkLaw ν p ι)
    {Y : Ψ→ℝ} (hY : MemLp Y 2 ν) (j : ι) (hb : MemLp (NormCoin ν L j) 2 ν) :
    (∫ z,NormCoin ν L j z*Y z ∂ν) = Real.sqrt (p*(1-p))*(-BranchDifference ν L Y j) := by
  rw [L.split j (fun z=>NormCoin ν L j z*Y z) (hb.integrable_mul hY)]
  simp only [NormCoin,L.own,integral_const_mul,BranchDifference,unitBit,rawBit,Bool.false_eq_true,if_true,if_false]
  have hs : 0<Real.sqrt (p*(1-p)) := Real.sqrt_pos.mpr hp
  field_simp [hs.ne']
  rw [Real.sq_sqrt hp.le]
  simp [bern]
  ring

theorem actual_conditional_bessel {ν : Measure Ψ} [IsProbabilityMeasure ν]
    [DecidableEq ι] {p : ℝ} (hp : 0<p*(1-p))
    (L : ConditionalMarkLaw ν p ι) {Y : Ψ→ℝ} (hY : MemLp Y 2 ν)
    (hcoin : ∀ j, MemLp (NormCoin ν L j) 2 ν) (J : Finset ι) :
    p*(1-p)*(∑ j∈J, (BranchDifference ν L Y j)^2) ≤ ∫ z,(Y z)^2 ∂ν := by
  let B j := (hcoin j).toLp (NormCoin ν L j)
  have hOrth : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (CaflischStokes.real_L2_inner_of_functions ν _ _ (hcoin i) (hcoin j)).trans
      (actual_conditional_gram hp L hcoin i j)
  have h := hOrth.sum_inner_products_le (s:=J) (hY.toLp Y)
  have hcoeff j : ⟪B j,hY.toLp Y⟫_ℝ = Real.sqrt (p*(1-p))*(-BranchDifference ν L Y j) :=
    (CaflischStokes.real_L2_inner_of_functions ν _ _ (hcoin j) hY).trans (actual_conditional_first hp L hY j (hcoin j))
  simp_rw [hcoeff,Real.norm_eq_abs,sq_abs,mul_pow,neg_sq,Real.sq_sqrt hp.le,←Finset.mul_sum] at h
  rw [←real_inner_self_eq_norm_sq,CaflischStokes.real_L2_inner_of_functions ν Y Y hY hY] at h
  simpa only [pow_two] using h

end CaflischScalar
