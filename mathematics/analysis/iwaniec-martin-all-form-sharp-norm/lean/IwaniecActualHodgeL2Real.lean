import IwaniecActualL2FourierConjugation
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal ComplexConjugate
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "H" => Lp W 2 (volume:Measure V)
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

theorem actual_L2_Fourier_conj_ae (f:H) :
    actualL2Fourier (actualExteriorConj.compLp f)=ᵐ[volume] fun x=>actualExteriorConj (actualL2Fourier f (-x)) := by
  rw [actual_L2_Fourier_conj_reflection]
  filter_upwards [actualExteriorConj.coeFn_compLp' (actualL2Reflection (actualL2Fourier f)),
    actual_L2_reflection_ae (actualL2Fourier f)] with x h1 h2
  rw [h1,h2]

theorem actual_Hodge_L2_conj_commutes (f:H) :
    actualHodgeL2 (actualExteriorConj.compLp f)=actualExteriorConj.compLp (actualHodgeL2 f) := by
  apply actualL2Fourier.injective
  apply Lp.ext
  have h1:=actual_hodge_L2_frequency_action (actualExteriorConj.compLp f)
  have h2:=actual_L2_Fourier_conj_ae f
  have h3:=actual_L2_Fourier_conj_ae (actualHodgeL2 f)
  have h4:=actual_ae_neg_comp (actual_hodge_L2_frequency_action f)
  filter_upwards [h1,h2,h3,h4] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4,actual_hodge_frequency_even]
  exact (actual_hodge_frequency_conj_commute x _).symm

theorem actual_Lp_conj_fixed_iff (p:ℝ≥0∞) (f:Lp W p (volume:Measure V)) :
    actualExteriorConj.compLp f=f ↔ ∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0 := by
  constructor
  · intro h
    have he:=actualExteriorConj.coeFn_compLp' f
    rw [h] at he
    filter_upwards [he] with x hx
    exact (actual_exterior_conj_fixed (f x)).mp hx.symm
  · intro h
    apply Lp.ext
    filter_upwards [actualExteriorConj.coeFn_compLp' f,h] with x hx hy
    rw [hx,(actual_exterior_conj_fixed (f x)).mpr hy]

theorem actual_Hodge_L2_preserves_real (f:H) (hf:∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0) :
    ∀ᵐ x:V ∂volume,actualComplexExteriorImag (actualHodgeL2 f x)=0 := by
  have h:actualExteriorConj.compLp f=f:=(actual_Lp_conj_fixed_iff 2 f).mpr hf
  apply (actual_Lp_conj_fixed_iff 2 _).mp
  rw [←actual_Hodge_L2_conj_commutes,h]

#print axioms IwaniecMartin.actual_L2_Fourier_conj_ae
#print axioms IwaniecMartin.actual_Hodge_L2_conj_commutes
#print axioms IwaniecMartin.actual_Lp_conj_fixed_iff
#print axioms IwaniecMartin.actual_Hodge_L2_preserves_real
end IwaniecMartin
