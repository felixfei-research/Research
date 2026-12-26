import LondonActualNeutralExpectation

namespace LondonLower
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {α:Type*} [MeasurableSpace α] (μ:Measure α)
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def londonGroundCoefficient (g:α→ℝ)(ψ:α→H):H:=
  ∫x,g x • ψ x ∂μ

def londonGroundPart (g:α→ℝ)(ψ:α→H)(x:α):H:=
  g x • londonGroundCoefficient μ g ψ

def londonExcitedPart (g:α→ℝ)(ψ:α→H)(x:α):H:=
  ψ x-londonGroundPart μ g ψ x

theorem actual_london_ground_coefficient_integrable (g:α→ℝ)(ψ:α→H)(hg:MemLp g 2 μ)(hψ:MemLp ψ 2 μ):
    Integrable (fun x=>g x • ψ x) μ:=by
  apply (hg.norm.integrable_mul hψ.norm).mono' (hg.1.smul hψ.1)
  exact Eventually.of_forall (fun x=>le_of_eq (norm_smul _ _))

/-- Genuine rank-one normalized spatial orbital with Hilbert-valued
spin/spectator amplitudes. -/
theorem actual_london_ground_part_mass (g:α→ℝ)(hg:MemLp g 2 μ)
    (hNorm:(∫x,(g x)^2 ∂μ)=1)(ψ:α→H):
    MemLp (londonGroundPart μ g ψ) 2 μ ∧
    (londonMass μ (londonGroundPart μ g ψ))^2=‖londonGroundCoefficient μ g ψ‖^2 := by
  let c:=londonGroundCoefficient μ g ψ
  have hI:Integrable (fun x=>(g x)^2*‖c‖^2) μ:=hg.integrable_sq.mul_const _
  have hEq:(fun x=>‖londonGroundPart μ g ψ x‖^2)=fun x=>(g x)^2*‖c‖^2:=by
    funext x
    unfold londonGroundPart
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine ⟨?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (hg.1.smul aestronglyMeasurable_const)).2
    change Integrable (fun x=>‖londonGroundPart μ g ψ x‖^2) μ
    rw [hEq]
    exact hI
  · rw [actual_london_mass_square,hEq,integral_mul_const,hNorm,one_mul]

theorem actual_london_ground_projection_split (g:α→ℝ)(hg:MemLp g 2 μ)
    (hNorm:(∫x,(g x)^2 ∂μ)=1)(ψ:α→H)(hψ:MemLp ψ 2 μ):
    MemLp (londonGroundPart μ g ψ) 2 μ ∧ MemLp (londonExcitedPart μ g ψ) 2 μ ∧
    (∀x,londonGroundPart μ g ψ x+londonExcitedPart μ g ψ x=ψ x) ∧
    (∫x,inner ℝ (londonGroundPart μ g ψ x) (londonExcitedPart μ g ψ x) ∂μ)=0 := by
  let p:=londonGroundPart μ g ψ
  let q:=londonExcitedPart μ g ψ
  let c:=londonGroundCoefficient μ g ψ
  have hp:=actual_london_ground_part_mass μ g hg hNorm ψ
  have hq:MemLp q 2 μ:=hψ.sub hp.1
  refine ⟨hp.1,hq,fun x=>add_sub_cancel _ _,?_⟩
  have hI:=actual_london_ground_coefficient_integrable μ g ψ hg hψ
  have hI1:Integrable (fun x=>inner ℝ c (g x • ψ x)) μ:=hI.const_inner c
  have hI2:Integrable (fun x=>‖p x‖^2) μ:=hp.1.norm.integrable_sq
  have hEq:(fun x=>inner ℝ (p x) (q x))=
      fun x=>inner ℝ c (g x • ψ x)-‖p x‖^2:=by
    funext x
    unfold q londonExcitedPart
    change inner ℝ (p x) (ψ x-p x)=_
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    unfold p londonGroundPart
    rw [real_inner_smul_left,real_inner_smul_right]
  change (∫x,inner ℝ (p x) (q x) ∂μ)=0
  rw [hEq,integral_sub hI1 hI2,integral_inner hI c,←actual_london_mass_square]
  change inner ℝ c c-(londonMass μ p)^2=0
  rw [real_inner_self_eq_norm_sq,hp.2]
  simp [c]

/-- Ground compression is an actual scalar integral, not a separate
projected potential hypothesis. -/
theorem actual_london_ground_compression_scalar (W:α→ℝ)(hW:AEStronglyMeasurable W μ)
    {a:ℝ}(ha:0≤a)(hBound:∀ᵐx ∂μ,|W x|≤a)
    (g:α→ℝ)(hg:MemLp g 2 μ)(hNorm:(∫x,(g x)^2 ∂μ)=1)(ψ:α→H):
    Integrable (fun x=>W x*(g x)^2) μ ∧
    (∫x,W x*‖londonGroundPart μ g ψ x‖^2 ∂μ)=
      (∫x,W x*(g x)^2 ∂μ)*(londonMass μ (londonGroundPart μ g ψ))^2 := by
  have HI:Integrable (fun x=>W x*(g x)^2) μ:=by
    apply (hg.integrable_sq.const_mul a).mono' (hW.mul hg.integrable_sq.1)
    filter_upwards [hBound] with x hx
    change ‖W x*(g x)^2‖≤a*(g x)^2
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  refine ⟨HI,?_⟩
  let c:=londonGroundCoefficient μ g ψ
  have HP:=actual_london_ground_part_mass μ g hg hNorm ψ
  have hEq:(fun x=>W x*‖londonGroundPart μ g ψ x‖^2)=
      fun x=>(W x*(g x)^2)*‖c‖^2:=by
    funext x
    unfold londonGroundPart
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [hEq,integral_mul_const,HP.2]

/-- Literal normalized ground-state projection and exact neutral
potential Young inequality for any actual local L² wavefunction. -/
theorem actual_london_ground_projection_young (W:α→ℝ)(hW:AEStronglyMeasurable W μ)
    {a β:ℝ}(ha:0≤a)(hβ:0<β)(hBound:∀ᵐx ∂μ,|W x|≤a)
    (g:α→ℝ)(hg:MemLp g 2 μ)(hNorm:(∫x,(g x)^2 ∂μ)=1)
    (ψ:α→H)(hψ:MemLp ψ 2 μ):
    let d:=∫x,W x*(g x)^2 ∂μ
    Integrable (fun x=>W x*‖ψ x‖^2) μ ∧
    -β*(londonMass μ (londonExcitedPart μ g ψ))^2-(|d|+9*a^2/(4*β))*(londonMass μ ψ)^2≤
       ∫x,W x*‖ψ x‖^2 ∂μ := by
  dsimp only
  have Hs:=actual_london_ground_projection_split μ g hg hNorm ψ hψ
  have Hg:=actual_london_ground_compression_scalar μ W hW ha hBound g hg hNorm ψ
  have H:=actual_london_neutral_multiplication_young μ W hW ha hβ hBound
    (londonGroundPart μ g ψ) (londonExcitedPart μ g ψ) Hs.1 Hs.2.1 Hs.2.2.2 Hg.2
  simp only [Hs.2.2.1] at H
  exact H

#print axioms actual_london_ground_coefficient_integrable
#print axioms actual_london_ground_part_mass
#print axioms actual_london_ground_projection_split
#print axioms actual_london_ground_compression_scalar
#print axioms actual_london_ground_projection_young
end
end LondonLower
