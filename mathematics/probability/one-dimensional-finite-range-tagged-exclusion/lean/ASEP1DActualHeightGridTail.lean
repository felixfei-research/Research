import ASEP1DLabCenteredTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem actualHeightSpatial_gridTail {ι:Type*} (I:Finset ι) (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (x y:ι→ℤ) (t:ι→NNReal) (N l a:ℝ) (hl:0<l) (hl1:l≤1)
    (hN:∀i∈I,|(y i:ℝ)-x i|≤N):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|∃i∈I,a≤|actualCenteredHeight S ρ p ω (y i) (t i)-actualCenteredHeight S ρ p ω (x i) (t i)|}≤
      ENNReal.ofReal ((I.card:ℝ)*2*Real.exp (N*l^2-l*a)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun i=>{ω|a≤|actualCenteredHeight S ρ p ω (y i) (t i)-actualCenteredHeight S ρ p ω (x i) (t i)|}
  have he:{ω|∃i∈I,a≤|actualCenteredHeight S ρ p ω (y i) (t i)-actualCenteredHeight S ρ p ω (x i) (t i)|}=⋃i∈I,E i:=by ext ω;simp [E]
  rw [he]
  apply (mul_le_mul_left' (measure_biUnion_finset_le (μ:=μ) I E) _).trans
  rw [Finset.mul_sum]
  have H(i:ι)(hi:i∈I):ENNReal.ofReal ρ*μ (E i)≤ENNReal.ofReal (2*Real.exp (N*l^2-l*a)):=by
    by_cases h:x i≤y i
    · apply (actualHeightSpatial_tail S hS hSym ρ hρ hρ1 p hp hpos (x i) (y i) h (t i) l a hl hl1).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      have H:((y i:ℝ)-x i)≤N:=(le_abs_self _).trans (hN i hi)
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right H (sq_nonneg _)) _
    · have hh:y i≤x i:=le_of_not_ge h
      have he':E i={ω|a≤|actualCenteredHeight S ρ p ω (x i) (t i)-actualCenteredHeight S ρ p ω (y i) (t i)|}:=by
        ext ω
        change (a≤|actualCenteredHeight S ρ p ω (y i) (t i)-actualCenteredHeight S ρ p ω (x i) (t i)|)↔a≤|actualCenteredHeight S ρ p ω (x i) (t i)-actualCenteredHeight S ρ p ω (y i) (t i)|
        rw [abs_sub_comm]
      rw [he']
      apply (actualHeightSpatial_tail S hS hSym ρ hρ hρ1 p hp hpos (y i) (x i) hh (t i) l a hl hl1).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      have HH:((x i:ℝ)-y i)≤N:=by
        have v:=hN i hi
        rw [abs_sub_comm] at v
        exact (le_abs_self _).trans v
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right HH (sq_nonneg _)) _
  apply (Finset.sum_le_sum H).trans
  rw [Finset.sum_const,←ENNReal.ofReal_nsmul,nsmul_eq_mul,mul_assoc]
theorem actualHeightSpatial_gridTail_quadratic {ι:Type*} (I:Finset ι) (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (x y:ι→ℤ) (t:ι→NNReal) (N a:ℝ) (hNp:0<N) (ha:0<a) (haN:a≤2*N)
    (hN:∀i∈I,|(y i:ℝ)-x i|≤N):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|∃i∈I,a≤|actualCenteredHeight S ρ p ω (y i) (t i)-actualCenteredHeight S ρ p ω (x i) (t i)|}≤
      ENNReal.ofReal ((I.card:ℝ)*2*Real.exp (-(a^2)/(4*N))) :=by
  have hl:0<a/(2*N):=by positivity
  have hle:a/(2*N)≤1:=(div_le_one (by positivity)).mpr haN
  have H:=actualHeightSpatial_gridTail I S hS hSym ρ hρ hρ1 p hp hpos x y t N (a/(2*N)) a hl hle hN
  rw [show N*(a/(2*N))^2-a/(2*N)*a=-(a^2)/(4*N) by field_simp;ring] at H
  exact H
#print axioms actualHeightSpatial_gridTail
#print axioms actualHeightSpatial_gridTail_quadratic
end
end ASEP1D
