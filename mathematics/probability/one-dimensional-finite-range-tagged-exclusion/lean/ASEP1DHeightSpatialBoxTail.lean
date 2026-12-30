import ASEP1DHeightSpatialAllTimeTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightSpatialBoxPairs (R:ℤ) (d:ℝ):Finset (ℤ×ℤ):=
  ((Finset.Icc (-R) R).product (Finset.Icc (-R) R)).filter (fun xy=>xy.1≤xy.2∧(xy.2:ℝ)-xy.1≤d)
theorem actualHeightSpatial_boxAllTimeTail (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (T:NNReal) (d l a:ℝ) (hl:0<l) (hl1:l≤1):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {ω|∃x y:ℤ,|x|≤R∧|y|≤R∧|(y:ℝ)-x|≤d∧∃t:NNReal,t≤T∧a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}≤
      ENNReal.ofReal (((Finset.Icc (-R) R).card:ℝ)^2*(1+2*(T:ℝ)*heightLabVariationRate S p R L)*2*Real.exp (d*l^2-l*a)):=by
  let I:=heightSpatialBoxPairs R d
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun xy:ℤ×ℤ=>{ω|∃t:NNReal,t≤T∧a≤|actualCenteredHeight S ρ p ω xy.2 t-actualCenteredHeight S ρ p ω xy.1 t|}
  let B:=(1+2*(T:ℝ)*heightLabVariationRate S p R L)*2*Real.exp (d*l^2-l*a)
  have hsub:{ω|∃x y:ℤ,|x|≤R∧|y|≤R∧|(y:ℝ)-x|≤d∧∃t:NNReal,t≤T∧a≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}⊆⋃i∈I,E i:=by
    rintro ω ⟨x,y,hx,hy,hd,t,ht,ha⟩
    by_cases hxy:x≤y
    · refine Set.mem_iUnion.mpr ⟨(x,y),Set.mem_iUnion.mpr ⟨?_,t,ht,ha⟩⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),Finset.mem_Icc.mpr (abs_le.mp hy)⟩,hxy,(le_abs_self _).trans hd⟩
    · refine Set.mem_iUnion.mpr ⟨(y,x),Set.mem_iUnion.mpr ⟨?_,t,ht,?_⟩⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hy),Finset.mem_Icc.mpr (abs_le.mp hx)⟩,le_of_not_ge hxy,?_⟩
        rw [abs_sub_comm] at hd
        exact (le_abs_self _).trans hd
      · simpa [abs_sub_comm] using ha
  have hRate:0≤heightLabVariationRate S p R L:=mul_nonneg (Finset.sum_nonneg fun i _=>hp _) (Nat.cast_nonneg _)
  have hB:0≤B:=by unfold B;positivity
  have HH(i:ℤ×ℤ)(hi:i∈I):ENNReal.ofReal ρ*μ (E i)≤ENNReal.ofReal B:=by
    obtain ⟨hmem,horder,hd⟩:=Finset.mem_filter.mp hi
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hmem
    have H:=actualHeightSpatial_allTimeTail S hS hSym ρ hρ hρ1 p hp hpos i.1 i.2 horder R L hR hL (abs_le.mpr (Finset.mem_Icc.mp hx)) (abs_le.mpr (Finset.mem_Icc.mp hy)) hZ T l a hl hl1
    apply H.trans
    apply ENNReal.ofReal_le_ofReal
    unfold B
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) _
  have hcard:I.card≤(Finset.Icc (-R) R).card^2:=by
    unfold I heightSpatialBoxPairs
    exact (Finset.card_filter_le _ _).trans_eq (by change #((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R))=_;rw [Finset.card_product,pow_two])
  apply (mul_le_mul_left' (measure_mono hsub) _).trans
  apply (mul_le_mul_left' (heightFinite_unionMeasure μ I E) _).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum HH).trans
  rw [Finset.sum_const,←ENNReal.ofReal_nsmul,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hc:(I.card:ℝ)≤((Finset.Icc (-R) R).card:ℝ)^2:=by exact_mod_cast hcard
  have H:=mul_le_mul_of_nonneg_right hc hB
  convert H using 1 <;> unfold B <;> ring
#print axioms actualHeightSpatial_boxAllTimeTail
end
end ASEP1D
