import SteklovRadialIntegralConversion

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovRadialIntegral (K : DiameterAlignedBody) (c : Plane) (i : Fin 4)
    (g : Plane→ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ r in Ioo (0:ℝ) (steklovRadialRadius K c i t),
      ENNReal.ofReal r*g (c+r • steklovSquareDir i t)

theorem steklov_radial_integral_measurable (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) (g : Plane→ℝ≥0∞) (hg : Measurable g) :
    Measurable (steklovRadialIntegral K c i g) := by
  let R:=steklovRadialRadius K c i
  let S : Set (ℝ×ℝ):={p | p.2∈Ioo (0:ℝ) (R p.1)}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((steklov_radius_continuous K hc i).measurable.comp measurable_fst))
  let F : ℝ×ℝ→ℝ≥0∞ := fun p=>ENNReal.ofReal p.2*g (c+p.2 • steklovSquareDir i p.1)
  have hV := (steklov_square_direction_lip i).continuous.measurable
  have hF : Measurable F := by
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul
      (hg.comp (measurable_const.add (measurable_snd.smul (hV.comp measurable_fst))))
  have H := (hF.indicator hS).lintegral_prod_right' (ν:=volume)
  have he : steklovRadialIntegral K c i g = fun t=>∫⁻ r : ℝ,S.indicator F (t,r) := by
    funext t
    unfold steklovRadialIntegral
    rw [←lintegral_indicator measurableSet_Ioo]
    rfl
  rw [he]
  exact H

#print axioms steklov_radial_integral_measurable
end SharpSteklov
