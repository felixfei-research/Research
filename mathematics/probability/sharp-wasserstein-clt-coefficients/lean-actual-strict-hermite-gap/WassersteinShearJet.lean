import WassersteinGaussianCoordinates

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

theorem commutator_second_jet (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (x y a b : ℝ) (hfd : HasDerivAt f a y) (hgd : HasDerivAt g b x) :
    Tendsto (fun s => ((commutator f g hf hg s (x,y)).1-x)/s^2) (𝓝[≠] 0) (𝓝 (-(a*g x))) ∧
    Tendsto (fun s => ((commutator f g hf hg s (x,y)).2-y)/s^2) (𝓝[≠] 0) (𝓝 (b*f y)) := by
  let A (s : ℝ) := x+s*f y
  let B (s : ℝ) := y+s*g (A s)
  let C (s : ℝ) := A s-s*f (B s)
  have A0 : A 0=x := by simp [A]
  have B0 : B 0=y := by simp [B]
  have C0 : C 0=x := by simp [A,C]
  have hA : HasDerivAt A (f y) 0 := by
    simpa [A] using ((hasDerivAt_id (0:ℝ)).mul_const (f y)).const_add x
  have hga : HasDerivAt (g ∘ A) (b*f y) 0 := hgd.comp_of_eq _ hA A0.symm
  have hB : HasDerivAt B (g x) 0 := by
    simpa [B, Function.comp_apply,A0] using ((hasDerivAt_id (0:ℝ)).mul hga).const_add y
  have hfb : HasDerivAt (f ∘ B) (a*g x) 0 := hfd.comp_of_eq _ hB B0.symm
  have hC : HasDerivAt C 0 0 := by
    simpa [C, Function.comp_apply,B0] using hA.sub ((hasDerivAt_id (0:ℝ)).mul hfb)
  have hgc : HasDerivAt (g ∘ C) 0 0 := by
    simpa using hgd.comp_of_eq _ hC C0.symm
  have hD : HasDerivAt (fun s => g (A s) - g (C s)) (b*f y) 0 := by simpa using hga.sub hgc
  constructor
  · have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hfb).neg
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    have ec := congrArg Prod.fst (commutator_coordinates f g hf hg s x y)
    dsimp only at ec
    rw [ec]
    simp only [Function.comp_apply,zero_add,smul_eq_mul,B0]
    change -(s⁻¹*(f (B s)-f y)) = (x+s*f y-s*f (B s)-x)/s^2
    field_simp
    <;> ring
  · have hh := hasDerivAt_iff_tendsto_slope_zero.mp hD
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    have ec := congrArg Prod.snd (commutator_coordinates f g hf hg s x y)
    dsimp only at ec
    rw [ec]
    simp only [zero_add,A0,C0,sub_self,sub_zero,smul_eq_mul]
    change s⁻¹ * (g (A s)-g (C s)) = (y+s*g (A s)-s*g (C s)-y)/s^2
    field_simp
    <;> ring

end HermiteGap
