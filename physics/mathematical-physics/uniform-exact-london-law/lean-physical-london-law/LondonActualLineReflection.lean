import LondonActualPlaneOddGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def londonLineReflection (e:E):E≃ₗᵢ[ℝ] E:=(Submodule.span ℝ {e}).reflection

lemma london_line_reflection_formula (e x:E)(he:‖e‖=1):
    londonLineReflection e x=(2*inner ℝ e x) • e-x:=by
  unfold londonLineReflection
  rw [Submodule.reflection_apply,Submodule.starProjection_singleton,he,one_pow,RCLike.ofReal_real_eq_id, id_eq,div_one]
  module

lemma london_line_reflection_inv (e x:E):londonLineReflection e (londonLineReflection e x)=x:=by
  conv_lhs => arg 1; rw [←show (londonLineReflection e).symm=londonLineReflection e from Submodule.reflection_symm]
  exact (londonLineReflection e).symm_apply_apply x

lemma london_line_reflection_plane (e x:E)(he:‖e‖=1)(hx:inner ℝ e x=0):londonLineReflection e x=-x:=by
  rw [london_line_reflection_formula e x he,hx,mul_zero,zero_smul,_root_.zero_sub]

/-- In dimension three the product of the first two line reflections
is the third line reflection. This gives a finite exact parity split
without imposing extra reflection symmetry on globally odd waves. -/
theorem actual_london_line_reflection_product (b:OrthonormalBasis (Fin 3) ℝ E)(x:E):
    londonLineReflection (b 0) (londonLineReflection (b 1) x)=londonLineReflection (b 2) x ∧
    londonLineReflection (b 1) (londonLineReflection (b 0) x)=londonLineReflection (b 2) x:=by
  let t:=fun i:Fin 3=>inner ℝ (b i) x
  have hSum:(∑i:Fin 3,t i • b i)=x:=by simpa only [t,OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  rw [Fin.sum_univ_three] at hSum
  have h0:inner ℝ (b 0) (b 1)=0:=b.orthonormal.2 (by decide)
  have h1:inner ℝ (b 1) (b 0)=0:=b.orthonormal.2 (by decide)
  have H0:inner ℝ (b 0) (londonLineReflection (b 1) x)= -t 0:=by
    rw [london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),inner_sub_right,real_inner_smul_right,h0,mul_zero,_root_.zero_sub]
  have H1:inner ℝ (b 1) (londonLineReflection (b 0) x)= -t 1:=by
    rw [london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),inner_sub_right,real_inner_smul_right,h1,mul_zero,_root_.zero_sub]
  constructor
  · rw [london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),H0,london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _)]
    change (2*(-t 0))•b 0-((2*t 1)•b 1-x)=(2*t 2)•b 2-x
    rw [←hSum]
    module
  · rw [london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),H1,london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _),london_line_reflection_formula _ _ (b.orthonormal.norm_eq_one _)]
    change (2*(-t 1))•b 1-((2*t 0)•b 0-x)=(2*t 2)•b 2-x
    rw [←hSum]
    module

#print axioms actual_london_line_reflection_product
end
end LondonLower
