import IwaniecActualLpNormingVector
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {μ:Measure α}

theorem actual_holder_inner_integral_norm (f g:α→E) (p q:ℝ) (hpq:p.HolderConjugate q)
    (hf:MemLp f (ENNReal.ofReal p) μ) (hg:MemLp g (ENNReal.ofReal q) μ) :
    ‖∫ x,inner ℂ (f x) (g x) ∂μ‖≤‖hf.toLp f‖*‖hg.toLp g‖ := by
  have hp:(0:ℝ)<p:=lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpq).1
  have hq:(0:ℝ)<q:=lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpq.symm).1
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q):=hpq.ennrealOfReal
  have hI:Integrable (fun x=>‖f x‖*‖g x‖) μ:=hf.norm.integrable_mul hg.norm
  calc
    _≤∫ x,‖inner ℂ (f x) (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ x,‖f x‖*‖g x‖ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) hI
      (Eventually.of_forall fun _=>norm_inner_le_norm _ _)
    _≤_ := by rw [actual_Lp_norm_eq_power_root μ p hp f hf,actual_Lp_norm_eq_power_root μ q hq g hg]
              exact integral_mul_norm_le_Lp_mul_Lq hpq hf hg

variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "H" => Lp W 2 (volume:Measure V)

theorem actual_Hodge_L2_selfadjoint_pair (f g:H) :
    inner ℂ (actualHodgeL2 f) g = inner ℂ f (actualHodgeL2 g) := by
  nth_rw 1 [←actual_hodge_L2_involution g]
  exact actualHodgeL2.inner_map_map f (actualHodgeL2 g)

theorem actual_Hodge_L2_integral_selfadjoint (f g:H) :
    (∫ x:V,inner ℂ (actualHodgeL2 f x) (g x)) = ∫ x:V,inner ℂ (f x) (actualHodgeL2 g x) := by
  exact actual_Hodge_L2_selfadjoint_pair f g

theorem actual_Hodge_dual_test_bound (f g:V→W) (p q:ℝ)
    [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)] (hpq:p.HolderConjugate q) (hq:2<q)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hf2:MemLp f 2 volume)
    (hg:MemLp g (ENNReal.ofReal q) volume) (hg2:MemLp g 2 volume) :
    ‖∫ x:V,inner ℂ (actualHodgeL2 (hf2.toLp f) x) (g x)‖ ≤
      (q-1)*‖hf.toLp f‖*‖hg.toLp g‖ := by
  have h1 := actual_Hodge_L2_integral_selfadjoint (hf2.toLp f) (hg2.toLp g)
  have h2 := actual_Hodge_Lp_intersection_agreement q hq g hg hg2
  have hleft : (∫ x:V,inner ℂ (actualHodgeL2 (hf2.toLp f) x) (g x))=
      ∫ x:V,inner ℂ (actualHodgeL2 (hf2.toLp f) x) (hg2.toLp g x) := by
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx]
  have hright : (∫ x:V,inner ℂ (hf2.toLp f x) (actualHodgeL2 (hg2.toLp g) x))=
      ∫ x:V,inner ℂ (f x) (actualHodgeLpUpper q hq (hg.toLp g) x) := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp,h2] with x hx hy
    rw [hx,hy]
  rw [hleft,h1,hright]
  have hA:= actual_holder_inner_integral_norm f (actualHodgeLpUpper q hq (hg.toLp g)) p q hpq hf (Lp.memLp _)
  rw [Lp.toLp_coeFn] at hA
  have hB:‖actualHodgeLpUpper q hq (hg.toLp g)‖≤(q-1)*‖hg.toLp g‖:=
    ((actualHodgeLpUpper q hq).le_opNorm _).trans (mul_le_mul_of_nonneg_right (actual_Hodge_Lp_upper q hq) (norm_nonneg _))
  calc
    _≤‖hf.toLp f‖*‖actualHodgeLpUpper q hq (hg.toLp g)‖:=hA
    _≤‖hf.toLp f‖*((q-1)*‖hg.toLp g‖):=mul_le_mul_of_nonneg_left hB (norm_nonneg (hf.toLp f))
    _=_:=by ring

#print axioms IwaniecMartin.actual_holder_inner_integral_norm
#print axioms IwaniecMartin.actual_Hodge_L2_selfadjoint_pair
#print axioms IwaniecMartin.actual_Hodge_L2_integral_selfadjoint
#print axioms IwaniecMartin.actual_Hodge_dual_test_bound
end IwaniecMartin
