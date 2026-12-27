import LondonActualComplexOddL2

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open LondonOperator RealComplexification
open scoped BigOperators ENNReal Topology InnerProductSpace LinearPMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Complete physical complex form space with the literal real and
imaginary shifted Coulomb forms, embedded in the actual complex odd
L² space via the proven unitary. -/
def londonComplexPhysicalEmbedding (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    RealComplexification (LondonActualEnergyHilbert μ hDim b) →L[ℂ] londonComplexOddL2Sector μ :=
  (londonComplexOddUnitary μ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (RealComplexification.lift (londonOddPhysicalEmbedding μ hDim b))

lemma londonComplexPhysicalEmbedding_read (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (u:RealComplexification (LondonActualEnergyHilbert μ hDim b)):
    londonComplexPhysicalEmbedding μ hDim b u=
      londonComplexOddUnitary μ (RealComplexification.lift (londonOddPhysicalEmbedding μ hDim b) u) := rfl

theorem londonComplexPhysicalEmbedding_dense (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    DenseRange (londonComplexPhysicalEmbedding μ hDim b) :=
  (londonComplexOddUnitary μ).surjective.denseRange.comp
    (RealComplexification.lift_dense _ (londonOddPhysicalEmbedding_dense μ hDim b))
    (londonComplexOddUnitary μ).continuous

def londonActualComplexOddOperator (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    londonComplexOddL2Sector μ →ₗ.[ℂ] londonComplexOddL2Sector μ :=
  formOperator (londonComplexPhysicalEmbedding μ hDim b) (londonComplexPhysicalEmbedding_dense μ hDim b)

def londonActualComplexOddInverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    londonComplexOddL2Sector μ →L[ℂ] londonComplexOddL2Sector μ :=
  formResolvent (londonComplexPhysicalEmbedding μ hDim b)

theorem actual_london_complex_odd_operator_selfadjoint (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    IsSelfAdjoint (londonActualComplexOddOperator μ hDim b) :=
  formOperator_selfadjoint _ _

lemma london_complex_odd_inverse_graph (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y:londonComplexOddL2Sector μ):
    (x,y)∈(londonActualComplexOddOperator μ hDim b).graph↔
      londonActualComplexOddInverse μ hDim b y=x :=
  rangeInverse_graph _ _ _ _

/-- The actual complex operator is the physical complex Friedrichs
realization: its real and imaginary wavefunctions satisfy precisely
the established literal physical Coulomb form graph, with no abstract
spectral input. -/
theorem actual_london_complex_odd_operator_friedrichs (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y:londonComplexOddL2Sector μ):
    let X:=(londonComplexOddUnitary μ).symm x
    let Y:=(londonComplexOddUnitary μ).symm y
    (x,y)∈(londonActualComplexOddOperator μ hDim b).graph↔
      londonOddFriedrichsGraph μ hDim b (re X).val (re Y).val ∧
        londonOddFriedrichsGraph μ hDim b (im X).val (im Y).val := by
  intro X Y
  let U:=londonComplexOddUnitary μ
  let J:=londonOddPhysicalEmbedding μ hDim b
  have hx:U X=x:=U.apply_symm_apply x
  have hy:U Y=y:=U.apply_symm_apply y
  unfold londonActualComplexOddOperator
  rw [formOperator_graph_iff]
  constructor
  · rintro ⟨u,hu,hForm⟩
    have hParts:RealComplexification.lift J u=X:=by
      apply U.injective
      rw [hx]
      exact hu
    have hR:J (re u)=re X:=congrArg RealComplexification.re hParts
    have hI:J (im u)=im X:=congrArg RealComplexification.im hParts
    have H (v:RealComplexification (LondonActualEnergyHilbert μ hDim b)):
        ⟪u,v⟫_ℂ=⟪Y,RealComplexification.lift J v⟫_ℂ:=by
      rw [hForm v,londonComplexPhysicalEmbedding_read,←hy,U.inner_map_map]
    refine ⟨⟨(re Y).property,re u,congrArg Subtype.val hR,?_⟩,
      ⟨(im Y).property,im u,congrArg Subtype.val hI,?_⟩⟩
    · intro v
      have HH:=congrArg Complex.re (H (mk v 0))
      simp only [RealComplexification.inner_re,re_mk,im_mk,RealComplexification.lift_re,
        RealComplexification.lift_im,map_zero,inner_zero_right,add_zero] at HH
      rw [Submodule.coe_inner] at HH
      exact HH
    · intro v
      have HH:=congrArg Complex.re (H (mk 0 v))
      simp only [RealComplexification.inner_re,re_mk,im_mk,RealComplexification.lift_re,
        RealComplexification.lift_im,map_zero,inner_zero_right,zero_add] at HH
      rw [Submodule.coe_inner] at HH
      exact HH
  · rintro ⟨⟨_,u,hu,hU⟩,⟨_,v,hv,hV⟩⟩
    have hR:J u=re X:=Subtype.ext hu
    have hI:J v=im X:=Subtype.ext hv
    refine ⟨mk u v,?_ ,?_⟩
    · rw [londonComplexPhysicalEmbedding_read]
      change U (RealComplexification.lift J (mk u v))=x
      rw [←hx]
      congr 1
      apply RealComplexification.ext
      · simpa only [RealComplexification.lift_re,re_mk] using hR
      · simpa only [RealComplexification.lift_im,im_mk] using hI
    · intro w
      rw [londonComplexPhysicalEmbedding_read,←hy,U.inner_map_map]
      apply Complex.ext
      · simp only [RealComplexification.inner_re,re_mk,im_mk,RealComplexification.lift_re,
          RealComplexification.lift_im]
        rw [Submodule.coe_inner,Submodule.coe_inner,hU,hV]
        rfl
      · simp only [RealComplexification.inner_im,re_mk,im_mk,RealComplexification.lift_re,
          RealComplexification.lift_im]
        rw [Submodule.coe_inner,Submodule.coe_inner,hU,hV]
        rfl

def londonComplexPhysicalC6Source (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1) :
    londonComplexOddL2Sector μ :=
  londonComplexOddUnitary μ (mk (londonOddPhysicalC6Source μ hDim e he) 0)

/-- The source in the complex Hilbert space is the same real physical
dipole source, not a new variational coefficient. -/
theorem londonComplexPhysicalC6Source_ae (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1) :
    ∀ᵐp ∂μ.prod μ,(londonComplexPhysicalC6Source μ hDim e he:Lp ℂ 2 (μ.prod μ)) p =
      (londonC6SourceLp μ hDim e he p:ℂ) := by
  have H:=londonComplexOddRead_ae μ (mk (londonOddPhysicalC6Source μ hDim e he) 0)
  filter_upwards [H,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ.prod μ)] with p hp hz
  change londonComplexOddReadLinear μ (mk (londonOddPhysicalC6Source μ hDim e he) 0) p=_
  rw [hp,re_mk,im_mk]
  change _+(0:Lp ℝ 2 (μ.prod μ)) p*Complex.I=_
  rw [hz]
  simp [londonOddPhysicalC6Source]

/-- The canonical C6 in the proven uniform weak London law equals the
actual complex self-adjoint two-atom operator inverse pairing appearing
in the conventional statement. Both the real and imaginary parts are
identified with the literal real Coulomb form; the source is real. -/
theorem actual_london_C6_complex_selfadjoint_resolvent (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (e:E)(he:‖e‖=1):
    let A:=londonActualComplexOddOperator μ hDim b
    let source:=londonComplexPhysicalC6Source μ hDim e he
    let R:=londonActualComplexOddInverse μ hDim b
    IsSelfAdjoint A ∧ (∀ x y,(x,y)∈A.graph ↔ R y=x) ∧ (R source,source)∈A.graph ∧
      (londonActualCanonicalC6 μ hDim b e he:ℂ)=⟪source,R source⟫_ℂ := by
  intro A source R
  let U:=londonComplexOddUnitary μ
  let s:=londonOddPhysicalC6Source μ hDim e he
  let w:=londonActualOddOperatorInverse μ hDim b s
  have hReal:(w,s)∈(londonActualOddOperator μ hDim b).graph:=
    ((actual_london_odd_operator_gap_inverse μ hDim b).2 _ _).2 rfl
  have hGraph:= (actual_london_odd_operator_friedrichs_graph μ hDim b w s).1 hReal
  have h0:londonOddFriedrichsGraph μ hDim b (0:Lp ℝ 2 (μ.prod μ)) 0:=by
    refine ⟨(0:londonOddL2Sector μ).property,0,map_zero _,?_⟩
    intro v;simp
  have hg:(U (mk w 0),source)∈A.graph:=by
    apply (actual_london_complex_odd_operator_friedrichs μ hDim b _ _).2
    change londonOddFriedrichsGraph μ hDim b (re (U.symm (U (mk w 0)))).val
      (re (U.symm (U (mk s 0)))).val ∧
      londonOddFriedrichsGraph μ hDim b (im (U.symm (U (mk w 0)))).val
      (im (U.symm (U (mk s 0)))).val
    rw [U.symm_apply_apply,U.symm_apply_apply,re_mk,re_mk,im_mk,im_mk]
    exact ⟨hGraph,h0⟩
  have hR:R source=U (mk w 0):=(london_complex_odd_inverse_graph μ hDim b _ _).1 hg
  refine ⟨actual_london_complex_odd_operator_selfadjoint μ hDim b,
    london_complex_odd_inverse_graph μ hDim b,
    (london_complex_odd_inverse_graph μ hDim b _ _).2 rfl,?_⟩
  rw [hR]
  change (londonActualCanonicalC6 μ hDim b e he:ℂ)=⟪U (mk s 0),U (mk w 0)⟫_ℂ
  rw [U.inner_map_map]
  apply Complex.ext
  · rw [Complex.ofReal_re,RealComplexification.inner_re,re_mk,re_mk,im_mk,im_mk,inner_zero_left,add_zero]
    exact (actual_london_C6_selfadjoint_operator_inverse μ hDim b e he).2.2
  · rw [Complex.ofReal_im,RealComplexification.inner_im,re_mk,re_mk,im_mk,im_mk,inner_zero_left,inner_zero_right];norm_num

#print axioms londonComplexPhysicalEmbedding_dense
#print axioms actual_london_complex_odd_operator_selfadjoint
#print axioms actual_london_complex_odd_operator_friedrichs
#print axioms londonComplexPhysicalC6Source_ae
#print axioms actual_london_C6_complex_selfadjoint_resolvent
end
end LondonLower
