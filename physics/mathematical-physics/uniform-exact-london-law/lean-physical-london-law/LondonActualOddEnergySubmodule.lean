import LondonActualPairOddGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal vector space of compact smooth odd/odd physical waves;
energy norm depends on the explicitly indexed measure, basis and
physical dimension. The radius is a support witness, not data. -/
def londonOddSmoothSubmodule (μ:Measure E) [IsAddHaarMeasure μ] (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):Submodule ℝ (E×E→ℝ) where
  carrier:={f | ContDiff ℝ 1 f ∧ (∀x z:E,f (-x,z)= -f (x,z)) ∧ (∀x z:E,f (x,-z)= -f (x,z)) ∧
    ∃R:ℝ,0≤R ∧ (∀x z:E,R≤‖x‖→f (x,z)=0) ∧ (∀x z:E,R≤‖z‖→f (x,z)=0)}
  zero_mem':=by
    refine ⟨contDiff_const,?_,?_,0,le_rfl,?_,?_⟩ <;> simp
  add_mem':=by
    intro f g hf hg
    obtain ⟨hfs,hfl,hfr,R,hR,hfL,hfR⟩:=hf
    obtain ⟨hgs,hgl,hgr,S,hS,hgL,hgR⟩:=hg
    refine ⟨hfs.add hgs,?_,?_,max R S,hR.trans (le_max_left _ _),?_,?_⟩
    · intro x z;simp only [Pi.add_apply,hfl,hgl,neg_add_rev,add_comm]
    · intro x z;simp only [Pi.add_apply,hfr,hgr,neg_add_rev,add_comm]
    · intro x z h;change f (x,z)+g (x,z)=0;rw [hfL _ _ ((le_max_left _ _).trans h),hgL _ _ ((le_max_right _ _).trans h),add_zero]
    · intro x z h;change f (x,z)+g (x,z)=0;rw [hfR _ _ ((le_max_left _ _).trans h),hgR _ _ ((le_max_right _ _).trans h),add_zero]
  smul_mem':=by
    intro a f hf
    obtain ⟨hfs,hfl,hfr,R,hR,hfL,hfR⟩:=hf
    refine ⟨contDiff_const.smul hfs,?_,?_,R,hR,?_,?_⟩
    · intro x z;change a*f (-x,z)= -(a*f (x,z));rw [hfl,mul_neg]
    · intro x z;change a*f (x,-z)= -(a*f (x,z));rw [hfr,mul_neg]
    · intro x z h;change a*f (x,z)=0;rw [hfL _ _ h,mul_zero]
    · intro x z h;change a*f (x,z)=0;rw [hfR _ _ h,mul_zero]

abbrev LondonOddSmoothCore (μ:Measure E) [IsAddHaarMeasure μ] (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):=↥(londonOddSmoothSubmodule μ hDim b)

variable {μ}
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

lemma london_core_smooth (f:LondonOddSmoothCore μ hDim b):ContDiff ℝ 1 (f: E×E→ℝ):=f.2.1

def london_core_to_compact_pair (f:LondonOddSmoothCore μ hDim b):LondonCompactOddPair E where
  wave:=fun x z=>f.val (x,z)
  smooth:=f.2.1
  oddLeft:=f.2.2.1
  oddRight:=f.2.2.2.1
  radius:=Classical.choose f.2.2.2.2
  radius_nonneg:=(Classical.choose_spec f.2.2.2.2).1
  suppL:=(Classical.choose_spec f.2.2.2.2).2.1
  suppR:=(Classical.choose_spec f.2.2.2.2).2.2

def london_compact_pair_to_core (ψ:LondonCompactOddPair E):LondonOddSmoothCore μ hDim b:=
    ⟨fun p=>ψ.wave p.1 p.2,ψ.smooth,ψ.oddLeft,ψ.oddRight,ψ.radius,ψ.radius_nonneg,ψ.suppL,ψ.suppR⟩

lemma london_core_surj_compact (f:LondonOddSmoothCore μ hDim b):
    (london_compact_pair_to_core (μ:=μ) (hDim:=hDim) (b:=b) (london_core_to_compact_pair f))=f:=by
  apply Subtype.ext;rfl

lemma london_core_mass_memLp (f:LondonOddSmoothCore μ hDim b):MemLp (f: E×E→ℝ) 2 (μ.prod μ):=
  let ψ:=london_core_to_compact_pair f
  (actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b).1

/-- Exact coercivity on the concrete odd smooth vector space, not
an assumed pre-Hilbert structure. -/
theorem actual_london_odd_core_coercive (f:LondonOddSmoothCore μ hDim b):
    (3/4:ℝ)*(∫p:E×E,(f.val p)^2 ∂μ.prod μ)≤londonPairAtomicForm μ b (london_core_to_compact_pair f).wave:=
  actual_london_pair_odd_gap μ hDim b (london_core_to_compact_pair f)

#print axioms actual_london_odd_core_coercive
end
end LondonLower
