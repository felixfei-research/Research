import LondonActualAtomicMultipliers
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_atomic_literal_graph_add (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hF:HasCompactSupport f)(hG:HasCompactSupport g):
    londonAtomicLiteralGraph μ (f+g) (hf.add hg) (hF.add hG)=londonAtomicLiteralGraph μ f hf hF+londonAtomicLiteralGraph μ g hg hG:=by
  apply Prod.ext
  · exact MemLp.toLp_add (hf.continuous.memLp_of_hasCompactSupport hF) (hg.continuous.memLp_of_hasCompactSupport hG)
  · have H:∀x:E,londonAtomicGradient (f+g) x=londonAtomicGradient f x+londonAtomicGradient g x:=by
      intro x
      have H:=((london_atomic_gradient_actual f hf).2 x).add ((london_atomic_gradient_actual g hg).2 x)
      have HH:HasFDerivAt (f+g) (innerSL ℝ (londonAtomicGradient f x+londonAtomicGradient g x)) x:=by convert H using 1;simp
      exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (f+g) (hf.add hg)).2 x).unique HH)
    change ((london_atomic_grad_memLp μ (f+g) (hf.add hg) (hF.add hG)).toLp _)=(london_atomic_grad_memLp μ f hf hF).toLp _+(london_atomic_grad_memLp μ g hg hG).toLp _
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall H

lemma london_atomic_literal_graph_zero:
    londonAtomicLiteralGraph μ (0:E→ℝ) contDiff_const HasCompactSupport.zero=0:=by
  have H:=london_atomic_literal_graph_smul μ (0:ℝ) (0:E→ℝ) contDiff_const HasCompactSupport.zero
  simpa using H

/-- Literal Dirichlet core consists of actual compact C¹ physical
orbitals whose supports lie strictly inside the prescribed ball.
Its closure is an actual graph-domain submodule, not an imposed
spectral model. -/
def londonAtomicDirichletCore (ℓ:ℝ):Submodule ℝ (LondonAtomicH1Graph μ) where
  carrier:={u | ∃(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f),
    (∃ r:ℝ,r<ℓ ∧ ∀x:E,r≤‖x‖→f x=0) ∧ u=londonAtomicLiteralGraph μ f hf hS}
  zero_mem':=by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,⟨ℓ-1,by linarith,fun _ _=>rfl⟩,?_⟩
    exact (london_atomic_literal_graph_zero μ).symm
  add_mem':=by
    intro u v hu hv
    obtain ⟨f,hf,hF,⟨r,hr,hs⟩,rfl⟩:=hu
    obtain ⟨g,hg,hG,⟨t,ht,hT⟩,rfl⟩:=hv
    refine ⟨f+g,hf.add hg,hF.add hG,⟨max r t,max_lt hr ht,?_⟩,?_⟩
    · intro x hx
      simp [hs x ((le_max_left _ _).trans hx),hT x ((le_max_right _ _).trans hx)]
    · exact (london_atomic_literal_graph_add μ f g hf hg hF hG).symm
  smul_mem':=by
    intro a u hu
    obtain ⟨f,hf,hF,⟨r,hr,hs⟩,rfl⟩:=hu
    refine ⟨a•f,contDiff_const.smul hf,hF.smul_left,⟨r,hr,?_⟩,?_⟩
    · intro x hx
      simp [Pi.smul_apply,hs x hx]
    · exact (london_atomic_literal_graph_smul μ a f hf hF).symm

def londonAtomicDirichlet (ℓ:ℝ):Submodule ℝ (LondonAtomicH1Graph μ):=(londonAtomicDirichletCore μ ℓ).topologicalClosure

lemma london_atomic_dirichlet_closed (ℓ:ℝ):IsClosed (londonAtomicDirichlet μ ℓ:Set (LondonAtomicH1Graph μ)):=
  (londonAtomicDirichletCore μ ℓ).isClosed_topologicalClosure

lemma london_atomic_dirichlet_in_atomic (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    u∈londonAtomicClosedH1Set μ:=by
  change u∈closure (londonAtomicDirichletCore μ ℓ:Set (LondonAtomicH1Graph μ)) at hu
  apply closure_mono _ hu
  intro p hp
  obtain ⟨f,hf,hF,_,hEq⟩:=hp
  exact ⟨f,hf,hF,hEq⟩

lemma london_atomic_dirichlet_core_mem (ℓ r:ℝ)(hr:r<ℓ)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(hSupp:∀x:E,r≤‖x‖→f x=0):
    londonAtomicLiteralGraph μ f hf hS∈londonAtomicDirichlet μ ℓ:=
  (londonAtomicDirichletCore μ ℓ).le_topologicalClosure ⟨f,hf,hS,⟨r,hr,hSupp⟩,rfl⟩

/-- The actual Dirichlet closed form imposes zero exterior support in
L². This is proved by a bounded indicator multiplier, not assumed. -/
theorem actual_london_dirichlet_zero_exterior (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    ∀ᵐx:E ∂μ,ℓ≤‖x‖→u.1 x=0:=by
  let C:={x:E | ℓ≤‖x‖}
  let χ:=C.indicator (fun _ : E=>(1:ℝ))
  have hχ:Measurable χ:=measurable_const.indicator (measurableSet_le measurable_const continuous_norm.measurable)
  have hχB:∀x:E,|χ x|≤1:=by intro x;by_cases hx:x∈C <;> simp [χ,hx]
  let M:Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ:=londonBoundedScalarCLM μ χ hχ zero_le_one hχB
  let S:Set (LondonAtomicH1Graph μ):={v | M v.1=0}
  have hS:IsClosed S:=isClosed_eq (M.continuous.comp continuous_fst) continuous_const
  have HS:(londonAtomicDirichletCore μ ℓ:Set (LondonAtomicH1Graph μ))⊆S:=by
    intro p hp
    obtain ⟨f,hf,hF,⟨r,hr,hs⟩,rfl⟩:=hp
    change M (londonAtomicLiteralGraph μ f hf hF).1=0
    change (londonBoundedScalarL2 μ χ hχ zero_le_one hχB (londonAtomicLiteralGraph μ f hf hF).1)=0
    unfold londonBoundedScalarL2 londonAtomicLiteralGraph
    apply Lp.ext
    have hFmem:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hF
    filter_upwards [hFmem.coeFn_toLp,(london_bounded_scalar_multiplier_memLp μ χ hχ zero_le_one hχB (hFmem.toLp _)).coeFn_toLp,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ)] with x hx hy hz
    change ((london_bounded_scalar_multiplier_memLp μ χ hχ zero_le_one hχB (hFmem.toLp _)).toLp _ x)=(0:Lp ℝ 2 μ) x
    rw [hy,hx,hz,Pi.zero_apply,smul_eq_mul]
    by_cases h:x∈C
    · have H:ℓ≤‖x‖:=h
      simp [hs x (hr.le.trans H)]
    · simp [χ,h]
  have hMu:M u.1=0:=closure_minimal HS hS hu
  have H:∀ᵐx:E ∂μ,χ x•u.1 x=0:=by
    have HE:((london_bounded_scalar_multiplier_memLp μ χ hχ zero_le_one hχB u.1).toLp _)=0:=hMu
    have HA:=(london_bounded_scalar_multiplier_memLp μ χ hχ zero_le_one hχB u.1).coeFn_toLp
    rw [HE] at HA
    filter_upwards [HA,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ)] with x hx h0
    exact hx.symm.trans (by simpa using h0)
  filter_upwards [H] with x hx h
  have Hx:x∈C:=h
  simpa [χ,Hx] using hx

#print axioms actual_london_dirichlet_zero_exterior
end
end LondonLower
