import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 21000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

abbrev LondonOddH:=LondonActualEnergyHilbert μ hDim b

/-- The literal pair core with support strictly inside each real atomic
ball. The two radii are independent. Its completion occurs inside the
actual physical two-body odd/odd energy Hilbert space. -/
def londonOddDirichletCore (L R:ℝ):Submodule ℝ (LondonEnergyCarrier μ hDim b) where
  carrier:={f | ∃a c:ℝ,a<L ∧ c<R ∧
    (∀x z:E,a≤‖x‖→f.core.val (x,z)=0) ∧ (∀x z:E,c≤‖z‖→f.core.val (x,z)=0)}
  zero_mem':=by
    refine ⟨L-1,R-1,by linarith,by linarith,?_ ,?_⟩ <;> intro x z h <;> rfl
  add_mem':=by
    intro f g hf hg
    obtain ⟨a,c,ha,hc,hfL,hfR⟩:=hf
    obtain ⟨a',c',ha',hc',hgL,hgR⟩:=hg
    refine ⟨max a a',max c c',max_lt ha ha',max_lt hc hc',?_,?_⟩
    · intro x z h
      change f.core.val (x,z)+g.core.val (x,z)=0
      rw [hfL _ _ ((le_max_left _ _).trans h),hgL _ _ ((le_max_right _ _).trans h),add_zero]
    · intro x z h
      change f.core.val (x,z)+g.core.val (x,z)=0
      rw [hfR _ _ ((le_max_left _ _).trans h),hgR _ _ ((le_max_right _ _).trans h),add_zero]
  smul_mem':=by
    intro k f hf
    obtain ⟨a,c,ha,hc,hfL,hfR⟩:=hf
    refine ⟨a,c,ha,hc,?_,?_⟩
    · intro x z h;change k*f.core.val (x,z)=0;rw [hfL _ _ h,mul_zero]
    · intro x z h;change k*f.core.val (x,z)=0;rw [hfR _ _ h,mul_zero]

def londonOddDirichletSubspace (L R:ℝ):Submodule ℝ (LondonOddH μ hDim b):=
  ((londonOddDirichletCore μ hDim b L R).map (londonEnergyCompletionEmbed (μ:=μ) (hDim:=hDim) (b:=b)).toLinearMap).topologicalClosure

lemma london_odd_dirichlet_closed (L R:ℝ):IsClosed (londonOddDirichletSubspace μ hDim b L R:Set (LondonOddH μ hDim b)):=
  _root_.Submodule.isClosed_topologicalClosure _

lemma london_odd_dirichlet_mono {L R L' R':ℝ}(hL:L≤L')(hR:R≤R'):
    londonOddDirichletSubspace μ hDim b L R≤londonOddDirichletSubspace μ hDim b L' R':=by
  apply Submodule.topologicalClosure_mono
  apply Submodule.map_mono
  intro f hf
  obtain ⟨a,c,ha,hc,hfL,hfR⟩:=hf
  exact ⟨a,c,ha.trans_le hL,hc.trans_le hR,hfL,hfR⟩

lemma london_odd_dirichlet_core_mem (ψ:LondonCompactOddPair E)(L R:ℝ)(hL:ψ.radius<L)(hR:ψ.radius<R):
    londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b) ψ∈londonOddDirichletSubspace μ hDim b L R:=by
  apply Submodule.le_topologicalClosure
  refine ⟨⟨london_compact_pair_to_core ψ⟩,⟨ψ.radius,ψ.radius,hL,hR,ψ.suppL,ψ.suppR⟩,rfl⟩

/-- Every element of the physical pair energy Hilbert space has a nearby
literal compact core in all sufficiently large independent Dirichlet balls.
No uniform exhaustion rate is falsely assumed. -/
theorem actual_london_odd_dirichlet_exhaustion (u:LondonOddH μ hDim b){ε:ℝ}(hε:0<ε):
    ∃s:ℝ,0<s ∧ ∀L R:ℝ,s≤L→s≤R→
      ∃v:LondonOddH μ hDim b,v∈londonOddDirichletSubspace μ hDim b L R ∧ ‖u-v‖<ε:=by
  obtain ⟨ψ,hψ⟩:=Metric.denseRange_iff.mp (actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)).1 u ε hε
  refine ⟨ψ.radius+1,by linarith only [ψ.radius_nonneg],?_⟩
  intro L R hL hR
  refine ⟨londonActualCompactEnergyEmbed ψ,london_odd_dirichlet_core_mem μ hDim b ψ L R (by linarith) (by linarith),?_⟩
  simpa [dist_eq_norm] using hψ

def londonOddDirichletProjection (L R:ℝ)(u:LondonOddH μ hDim b):LondonOddH μ hDim b:=
  let V:=londonOddDirichletSubspace μ hDim b L R
  letI : CompleteSpace V := (london_odd_dirichlet_closed μ hDim b L R).completeSpace_coe
  V.starProjection u

theorem actual_london_odd_dirichlet_projection (L R:ℝ)(u:LondonOddH μ hDim b):
    let p:=londonOddDirichletProjection μ hDim b L R u
    let V:=londonOddDirichletSubspace μ hDim b L R
    p∈V ∧ ∀v:LondonOddH μ hDim b,v∈V→⟪u-p,v⟫_ℝ=0 ∧ ‖u-p‖≤‖u-v‖:=by
  intro p V
  letI : CompleteSpace V := (london_odd_dirichlet_closed μ hDim b L R).completeSpace_coe
  have hP:p∈V:=V.starProjection_apply_mem u
  have hOrth:u-p∈Vᗮ:=V.sub_starProjection_mem_orthogonal u
  refine ⟨hP,?_⟩
  intro v hv
  have H:∀w:LondonOddH μ hDim b,w∈V→⟪u-p,w⟫_ℝ=0:=by
    intro w hw
    rw [real_inner_comm]
    exact (V.mem_orthogonal _).1 hOrth w hw
  refine ⟨H v hv,?_⟩
  have hD:‖u-v‖^2=‖u-p‖^2+‖p-v‖^2:=by
    rw [show u-v=(u-p)+(p-v) by abel,norm_add_sq_real,H (p-v) (V.sub_mem hP hv),mul_zero,add_zero]
  nlinarith only [hD,sq_nonneg ‖p-v‖,norm_nonneg (u-p),norm_nonneg (u-v)]

/-- The actual local unperturbed pair Friedrichs variational inverse
is the orthogonal energy projection of the real full inverse, and
converges strongly in both physical energy and L² norm as the two
Dirichlet radii exhaust space. -/
theorem actual_london_odd_dirichlet_unperturbed_inverse (y:Lp ℝ 2 (μ.prod μ)):
    let u:=londonOddFriedrichsFormInverse μ hDim b y
    (∀L R:ℝ,let p:=londonOddDirichletProjection μ hDim b L R u
      p∈londonOddDirichletSubspace μ hDim b L R ∧ ∀v:LondonOddH μ hDim b,
        v∈londonOddDirichletSubspace μ hDim b L R→⟪p,v⟫_ℝ=⟪y,londonEnergyL2Embedding v⟫_ℝ) ∧
    ∀ε:ℝ,0<ε→∃s:ℝ,0<s ∧ ∀L R:ℝ,s≤L→s≤R→
      let p:=londonOddDirichletProjection μ hDim b L R u
      ‖p-u‖<ε ∧ ‖londonEnergyL2Embedding p-londonEnergyL2Embedding u‖<ε:=by
  intro u
  constructor
  · intro L R p
    have H:=actual_london_odd_dirichlet_projection μ hDim b L R u
    refine ⟨H.1,?_⟩
    intro v hv
    have HD:⟪u-p,v⟫_ℝ=0:=(H.2 v hv).1
    rw [inner_sub_left,show ⟪u,v⟫_ℝ=⟪y,londonEnergyL2Embedding v⟫_ℝ from london_odd_friedrichs_inverse_identity μ hDim b y v] at HD
    linarith only [HD]
  · intro ε hε
    obtain ⟨s,hs,hNear⟩:=actual_london_odd_dirichlet_exhaustion μ hDim b u (show 0<ε/2 by positivity)
    refine ⟨s,hs,?_⟩
    intro L R hL hR p
    obtain ⟨v,hv,hN⟩:=hNear L R hL hR
    have H:=actual_london_odd_dirichlet_projection μ hDim b L R u
    have hSmall:‖u-p‖<ε/2:=((H.2 v hv).2).trans_lt hN
    have hGap:=actual_london_energy_hilbert_gap μ hDim b (u-p)
    rw [map_sub] at hGap
    rw [norm_sub_rev p u,norm_sub_rev (londonEnergyL2Embedding p) (londonEnergyL2Embedding u)]
    refine ⟨hSmall.trans (by linarith),?_⟩
    have H1:‖londonEnergyL2Embedding u-londonEnergyL2Embedding p‖≤2*‖u-p‖:=by
      nlinarith only [hGap,norm_nonneg (londonEnergyL2Embedding u-londonEnergyL2Embedding p),norm_nonneg (u-p),
        mul_nonneg (norm_nonneg (londonEnergyL2Embedding u-londonEnergyL2Embedding p)) (norm_nonneg (u-p))]
    linarith only [H1,hSmall]

#print axioms actual_london_odd_dirichlet_exhaustion
#print axioms actual_london_odd_dirichlet_unperturbed_inverse
end
end LondonLower
