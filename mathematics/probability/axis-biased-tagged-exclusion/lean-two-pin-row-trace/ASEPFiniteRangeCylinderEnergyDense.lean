import ASEPFiniteRangeCommonCylinderGradient
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCommonCylinderGraphLiftFirst (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:asepFiniteRangeCommonCylinderCore):
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1.1=f.1:=
  (asepFiniteRangeCommonCylinderGraphExists ρ D p f).choose_spec.2

theorem asepFiniteRangeCommonCylinderGraphLiftOntoCore (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈asepFiniteRangeCylinderGraph ρ D p):
    ∃f:asepFiniteRangeCommonCylinderCore,(asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1=a:=by
  let f:asepFiniteRangeCommonCylinderCore:=⟨a.1,asepFiniteRangeCylinderGraphFirstSupport ρ D p a ha⟩
  refine ⟨f,?_⟩
  let b:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f
  have he:b.1.1=a.1:=asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD p hp hpos f
  exact Prod.ext he (asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p hp hpos b.1 a b.2
    (Submodule.le_topologicalClosure _ ha) he)

theorem asepFiniteRangeCommonCylinderEnergyDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    (LinearMap.range (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos)).topologicalClosure=
      asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=by
  let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
  let T:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  let V:=asepFiniteRangeCylinderGraph ρ D p
  change (LinearMap.range G).topologicalClosure=(LinearMap.range T).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    rintro _ ⟨f,rfl⟩
    exact ⟨asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f,rfl⟩
  · change closure (LinearMap.range T:Set (ASEPFiniteRangeArrowL2 D)) ⊆ closure (LinearMap.range G:Set (ASEPFiniteRangeArrowL2 D))
    apply closure_minimal _ isClosed_closure
    -- Goal is inclusion of actual graph gradient range in the closure of cylinder gradient range.
    rintro y ⟨a,rfl⟩
    have hcl:a.1∈closure (V:Set _):=a.2
    have hApprox:∀n:ℕ,∃q∈V,dist a.1 q<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
    choose q hq hdist using hApprox
    have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hqT:Tendsto q atTop (𝓝 a.1):=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h:=hinv (Iio_mem_nhds hε)
      filter_upwards [h] with n hn
      exact (dist_comm a.1 (q n) ▸ hdist n).trans hn
    let Q(n:ℕ):V.topologicalClosure:=⟨q n,V.le_topologicalClosure (hq n)⟩
    have H:Tendsto (fun n=>T (Q n)) atTop (𝓝 (T a)):=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h:∀ᶠn:ℕ in atTop,dist (q n) a.1<ε/2:=Metric.tendsto_nhds.mp hqT _ (by linarith)
      filter_upwards [h] with n hn
      rw [dist_eq_norm] at hn ⊢
      have hb:=asepFiniteRangeArrowGradientGraphNormDifference ρ hρ hρ1 D hD p hp hpos (q n) a.1 (Q n).2 a.2
      apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      apply hb.trans_lt
      nlinarith [sq_nonneg ε,norm_nonneg (q n-a.1)]
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto H
    apply Eventually.of_forall
    intro n
    obtain ⟨f,hf⟩:=asepFiniteRangeCommonCylinderGraphLiftOntoCore ρ hρ hρ1 D hD p hp hpos (q n) (hq n)
    apply (LinearMap.range G).le_topologicalClosure
    refine ⟨f,?_⟩
    change T (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f)=T (Q n)
    exact congrArg T (Subtype.ext hf)

#print axioms asepFiniteRangeCommonCylinderGraphLiftFirst
#print axioms asepFiniteRangeCommonCylinderGraphLiftOntoCore
#print axioms asepFiniteRangeCommonCylinderEnergyDense
end
end ASEPTwoPin
