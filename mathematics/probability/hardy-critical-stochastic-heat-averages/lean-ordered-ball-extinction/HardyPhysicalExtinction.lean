import HardyTimeBlocks

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace HardyChaos
variable {Spatial Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω₁} {ν : Measure Ω₂} {var : TimeBlock Spatial→NNReal}

structure PhysicalOrderedBallApproximation
    (X : WhiteTimeIncrements Spatial Ω₁ μ var) (Y : WhiteTimeIncrements Spatial Ω₂ ν var)
    (γ : ℝ) (critical : Ω₁×Ω₂→ℝ) (subcritical : Ω₁→ℝ) where
  n : ℕ→ℕ
  words : (j : ℕ)→Fin (n j)→ChronologicalWord Spatial
  criticalMem : MemLp critical 2 (μ.prod ν)
  subcriticalMem : MemLp (fun z : Ω₁×Ω₂ => subcritical z.1) 2 (μ.prod ν)
  mixedTermInt : ∀ j i,Integrable (((words j i).instantiate X Y).mixed γ (Real.sqrt (1-γ^2))) (μ.prod ν)
  mixedMem : ∀ j,MemLp (OrderedStepTerm.sumMixed (fun i => (words j i).instantiate X Y)
    γ (Real.sqrt (1-γ^2))) 2 (μ.prod ν)
  projectedMem : ∀ j,MemLp
    (fun z : Ω₁×Ω₂ => OrderedStepTerm.sumProjected (fun i => (words j i).instantiate X Y) γ z.1) 2 (μ.prod ν)
  criticalLimit : Tendsto (fun j => (mixedMem j).toLp _) atTop (𝓝 (criticalMem.toLp critical))
  subcriticalLimit : Tendsto (fun j => (projectedMem j).toLp _) atTop
    (𝓝 (subcriticalMem.toLp (fun z : Ω₁×Ω₂ => subcritical z.1)))

noncomputable def PhysicalOrderedBallApproximation.toCoupling
    {X : WhiteTimeIncrements Spatial Ω₁ μ var} {Y : WhiteTimeIncrements Spatial Ω₂ ν var}
    {γ : ℝ} {critical : Ω₁×Ω₂→ℝ} {subcritical : Ω₁→ℝ}
    (P : PhysicalOrderedBallApproximation X Y γ critical subcritical) :
    OrderedBallMassCoupling μ ν γ critical subcritical where
  n := P.n
  terms j i := (P.words j i).instantiate X Y
  criticalMem := P.criticalMem
  subcriticalMem := P.subcriticalMem
  mixedTermInt := P.mixedTermInt
  leftMeas _ _ _ := X.drawMeasurable _
  mixedMem := P.mixedMem
  projectedMem := P.projectedMem
  criticalLimit := P.criticalLimit
  subcriticalLimit := P.subcriticalLimit

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem hardy_physical_unit_ball_extinction
    (X : WhiteTimeIncrements Spatial Ω₁ μ var) (Y : WhiteTimeIncrements Spatial Ω₂ ν var)
    {a a₀ : ℝ} (ha₀ : 0<a₀) (haa : a₀<a)
    (critical : ℝ→Ω₁×Ω₂→ℝ) (subcritical : ℝ→Ω₁→ℝ)
    (hC : ∀ t,Measurable (critical t)) (hS : ∀ t,Measurable (subcritical t))
    (hC0 : ∀ t,0≤ᵐ[μ.prod ν] critical t) (hS0 : ∀ t,0≤ᵐ[μ] subcritical t)
    (hApprox : ∀ t,PhysicalOrderedBallApproximation X Y (a₀/a) (critical t) (subcritical t))
    (hSubcritical : ∀ ε : ℝ,0<ε →
      Tendsto (fun t : ℝ => μ.real {ω | ε≤subcritical t ω}) atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → Tendsto (fun t : ℝ => (μ.prod ν).real {z | ε≤critical t z}) atTop (𝓝 0) :=
  (hardy_unit_ball_extinction_of_ordered_solution μ ν ha₀ haa critical subcritical hC hS hC0 hS0
    (fun t => (hApprox t).toCoupling) hSubcritical).2

theorem scaled_ball_extinction_from_critical_unit_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} (τ : I→ℝ) (hτ : Tendsto τ l atTop)
    (u : ℝ→Ω→ℝ) (v : I→Ω→ℝ)
    (hum : ∀ t,Measurable (u t)) (hvm : ∀ j,Measurable (v j))
    (hScale : ∀ j,P.map (v j)=P.map (u (τ j)))
    (hUnit : ∀ ε : ℝ,0<ε → Tendsto (fun t : ℝ => P.real {z | ε≤u t z}) atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → Tendsto (fun j => P.real {z | ε≤v j z}) l (𝓝 0) := by
  intro ε hε
  apply ((hUnit ε hε).comp hτ).congr'
  filter_upwards with j
  have h := congrArg (fun m : Measure ℝ => m (Ici ε)) (hScale j)
  change (P.map (v j)) (Ici ε) = (P.map (u (τ j))) (Ici ε) at h
  rw [Measure.map_apply (hvm j) measurableSet_Ici,Measure.map_apply (hum (τ j)) measurableSet_Ici] at h
  exact congrArg ENNReal.toReal h.symm

theorem hardy_superdiffusive_ball_extinction
    (X : WhiteTimeIncrements Spatial Ω₁ μ var) (Y : WhiteTimeIncrements Spatial Ω₂ ν var)
    {a a₀ : ℝ} (ha₀ : 0<a₀) (haa : a₀<a) {d : ℕ}
    (critical : ℝ→Ω₁×Ω₂→ℝ) (subcritical : ℝ→Ω₁→ℝ)
    (hC : ∀ t,Measurable (critical t)) (hS : ∀ t,Measurable (subcritical t))
    (hC0 : ∀ t,0≤ᵐ[μ.prod ν] critical t) (hS0 : ∀ t,0≤ᵐ[μ] subcritical t)
    (hApprox : ∀ t,PhysicalOrderedBallApproximation X Y (a₀/a) (critical t) (subcritical t))
    (hSubcritical : ∀ ε : ℝ,0<ε →
      Tendsto (fun t : ℝ => μ.real {ω | ε≤subcritical t ω}) atTop (𝓝 0))
    (mass : ℝ→ℝ→Ω₁×Ω₂→ℝ) (time radius : ℕ→ℝ)
    (hm : ∀ j,Measurable (mass (time j) (radius j)))
    (hScale : ∀ j,(μ.prod ν).map (fun z => ((radius j)^d)⁻¹*mass (time j) (radius j) z) =
        (μ.prod ν).map (critical (time j/(radius j)^2)))
    (hRatio : Tendsto (fun j => time j/(radius j)^2) atTop atTop) :
    ∀ ε : ℝ,0<ε →
      Tendsto (fun j => (μ.prod ν).real {z | ε≤((radius j)^d)⁻¹*mass (time j) (radius j) z})
        atTop (𝓝 0) := by
  apply scaled_ball_extinction_from_critical_unit_law (μ.prod ν) _ hRatio critical
    (fun j z => ((radius j)^d)⁻¹*mass (time j) (radius j) z) hC
    (fun j => (hm j).const_mul _) hScale
  exact hardy_physical_unit_ball_extinction X Y ha₀ haa critical subcritical hC hS hC0 hS0 hApprox hSubcritical

end HardyChaos
