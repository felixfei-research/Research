import MuellerMartingaleProblemAdapter
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : ℕ}

/-- Original nonsingular comparison / annular trial data, with no hypothesis
about the alleged martingale solution beyond its fixed initial pair law. -/
structure IndependentPairObstruction (p κ T : ℝ) (ν₀ : Measure (PairE (d:=d))) where
  K : CompactMollifierFamily (d:=d+d)
  a : ℝ
  t : ℝ
  domain : Set (PairE (d:=d))
  f : PairE (d:=d) → ℝ
  χ : PairE (d:=d) → ℝ
  g : Euc d → ℝ
  h : Euc d → ℝ
  heat : PairHeatSpectralFacts p κ a T t domain ν₀ g h f χ
  ht : 0<t
  htT : t≤T
  hp0 : 0≤p
  ha : 0<a
  hf : Continuous f
  hfc : HasCompactSupport f
  hf0 : ∀ x,0≤f x
  hfo : Function.support f⊆domain
  hχ : Continuous χ
  hχc : HasCompactSupport χ
  hχ0 : ∀ x,0≤χ x
  hχ1 : ∀ x,χ x≤1
  hFpos : 0<∫ x,f x
  hXpos : 0<∫ x,χ x ∂ν₀
  hg : Differentiable ℝ g
  hh : Differentiable ℝ h
  hgn : (∫ z,g z^2)=1
  hhn : (∫ r,h r^2)=1
  hg0 : Integrable (fun z => g z^2) volume
  hg1 : Integrable (fun z => ‖fderiv ℝ g z‖^2) volume
  hh0 : ∀ ε>0, Integrable (fun r => normalizedDilation ε h r^2) volume
  hh1 : ∀ ε>0, Integrable (fun r => ‖fderiv ℝ (normalizedDilation ε h) r‖^2) volume
  hSupport : ∀ r, h r≠0 → a≤‖r‖
  hV : 0 < κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2)
  hp : 2<p ∨ (p=2 ∧ normalizedRelativeKinetic h/2 <
      κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2))
  G : ℝ
  B : ℝ
  b₁ : ℝ
  b₀ : ℝ
  hG : 0<G
  hB : 0<B
  hb₁ : 0<b₁
  hb₀ : 0<b₀
  hgN : ∀ z,0≤g z
  hhN : ∀ r,0≤h r
  hgBd : ∀ z,g z≤G
  hhBd : ∀ r,h r≤B
  S : Set (PairE (d:=d))
  hS : ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.support (coordinateTrial ε g h)⊆S
  hFree1 : ∀ x∈S,∀ y∈Function.support f, ENNReal.ofReal b₁≤heat.freeKernel x y
  hFree0 : ∀ x∈S,∀ y∈Function.support χ, ENNReal.ofReal b₀≤heat.freeKernel x y

theorem IndependentPairObstruction.contradiction
    {p κ T : ℝ} (Q : WeakPositivePair T (actualPairSingular (d:=d) p κ))
    (I : IndependentPairObstruction p κ T (Q.law 0)) : False :=
  actual_pair_nonexistence Q I.K I.heat I.ht I.htT I.hp0 I.ha I.hf I.hfc I.hf0 I.hfo
    I.hχ I.hχc I.hχ0 I.hχ1 I.hFpos I.hXpos I.hg I.hh I.hgn I.hhn I.hg0 I.hg1 I.hh0 I.hh1
    I.hSupport I.hV I.hp I.hG I.hB I.hb₁ I.hb₀ I.hgN I.hhN I.hgBd I.hhBd I.S I.hS
    I.hFree1 I.hFree0

theorem actual_martingale_nonexistence_of_classical_inputs
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w,IsLocallyFiniteMeasure (u s w)]
    (u₀ : Measure (Euc d)) [SFinite u₀] (h₀ : ∀ᵐ w ∂μ,u 0 w=u₀)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (p κ : ℝ) (D : ActualMartingaleReadouts μ T u u₀ p κ)
    (hDense : TensorDensityForPair d)
    (I : IndependentPairObstruction p κ T ((u₀.prod u₀).map (physicalToNormal d))) : False := by
  let Q := weak_pair_from_actual_martingale μ T hT u u₀ h₀ hu p κ D hDense
  have hInitial : Q.law 0 = (u₀.prod u₀).map (physicalToNormal d) :=
    (weak_pair_from_actual_martingale_law μ T hT u u₀ h₀ hu p κ D hDense 0 ⟨le_rfl,hT⟩).trans
      (normalizedPairLaw_deterministic_initial μ (u 0) u₀ h₀)
  let J : IndependentPairObstruction p κ T (Q.law 0) := hInitial.symm ▸ I
  exact J.contradiction Q

#print axioms actual_martingale_nonexistence_of_classical_inputs
end
end MuellerMartingale
