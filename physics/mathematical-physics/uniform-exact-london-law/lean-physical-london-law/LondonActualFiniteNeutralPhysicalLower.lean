import LondonActualFiniteSiteFreeMatrix
import LondonActualLocalGalerkinTrace
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonPhysicalModePairK (home:ι→S)(φ:S→Option ι→E→ℝ)(V:S→S→E×E→ℝ)(i j:ι):ℝ:=
  if home i=home j then 0 else
    londonSiteLocalPairMatrix μ φ (V (home i) (home j)) (home i) (home j) none none (some i) (some j)

def londonPhysicalExtractedSiteEnergy (home:ι→S)(φ:S→Option ι→E→ℝ)(V:S→S→E×E→ℝ)
    (F:LondonSiteOccupation home→ℝ):ℝ:=
  ∑i:ι,∑j:ι,if h:home i≠home j then
    ∑c:LondonSiteOccupation home,if c.val (home i)=none ∧ c.val (home j)=none then
      (F (londonSiteExcitePair home c i j h)*F c)*
      (∫x:S→E,V (home i) (home j) (x (home i),x (home j))*londonSiteBasisProduct φ c x*
          londonSiteBasisProduct φ (londonSiteExcitePair home c i j h) x ∂Measure.pi (fun _:S=>μ)) else 0
    else 0

/-- No abstract pair-creation readout remains on the finite physical
tensor: the coefficient is the genuine bounded multiplication
integral, summed over the two-vacuum to two-excitation transitions. -/
theorem actual_london_physical_extracted_site_energy (home:ι→S)(φ:S→Option ι→E→ℝ)(V:S→S→E×E→ℝ)
    (F:LondonSiteOccupation home→ℝ)(hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (hV:∀s t,Measurable (V s t))(C:S→S→ℝ)(hC:∀s t,0≤C s t)(hB:∀s t p,|V s t p|≤C s t):
    londonPhysicalExtractedSiteEnergy μ home φ V F=
      londonSitePairEnergy home F (londonPhysicalModePairK μ home φ V):=by
  unfold londonPhysicalExtractedSiteEnergy londonSitePairEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:home i=home j
  · simp [h,londonPhysicalModePairK,londonSitePairTransfer]
  · rw [dif_pos h]
    unfold londonPhysicalModePairK londonSitePairTransfer
    rw [if_neg h,dif_pos h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hVac:c.val (home i)=none ∧ c.val (home j)=none
    · rw [if_pos hVac,if_pos hVac,actual_london_site_tensor_creation_matrix μ φ hφ hOrtho
        (V (home i) (home j)) (hV _ _) (hC _ _) (hB _ _) i j h c hVac.1 hVac.2]
      ring
    · simp [hVac]

/-- Genuine finite physical neutral lower bound. Local diagonalization
is explicitly supplied in the actual closed atomic form; the mass,
site energies, matrix entries and extracted creation term all use
literal measured physical tensor functions. No CCR or assumed
tensor/Fock readout appears. Infinite-domain exhaustion and omitted
neutral residual interactions remain separate. -/
theorem actual_london_finite_neutral_physical_lower (home:ι→S)
    (u:S→Option ι→LondonAtomicH1Graph μ)(W:S→E→ℝ)(hW:∀s,Measurable (W s))
    (d:S→ℝ)(hd:∀s,0≤d s)(hWB:∀s x,0≤W s x ∧ W s x≤d s)
    (e:S→ℝ)(a:ι→ℝ)
    (hOrtho:∀s t z,⟪(u s t).1,(u s z).1⟫_ℝ=if t=z then 1 else 0)
    (hDiag:∀s t z,londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s t) (u s z)-
      e s*⟪(u s t).1,(u s z).1⟫_ℝ=if t=z then t.elim 0 a else 0)
    (V:S→S→E×E→ℝ)(hV:∀s t,Measurable (V s t))(C:S→S→ℝ)(hC:∀s t,0≤C s t)(hB:∀s t p,|V s t p|≤C s t)
    (F:LondonSiteOccupation home→ℝ)
    {g κ α δ:ℝ}(hg:0<g)(hκ:0≤κ)(ha0:∀i,0≤a i)(ha:∀i,g≤α*a i)
    (hBudget:(1+(κ/(2*g))^2)*α≤1-δ):
    let φ:=fun s t x=>(u s t).1 x
    let q:=fun s t z=>londonNeutralShiftedModeDensity μ (W s) (hW s) (hd s) (hWB s) (e s) (u s t) (u s z)
    let K:=londonPhysicalModePairK μ home φ V
    (∀i j,K i j=K j i)→
    (∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))→
    -(∫x:S→E,(londonSiteTensorWave φ F x)^2 ∂Measure.pi (fun _:S=>μ))*(1/2:ℝ)*
      (∑i,∑j,(K i j)^2/(α*a i+α*a j))≤
        (1-δ)*(∑s:S,∫x:S→E,londonSiteFreeTensorDensity φ q F s x ∂Measure.pi (fun _:S=>μ))+
          londonPhysicalExtractedSiteEnergy μ home φ V F:=by
  intro φ q K hSym hK
  have hφ(s:S)(t:Option ι):MemLp (φ s t) 2 μ:=Lp.memLp (u s t).1
  have hOrtho'(s:S)(t z:Option ι):(∫x:E,φ s t x*φ s z x ∂μ)=if t=z then 1 else 0:=by
    have H:=hOrtho s t z
    rw [L2.inner_def] at H
    simpa [φ,RCLike.inner_apply,RCLike.conj_to_real,mul_comm] using H
  have hQ(s:S)(t z:Option ι):Integrable (q s t z) μ:=
    (actual_london_neutral_shifted_mode_density μ (W s) (hW s) (hd s) (hWB s) (e s) (u s t) (u s z)).1
  have hDiag'(s:S)(t z:Option ι):(∫x:E,q s t z x ∂μ)=if t=z then t.elim 0 a else 0:=
    (actual_london_neutral_shifted_mode_density μ (W s) (hW s) (hd s) (hWB s) (e s) (u s t) (u s z)).2.trans
      (hDiag s t z)
  have hMass:=(actual_london_site_tensor_mass μ φ hφ hOrtho' F).2
  have hFree:=(actual_london_site_free_tensor μ φ q a hφ hOrtho' hQ hDiag' F).2
  have hPair:=actual_london_physical_extracted_site_energy μ home φ V F hφ hOrtho' hV C hC hB
  have hZero(i j:ι)(h:home i=home j):K i j=0:=by simp [K,londonPhysicalModePairK,h]
  rw [hMass,hFree,hPair]
  exact actual_london_finite_site_neutral_lower home F a K hg hκ ha0 ha hBudget hSym hZero hK

#print axioms actual_london_physical_extracted_site_energy
#print axioms actual_london_finite_neutral_physical_lower
end
end LondonLower
