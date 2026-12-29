import ASEPActualPalmPlateauReferenceContraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualEnergyExtensionStrongDensity {M H E:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G:M→ₗ[ℂ] H) (R:(LinearMap.range G).topologicalClosure→L[ℂ] E)
    (T:ℕ→(LinearMap.range G).topologicalClosure→L[ℂ] E)
    (hT:∀i u,‖T i u‖≤‖R u‖)
    (hlim:∀m,Tendsto (fun i=>T i ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩) atTop
      (𝓝 (R ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩))):
    ∀u,Tendsto (fun i=>T i u) atTop (𝓝 (R u)):=by
  intro u
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(4*(‖R‖+1))
  have hδ:0<δ:=by unfold δ;positivity
  have hu:u.1∈closure (LinearMap.range G:Set H):=by rw [←Submodule.topologicalClosure_coe];exact u.2
  obtain ⟨w,hw,hd⟩:=Metric.mem_closure_iff.mp hu δ hδ
  obtain ⟨m,hm⟩:=hw
  let v:(LinearMap.range G).topologicalClosure:=⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩
  have huv:‖u-v‖<δ:=by change ‖u.1-G m‖<δ;rw [hm,←dist_eq_norm];exact hd
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hlim m) (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have hR:‖R (u-v)‖<ε/4:=by
    apply (R.le_opNorm _).trans_lt
    have h1:‖R‖*‖u-v‖≤‖R‖*δ:=mul_le_mul_of_nonneg_left huv.le (ContinuousLinearMap.opNorm_nonneg R)
    apply h1.trans_lt
    unfold δ
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have hV:‖T n v-R v‖<ε/2:=by rw [←dist_eq_norm];exact hN n hn
  rw [dist_eq_norm,show T n u-R u=(T n (u-v)+(T n v-R v))-R (u-v) by rw [map_sub,map_sub];abel]
  exact ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans_lt (by linarith [hT n (u-v)])

theorem actualPalmPlateauReferenceStrongOnGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (q:ℕ→ℕ→UnitTorus2→ℝ) (hq:∀i n,Measurable (q i n)) (hb:∀i n z,0≤q i n z∧q i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>q i n z) atTop (𝓝 1))
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (b:ℕ→GlobalCloudL2×GlobalCloudL2) (hb':∀i,b i∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:∀i n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction (b i).1 n=actualFixedCutoffLp n hn (q i n) (hq _ _) (hb _ _) a.1):
    Tendsto (fun i=>actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy (b i) (hb' i)) atTop
      (𝓝 (actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha)):=by
  have hE:actualGlobalReferenceExchangeEnergy a.1≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have H:=actualPackedCutoffLpReferenceEnergyStrong q hq hb hlim a.1 hE
  have hR:= (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
  change Tendsto (fun i=>(actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp (q i) (hq i) (hb i) a.1-a.1)).toReal) atTop (𝓝 0) at hR
  have hEq (i:ℕ):‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy (b i) (hb' i)-
      actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha‖^2=
      (actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp (q i) (hq i) (hb i) a.1-a.1)).toReal:=by
    let T:=actualGlobalReferenceArrowLinear ρ hρ hρ1 p hp hpos hx hy
    let x: (actualPalmCylinderGraph ρ p).topologicalClosure:=⟨b i,hb' i⟩
    let y: (actualPalmCylinderGraph ρ p).topologicalClosure:=⟨a,ha⟩
    change ‖T x-T y‖^2=_
    rw [←map_sub]
    have hh:=actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy (x-y).1 (x-y).2
    change ‖T (x-y)‖^2=(actualGlobalReferenceExchangeEnergy (x-y).1.1).toReal at hh
    rw [hh]
    have hposB:=actualPackedPositiveDegreeAgreement (q i) (hq i) (hb i) a.1 (b i).1 (he i)
    have hS:∀B:Finset Site,B.Nonempty→(x-y).1.1 B=(actualPackedCutoffLp (q i) (hq i) (hb i) a.1-a.1) B:=by
      intro B hB
      change ((b i).1-a.1) B=_
      simp only [lp.coeFn_sub,Pi.sub_apply,hposB B hB]
    have H:=actualGlobalReferenceArrowSamePositiveDegrees (x-y).1.1 (actualPackedCutoffLp (q i) (hq i) (hb i) a.1-a.1) hS
    unfold actualGlobalReferenceExchangeEnergy
    rw [←actualGlobalReferenceArrowMass,←actualGlobalReferenceArrowMass,H]
  simp_rw [←hEq] at hR
  have hN:=Real.continuous_sqrt.continuousAt.tendsto.comp hR
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hN)

#print axioms actualEnergyExtensionStrongDensity
#print axioms actualPalmPlateauReferenceStrongOnGraph
end
end ASEPTwoPin
