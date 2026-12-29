import ASEPActualPalmZeroMassCylinderEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev ActualGlobalReferenceArrowIndex:=ℕ×((Site×Site)×Finset Site)
abbrev ActualGlobalReferenceArrowL2:=lp (fun _:ActualGlobalReferenceArrowIndex=>ℂ) 2

def actualGlobalReferenceArrowCoeff (g:Finset Site→ℂ) (e:ActualGlobalReferenceArrowIndex):ℂ:=
  if neighbor e.2.1.1 e.2.1.2∧e.2.2.card=e.1 then g e.2.2-g (swapSet e.2.1.1 e.2.1.2 e.2.2) else 0

theorem actualGlobalReferenceArrowMass (g:Finset Site→ℂ):
    (∑' e:ActualGlobalReferenceArrowIndex,ENNReal.ofReal (‖actualGlobalReferenceArrowCoeff g e‖^2))=
      ∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n):=by
  rw [ENNReal.tsum_prod (f:=fun n e=>ENNReal.ofReal (‖actualGlobalReferenceArrowCoeff g (n,e)‖^2))]
  apply tsum_congr;intro n
  rw [actualCloudDegreeRestrictionEnergy]
  unfold complexExchangeEnergy
  apply tsum_congr;intro e
  unfold actualGlobalReferenceArrowCoeff
  split_ifs <;> simp

def actualGlobalReferenceArrowGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):ActualGlobalReferenceArrowL2:=
  ⟨actualGlobalReferenceArrowCoeff a.1,memℓp_gen (by
    have hfin:(∑'e:ActualGlobalReferenceArrowIndex,ENNReal.ofReal (‖actualGlobalReferenceArrowCoeff a.1 e‖^2))≠⊤:=by
      rw [actualGlobalReferenceArrowMass]
      exact (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin)⟩

theorem actualGlobalReferenceArrowGraphNormSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha‖^2=
      (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)).toReal:=by
  let G:=actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha
  have hG:Summable fun e:ActualGlobalReferenceArrowIndex=>‖G e‖^2:=by simpa using (lp.memℓp G).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have h:ENNReal.ofReal (‖G‖^2)=∑' e:ActualGlobalReferenceArrowIndex,ENNReal.ofReal (‖G e‖^2):=by
    rw [show ‖G‖^2=∑'e:ActualGlobalReferenceArrowIndex,‖G e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) G,
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG]
  change ENNReal.ofReal (‖G‖^2)=∑'e,ENNReal.ofReal (‖actualGlobalReferenceArrowCoeff a.1 e‖^2) at h
  rw [actualGlobalReferenceArrowMass] at h
  exact (ENNReal.toReal_ofReal (sq_nonneg ‖G‖)).symm.trans (congrArg ENNReal.toReal h)

def actualGlobalReferenceArrowLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3):
    (actualPalmCylinderGraph ρ p).topologicalClosure→ₗ[ℂ] ActualGlobalReferenceArrowL2 where
  toFun a:=actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2
  map_add' a b:=by
    apply lp.ext;funext e
    rw [lp.coeFn_add]
    change actualGlobalReferenceArrowCoeff (a.1.1+b.1.1:GlobalCloudL2) e=
      actualGlobalReferenceArrowCoeff a.1.1 e+actualGlobalReferenceArrowCoeff b.1.1 e
    rw [lp.coeFn_add]
    unfold actualGlobalReferenceArrowCoeff
    split_ifs <;> simp <;> ring
  map_smul' c a:=by
    apply lp.ext;funext e
    rw [lp.coeFn_smul]
    change actualGlobalReferenceArrowCoeff (c • a.1.1:GlobalCloudL2) e=c*actualGlobalReferenceArrowCoeff a.1.1 e
    rw [lp.coeFn_smul]
    unfold actualGlobalReferenceArrowCoeff
    split_ifs <;> simp <;> ring

theorem actualPalmGlobalReferenceEnergyCompletion (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3):
    ∃S:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] ActualGlobalReferenceArrowL2,
      ∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha:=by
  let K:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let G:=actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos
  let T:=actualGlobalReferenceArrowLinear ρ hρ hρ1 p hp hpos hx hy
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  let C:=Real.sqrt (250/r)
  have hC:0≤C:=Real.sqrt_nonneg _
  have hT:∀a:K,‖T a‖≤C*‖G a‖:=by
    intro a
    have hE:= (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).2
    change r*(∑'n,complexExchangeEnergy n (actualCloudDegreeRestriction a.1.1 n)).toReal≤500*actualPalmGraphEnergy a.1 at hE
    have hA:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos a.1 a.2
    change ‖G a‖^2=2*actualPalmGraphEnergy a.1 at hA
    have hR:=actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy a.1 a.2
    change ‖T a‖^2=_ at hR
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [hR,mul_pow,show C^2=250/r by exact Real.sq_sqrt (by positivity),hA,div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  obtain ⟨S,hS⟩:=actualLinearMapRangeBoundedFactor G T C hC hT
  exact ⟨S,fun a ha=>hS ⟨a,ha⟩⟩

#print axioms actualGlobalReferenceArrowMass
#print axioms actualGlobalReferenceArrowGraphNormSq
#print axioms actualGlobalReferenceArrowLinear
#print axioms actualPalmGlobalReferenceEnergyCompletion
end
end ASEPTwoPin
