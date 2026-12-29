import ASEPActualPalmArrowRestriction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmBulkArrowReferenceBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualPalmBulkArrowRestriction (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha)‖≤
      Real.sqrt ((160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))).toReal)*
        ‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha‖:=by
  let G:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha
  let B:=actualPalmBulkArrowRestriction G
  let K:=160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)
  have hK:K≠⊤:=by unfold K;finiteness
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hB:Summable fun e:Fin 4×Site×Finset Site=>‖B e‖^2:=by simpa using (lp.memℓp B).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hnorm:ENNReal.ofReal (‖B‖^2)=∑'e:Fin 4×Site×Finset Site,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p a.1 (e.1,Sum.inl e.2.1,e.2.2)‖^2):=by
    rw [show ‖B‖^2=∑'e:Fin 4×Site×Finset Site,‖B e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) B,
       ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hB];rfl
  have h:= (hnorm.le.trans (actualPalmBulkArrowMassLE ρ hρ.le hρ1.le p hp a.1))
  change ENNReal.ofReal (‖B‖^2)≤K*E at h
  have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top hK hE) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul] at hh
  change ‖B‖≤Real.sqrt K.toReal*‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,actualGlobalReferenceArrowGraphNormSq]
  exact hh

theorem actualPalmCompletedBulkArrowReferenceBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (R:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] ActualGlobalReferenceArrowL2)
    (hR:∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      R ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha):
    ∀u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      ‖actualPalmBulkArrowRestriction u.1‖≤
      Real.sqrt ((160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))).toReal)*‖R u‖:=by
  let K:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  let c:=Real.sqrt ((160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))).toReal)
  let T:K→L[ℂ] lp (fun _:Fin 4×Site×Finset Site=>ℂ) 2:=actualPalmBulkArrowRestriction.comp (K.subtype.mkContinuous 1 (fun x=>by simp))
  let U:=T.prod R
  let A:Set (lp (fun _:Fin 4×Site×Finset Site=>ℂ) 2×ActualGlobalReferenceArrowL2):={v|‖v.1‖≤c*‖v.2‖}
  have hA:IsClosed A:=isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  suffices h:∀u:K,U u∈A from h
  apply actualEnergyExtensionClosedProperty (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos) U A hA
  intro a
  let v:K:=⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩
  change ‖actualPalmBulkArrowRestriction v.1‖≤c*‖R v‖
  rw [hR]
  exact actualPalmBulkArrowReferenceBound ρ hρ hρ1 p hp hpos hx hy a.1 a.2

theorem actualPalmCompletedBulkArrowStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (R:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] ActualGlobalReferenceArrowL2)
    (hR:∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      R ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha)
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (F:ℕ→actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hlim:Tendsto (fun i=>R (F i)) atTop (𝓝 (R u))):
    Tendsto (fun i=>actualPalmBulkArrowRestriction (F i).1) atTop (𝓝 (actualPalmBulkArrowRestriction u.1)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h:=actualPalmCompletedBulkArrowReferenceBound ρ hρ hρ1 p hp hpos hx hy R hR
  let c:=Real.sqrt ((160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))).toReal)
  have H:= (tendsto_const_nhds (x:=c)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  rw [mul_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>norm_nonneg _)
  intro i
  have hh:=h (F i-u)
  change ‖actualPalmBulkArrowRestriction ((F i).1-u.1)‖≤c*‖R (F i-u)‖ at hh
  simpa only [map_sub] using hh

#print axioms actualPalmBulkArrowReferenceBound
#print axioms actualPalmCompletedBulkArrowReferenceBound
#print axioms actualPalmCompletedBulkArrowStrong
end
end ASEPTwoPin
