import ASEPActualPalmPinnedAnchorSmallDegree
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1000000

def actualCloudPack (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):GlobalCloudL2:=
  ⟨g,memℓp_gen (by simpa using hg)⟩

def actualFixedBallLp (n:ℕ) (hn:0<n) (δ:ℝ) (g:GlobalCloudL2):GlobalCloudL2:=
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  actualCloudPack (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)

def actualFixedCutoffLp (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:GlobalCloudL2):GlobalCloudL2:=
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  actualCloudPack (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg)

theorem actualFixedCutoffLpHomogeneous (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:GlobalCloudL2) (B:Finset Site) (hB:B.card≠n):
    actualFixedCutoffLp n hn p hp hb g B=0:=actualPhysicalBoundedMultiplier_homogeneous n hn p hp hb g _ B hB

theorem actualFixedBallLpHomogeneous (n:ℕ) (hn:0<n) (δ:ℝ) (g:GlobalCloudL2) (B:Finset Site) (hB:B.card≠n):
    actualFixedBallLp n hn δ g B=0:=actualPhysicalBallProjection_homogeneous n hn δ g _ B hB

theorem actualFixedCutoffBallCommute (n:ℕ) (hn:0<n) (δ:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:GlobalCloudL2):
    actualFixedBallLp n hn δ (actualFixedCutoffLp n hn p hp hb g)=
      actualFixedCutoffLp n hn p hp hb (actualFixedBallLp n hn δ g):=by
  apply lp.ext
  exact actualPhysicalBallBoundedCommutation n hn δ p hp hb g _

theorem actualFixedCutoffLpEnergy (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:GlobalCloudL2):
    complexExchangeEnergy n (actualFixedCutoffLp n hn p hp hb g)≤complexExchangeEnergy n g:=
  actualPhysicalBoundedMultiplierEnergy n hn p hp hb g _

theorem actualFixedCutoffLpStrong (n:ℕ) (hn:0<n) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (g:GlobalCloudL2) (hG:∀B,B.card≠n→g B=0):
    Tendsto (fun i=>actualFixedCutoffLp n hn (p i) (hp i) (hb i) g) atTop (𝓝 g):=by
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have H:=actualPhysicalBoundedMultiplierStrongMass n hn p hp hb hlim g hg
  have he (i:ℕ):ENNReal.ofReal (‖actualFixedCutoffLp n hn (p i) (hp i) (hb i) g-g‖^2)=
      homogeneousSqMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B):=by
    rw [actualGlobalCloudL2_mass]
    unfold homogeneousSqMass
    apply tsum_congr;intro B
    change ENNReal.ofReal (‖(actualFixedCutoffLp n hn (p i) (hp i) (hb i) g-g:GlobalCloudL2) B‖^2)=_
    by_cases hc:B.card=n
    · rw [if_pos hc,lp.coeFn_sub]
      rfl
    · rw [if_neg hc,lp.coeFn_sub]
      change ENNReal.ofReal (‖actualFixedCutoffLp n hn (p i) (hp i) (hb i) g B-g B‖^2)=0
      rw [actualFixedCutoffLpHomogeneous _ _ _ _ _ _ B hc,hG B hc]
      simp
  have hT:Tendsto (fun i=>ENNReal.ofReal (‖actualFixedCutoffLp n hn (p i) (hp i) (hb i) g-g‖^2)) atTop (𝓝 0):=by
    simp_rw [he]
    exact H
  have hR:Tendsto (fun i=>‖actualFixedCutoffLp n hn (p i) (hp i) (hb i) g-g‖^2) atTop (𝓝 0):=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hT
  rw [Metric.tendsto_atTop] at hR ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hR (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,?_⟩
  intro i hi
  have h:=hN i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at h
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 h

#print axioms actualFixedCutoffLpStrong
end
end ASEPTwoPin
