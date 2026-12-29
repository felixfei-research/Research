import ASEPFiniteRangeSingletonPathBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteDegreeOneSource (S:Finset Site) (m:Site→Site) (c:Site→ℂ):GlobalCloudL2:=
  ∑z∈S,lp.single 2 {m z} (c z)

theorem asepFiniteDegreeOneSourcePair (S:Finset Site) (m:Site→Site) (c:Site→ℂ) (g:GlobalCloudL2):
    inner ℂ g (asepFiniteDegreeOneSource S m c)=∑z∈S,star (g {m z})*c z:=by
  unfold asepFiniteDegreeOneSource
  rw [inner_sum]
  simp [lp.inner_single_right,RCLike.inner_apply,mul_comm]

theorem asepFiniteDegreeOneZeroSumSourceReferenceDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (S:Finset Site) (m:Site→Site) (c:Site→ℂ) (hc:∑z∈S,c z=0):
    ∃K:ℝ,0≤K∧∀a:(actualPalmCylinderGraph ρ p).topologicalClosure,
      ‖inner ℂ a.1.1 (asepFiniteDegreeOneSource S m c)‖≤
      K*‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2‖:=by
  choose C hC hPath using fun z:Site=>asepLatticeTranslationPathBound (m z)
  refine ⟨∑z∈S,C z*‖c z‖,Finset.sum_nonneg (fun z _=>mul_nonneg (hC z) (norm_nonneg _)),?_⟩
  intro a
  let G:=actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2
  have H(z:Site):‖a.1.1 {m z}-a.1.1 {0}‖≤C z*‖G‖:=by
    rw [norm_sub_rev]
    simpa using hPath z (fun x=>a.1.1 {x}) ‖G‖ (norm_nonneg G)
      (fun x y hxy=>asepSingletonNeighborBound ρ hρ hρ1 p hp hpos hx hy a x y hxy) 0
  rw [asepFiniteDegreeOneSourcePair]
  have hsum:(∑z∈S,star (a.1.1 {m z})*c z)=∑z∈S,star (a.1.1 {m z}-a.1.1 {0})*c z:=by
    simp only [star_sub,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hc,mul_zero,sub_zero]
  rw [hsum]
  apply (norm_sum_le _ _).trans
  calc
    _=∑z∈S,‖a.1.1 {m z}-a.1.1 {0}‖*‖c z‖:=by simp only [norm_mul,norm_star]
    _≤∑z∈S,(C z*‖G‖)*‖c z‖:=Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_right (H z) (norm_nonneg _)
    _=(∑z∈S,C z*‖c z‖)*‖G‖:=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro z _;ring

theorem asepFiniteDegreeOneZeroSumSourceTrueDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (S:Finset Site) (m:Site→Site) (c:Site→ℂ) (hc:∑z∈S,c z=0):
    ∃K:ℝ,0≤K∧∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      ‖inner ℂ a.1 (asepFiniteDegreeOneSource S m c)‖≤K*Real.sqrt (actualPalmGraphEnergy a):=by
  obtain ⟨C,hC,H⟩:=asepFiniteDegreeOneZeroSumSourceReferenceDual ρ hρ hρ1 p hp hpos hx hy S m c hc
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  refine ⟨C*Real.sqrt (500/r),by positivity,?_⟩
  intro a ha
  let G:=actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha
  have h:= (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).2
  rw [←actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy a ha] at h
  have hG:‖G‖^2≤500/r*actualPalmGraphEnergy a:=by
    change r*‖G‖^2≤500*actualPalmGraphEnergy a at h
    rw [show 500/r*actualPalmGraphEnergy a=500*actualPalmGraphEnergy a/r by ring]
    apply (le_div_iff₀ hr).mpr
    calc
      _=r*‖G‖^2:=by ring
      _≤_:=h
  have hGN:‖G‖≤Real.sqrt (500/r)*Real.sqrt (actualPalmGraphEnergy a):=by
    rw [←Real.sqrt_sq (norm_nonneg G),←Real.sqrt_mul (by positivity:0≤500/r)]
    exact Real.sqrt_le_sqrt hG
  exact (H ⟨a,ha⟩).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hGN hC)

#print axioms asepFiniteDegreeOneSource
#print axioms asepFiniteDegreeOneSourcePair
#print axioms asepFiniteDegreeOneZeroSumSourceReferenceDual
#print axioms asepFiniteDegreeOneZeroSumSourceTrueDual
end
end ASEPTwoPin
