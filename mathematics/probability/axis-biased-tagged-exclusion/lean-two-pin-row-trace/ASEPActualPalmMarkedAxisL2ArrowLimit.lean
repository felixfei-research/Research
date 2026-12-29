import ASEPActualPalmMarkedKVPhysicalCylinderArrowLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedAxisRawMartingaleL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal):
    MemLp (actualPalmMarkedAxisRawMartingale p k T) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let f:=fun i:Fin 4=>fun a:ActualPalmMarkedRealTimePath=>(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*actualPalmMarkedCompensatedCount p i T a
  have hI:∀i,MemLp (f i) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=fun i=>(actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i T).const_mul _
  have hS:∀S:Finset (Fin 4),MemLp (fun a=>∑i∈S,f i a) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hI i).add ih
  exact hS Finset.univ

def actualPalmMarkedAxisRawMartingaleL2Vector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal):
    Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).toLp _

theorem actualPalmMarkedCylinderL2ArrowNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    ‖actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g T‖^2=
      (T:ℝ)*‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  unfold actualPalmMarkedCylinderMartingaleL2Vector
  rw [actualPalmRealLpSquareIntegral]
  exact actualPalmMarkedEnvMartingaleArrowNormEnergy ρ hρ hρ1 p hp hpos V g hg hReal T

theorem actualPalmMarkedAxisCylinderL2ArrowInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T)
      (actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g T)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg))).re:=by
  unfold actualPalmMarkedAxisRawMartingaleL2Vector actualPalmMarkedCylinderMartingaleL2Vector
  rw [L2.inner_def]
  have hE:(fun a=>inner ℝ ((actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).toLp _ a)
      ((actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g T).toLp _ a))=ᶠ[ae (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)]
      (fun a=>actualPalmMarkedAxisRawMartingale p k T a*actualPalmMarkedEnvMartingale ρ p V g T a):=by
    filter_upwards [(actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).coeFn_toLp,
      (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g T).coeFn_toLp] with a h1 h2
    rw [h1,h2]
    simp [RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae hE]
  exact actualPalmMarkedAxisMixedArrowEnergy ρ hρ hρ1 p hp hpos k V g hg hReal T

theorem actualPalmMarkedCylinderL2ArrowLimitCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)) (T:NNReal):
    ∃M:Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M)∧
      ‖M‖^2=(T:ℝ)*‖u‖^2∧
      inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T) M=(T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) u).re:=by
  obtain ⟨M,hM⟩:=actualPalmMarkedCylinderMartingaleEnergyCompletion ρ hρ hρ1 p hp hpos V g hg hReal
    (actualPalmMarkedCylinderArrowLimitEnergyCauchy ρ hρ hρ1 p hp hpos V g hg u hU) T
  refine ⟨M,hM,?_,?_⟩
  · have H1:=hM.norm.pow 2
    have H2:Tendsto (fun n=>(T:ℝ)*‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))‖^2) atTop (𝓝 ((T:ℝ)*‖u‖^2)):=tendsto_const_nhds.mul (hU.norm.pow 2)
    apply tendsto_nhds_unique H1
    apply H2.congr'
    filter_upwards [] with n
    exact (actualPalmMarkedCylinderL2ArrowNorm ρ hρ hρ1 p hp hpos _ _ (hg n) (hReal n) T).symm
  · have H1:=tendsto_const_nhds.inner hM (𝕜:=ℝ) (x:=actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T)
    have H2: Tendsto (fun n=> (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)))).re) atTop
      (𝓝 ((T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) u).re)):=tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hU))
    apply tendsto_nhds_unique H1
    apply H2.congr'
    filter_upwards [] with n
    exact (actualPalmMarkedAxisCylinderL2ArrowInner ρ hρ hρ1 p hp hpos k _ _ (hg n) (hReal n) T).symm

#print axioms actualPalmMarkedAxisRawMartingaleL2
#print axioms actualPalmMarkedCylinderL2ArrowNorm
#print axioms actualPalmMarkedAxisCylinderL2ArrowInner
#print axioms actualPalmMarkedCylinderL2ArrowLimitCovariance
end
end ASEPTwoPin
