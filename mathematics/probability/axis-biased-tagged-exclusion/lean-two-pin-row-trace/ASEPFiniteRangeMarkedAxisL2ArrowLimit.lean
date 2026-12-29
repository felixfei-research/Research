import ASEPFiniteRangeMarkedKVPhysicalCylinderArrowLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedAxisRawMartingaleL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (T:NNReal):
    MemLp (asepFiniteRangeMarkedAxisRawMartingale D p k T) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let f:=fun i:{z:Site // z∈D}=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(actualPalmSiteAxis k i.val:ℝ)*asepFiniteRangeMarkedCompensatedCount D p i T a
  have hI:∀i,MemLp (f i) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=fun i=>(asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i T).const_mul _
  have hS:∀S:Finset ({z:Site // z∈D}),MemLp (fun a=>∑i∈S,f i a) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hI i).add ih
  exact hS Finset.univ

def asepFiniteRangeMarkedAxisRawMartingaleL2Vector (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (T:NNReal):
    Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).toLp _

theorem asepFiniteRangeMarkedCylinderL2ArrowNorm (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    ‖asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T‖^2=
      (T:ℝ)*‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  unfold asepFiniteRangeMarkedCylinderMartingaleL2Vector
  rw [actualPalmRealLpSquareIntegral]
  exact asepFiniteRangeMarkedEnvMartingaleArrowNormEnergy D hD ρ hρ hρ1 p hp hpos V g hg hReal T

theorem asepFiniteRangeMarkedAxisCylinderL2ArrowInner (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T)
      (asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) (asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg))).re:=by
  unfold asepFiniteRangeMarkedAxisRawMartingaleL2Vector asepFiniteRangeMarkedCylinderMartingaleL2Vector
  rw [L2.inner_def]
  have hE:(fun a=>inner ℝ ((asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).toLp _ a)
      ((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g T).toLp _ a))=ᶠ[ae (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)]
      (fun a=>asepFiniteRangeMarkedAxisRawMartingale D p k T a*asepFiniteRangeMarkedEnvMartingale D ρ p V g T a):=by
    filter_upwards [(asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).coeFn_toLp,
      (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g T).coeFn_toLp] with a h1 h2
    rw [h1,h2]
    simp [RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae hE]
  exact asepFiniteRangeMarkedAxisMixedArrowEnergy D hD ρ hρ hρ1 p hp hpos k V g hg hReal T

theorem asepFiniteRangeMarkedCylinderL2ArrowLimitCovariance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)) (T:NNReal):
    ∃M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M)∧
      ‖M‖^2=(T:ℝ)*‖u‖^2∧
      inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T) M=(T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) u).re:=by
  obtain ⟨M,hM⟩:=asepFiniteRangeMarkedCylinderMartingaleEnergyCompletion D hD ρ hρ hρ1 p hp hpos V g hg hReal
    (asepFiniteRangeMarkedCylinderArrowLimitEnergyCauchy D hD ρ hρ hρ1 p hp hpos V g hg u hU) T
  refine ⟨M,hM,?_,?_⟩
  · have H1:=hM.norm.pow 2
    have H2:Tendsto (fun n=>(T:ℝ)*‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))‖^2) atTop (𝓝 ((T:ℝ)*‖u‖^2)):=tendsto_const_nhds.mul (hU.norm.pow 2)
    apply tendsto_nhds_unique H1
    apply H2.congr'
    filter_upwards [] with n
    exact (asepFiniteRangeMarkedCylinderL2ArrowNorm D hD ρ hρ hρ1 p hp hpos _ _ (hg n) (hReal n) T).symm
  · have H1:=tendsto_const_nhds.inner hM (𝕜:=ℝ) (x:=asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T)
    have H2: Tendsto (fun n=> (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) (asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)))).re) atTop
      (𝓝 ((T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) u).re)):=tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hU))
    apply tendsto_nhds_unique H1
    apply H2.congr'
    filter_upwards [] with n
    exact (asepFiniteRangeMarkedAxisCylinderL2ArrowInner D hD ρ hρ hρ1 p hp hpos k _ _ (hg n) (hReal n) T).symm

#print axioms asepFiniteRangeMarkedAxisRawMartingaleL2
#print axioms asepFiniteRangeMarkedCylinderL2ArrowNorm
#print axioms asepFiniteRangeMarkedAxisCylinderL2ArrowInner
#print axioms asepFiniteRangeMarkedCylinderL2ArrowLimitCovariance
end
end ASEPTwoPin
