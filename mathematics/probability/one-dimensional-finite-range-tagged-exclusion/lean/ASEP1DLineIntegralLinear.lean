import ASEP1DLineCylinderIntegralL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineCylinderIntegral_add (m:Bool) (S:Finset ℤ) (F G:LineCylinderSpace) (T:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineCylinderIntegral m S (F+G) T ω=lineCylinderIntegral m S F T ω+lineCylinderIntegral m S G T ω:=by
  have hI(H:LineCylinderSpace):IntervalIntegrable (fun v:ℝ=>H.1 (lineObserved m S ω v.toNNReal)) volume 0 (T:ℝ):=by
    obtain ⟨B,hB⟩:=H.2.2.1
    have E:Measurable (fun v:ℝ=>(ω,v.toNNReal):ℝ→PathTime S):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have hg0:Measurable (fun q:PathTime S=>H.1 (lineObserved m S q.1 q.2)):=H.2.1.comp (lineObserved_jointMeasurable m S)
    have hM:Measurable (fun v:ℝ=>H.1 (lineObserved m S ω v.toNNReal)):=by
      change Measurable ((fun q:PathTime S=>H.1 (lineObserved m S q.1 q.2)) ∘ (fun v:ℝ=>(ω,v.toNNReal)))
      exact hg0.comp E
    constructor <;> apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable B <;>
      exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hB _
  unfold lineCylinderIntegral
  simp only [Submodule.coe_add,Pi.add_apply]
  exact intervalIntegral.integral_add (hI F) (hI G)
theorem lineCylinderIntegral_smul (m:Bool) (S:Finset ℤ) (c:ℝ) (F:LineCylinderSpace) (T:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineCylinderIntegral m S (c•F) T ω=c*lineCylinderIntegral m S F T ω:=by
  unfold lineCylinderIntegral
  simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
def lineCylinderIntegralLinear (m:Bool) (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (T:NNReal):
    LineCylinderSpace→ₗ[ℝ]LinePathL2 S ρ hρ hρ1 p hp where
  toFun F:=lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T
  map_add' F G:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp (F+G) T),MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp F T),MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp G T),Lp.coeFn_add (lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T) (lineCylinderIntegralL2 m S ρ hρ hρ1 p hp G T)] with ω h1 h2 h3 h4
    rw [h4]
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (F+G) T ω=_ at h1
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T ω=_ at h2
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp G T ω=_ at h3
    rw [h1,Pi.add_apply,h2,h3]
    exact lineCylinderIntegral_add m S F G T ω
  map_smul' c F:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp (c•F) T),MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp F T),Lp.coeFn_smul c (lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T)] with ω h1 h2 h3
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (c•F) T ω=(c•lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T) ω
    rw [h3]
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (c•F) T ω=_ at h1
    change lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T ω=_ at h2
    rw [h1,Pi.smul_apply,h2]
    exact lineCylinderIntegral_smul m S c F T ω
theorem lineCylinderIntegral_transfer (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal):
    ∃K:LineL2 ρ hρ hρ1→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
      ∀F,K (lineCylinderToLp ρ hρ hρ1 F)=lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T:=by
  apply hilbertRangeFactorization (lineCylinderToLp ρ hρ hρ1) (lineCylinderIntegralLinear m S ρ hρ hρ1 p hp T) (T:ℝ) (NNReal.coe_nonneg T)
  intro F
  exact lineCylinderIntegralL2_bound m S hS ρ hρ hρ1 p hp hpos F T
#print axioms lineCylinderIntegral_add
#print axioms lineCylinderIntegral_smul
#print axioms lineCylinderIntegralLinear
#print axioms lineCylinderIntegral_transfer
end
end ASEP1D
