import BoseAnalyticHS
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical

/-- Independent simple isolated eigenvalue perturbation for an analytic
complex L² kernel family, restricted to a real parameter locus. The real
kernel has a simple strictly dominating Perron eigenvalue at all nearby
points. This records the classical Kato/Riesz-projection step only. -/
def ClassicalSimplePerronPerturbation : Prop :=
  ∀ {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
    (S : Set A) (p : E) (k : E → HistL2 (m.prod m))
    (f : E → Lp ℂ 2 (m.prod m)) (r : E → ℝ),
      AnalyticAt ℝ f p →
      (∀ᶠ x in 𝓝 p, (f x : A×A → ℂ) =ᵐ[m.prod m] fun a => (k x a : ℂ)) →
      (∀ᶠ x in 𝓝 p, ∃ D : PositiveKernelPerronData m S (actualKernelTransfer m (k x)), D.r = r x) →
      AnalyticAt ℝ r p

abbrev BoseRealParam := ℝ × ℝ × ℝ × ℝ

def positiveBoseParameters : Set BoseRealParam :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.2}

theorem positiveBoseParameters_open : IsOpen positiveBoseParameters := by
  unfold positiveBoseParameters
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd))))

def physicalComplexParamMap (x : BoseRealParam) : ComplexBondParam :=
  physicalComplexParameter x.1 x.2.1 x.2.2.1 x.2.2.2

lemma real_analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have ha : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log x * (1/2))) x :=
    analyticAt_rexp.comp ((analyticAt_log hx).mul analyticAt_const)
  refine ha.congr ?_
  filter_upwards [(isOpen_Ioi.mem_nhds hx)] with y hy
  exact ((Real.sqrt_eq_rpow y).trans (Real.rpow_def_of_pos hy _)).symm

theorem physicalComplexParam_realAnalytic {x : BoseRealParam} (hx : x ∈ positiveBoseParameters) :
    AnalyticAt ℝ physicalComplexParamMap x := by
  have hβ : AnalyticAt ℝ (fun x : BoseRealParam => x.1) x := analyticAt_fst
  have hU : AnalyticAt ℝ (fun x : BoseRealParam => x.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hμ : AnalyticAt ℝ (fun x : BoseRealParam => x.2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hJ : AnalyticAt ℝ (fun x : BoseRealParam => x.2.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hbJ : AnalyticAt ℝ (fun x : BoseRealParam => x.1*x.2.2.2) x := hβ.mul hJ
  have hsj : AnalyticAt ℝ Real.sqrt (x.1*x.2.2.2) := real_analyticAt_sqrt_of_pos (mul_pos hx.1 hx.2.2)
  have hs : AnalyticAt ℝ (fun x : BoseRealParam => Real.sqrt (x.1*x.2.2.2)) x := AnalyticAt.comp (f := fun x : BoseRealParam => x.1*x.2.2.2) hsj hbJ
  exact ((Complex.ofRealCLM.analyticAt _).comp (hβ.mul hU)).prod
    (((Complex.ofRealCLM.analyticAt _).comp (hβ.mul hμ)).prod ((Complex.ofRealCLM.analyticAt _).comp hs))

def bosePerronRadiusAt (classicalPerron : ClassicalPositiveKernelPerron) (x : BoseRealParam) : ℝ :=
  if h : x ∈ positiveBoseParameters then
    (actualSectorPerron classicalPerron x.1 x.2.1 x.2.2.1 x.2.2.2 h.1 h.2.1 h.2.2 0).r else 1

def boseRealZeroKernelAt (x : BoseRealParam) : HistL2 historyProduct :=
  if h : x ∈ positiveBoseParameters then
    boseSectorKernelL2 x.1 x.2.1 x.2.2.1 x.2.2.2 h.1 h.2.1 h.2.2.le 0 else 0

def boseThermodynamicPressure (classicalPerron : ClassicalPositiveKernelPerron) (x : BoseRealParam) : ℝ :=
  Real.log (bosePerronRadiusAt classicalPerron x) / x.1

theorem actual_bose_Perron_radius_analyticAt (classicalPerron : ClassicalPositiveKernelPerron)
    (cauchyL2 : ClassicalCauchyDominatedL2) (perturbation : ClassicalSimplePerronPerturbation)
    (p : BoseRealParam) (hp : p ∈ positiveBoseParameters) :
    AnalyticAt ℝ (bosePerronRadiusAt classicalPerron) p := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  obtain ⟨hA,hC,hz⟩ := physical_parameter_in_envelope p.1 p.2.1 p.2.2.1 p.2.2.2 hp.1 hp.2.1
  let A := p.1*p.2.1/2
  let B := p.1*p.2.2.1+1
  let C := (Real.sqrt (p.1*p.2.2.2)+1)^2
  change 0 < A at hA
  change 0 ≤ C at hC
  change physicalComplexParamMap p ∈ pathEnvelopeDomain A B C at hz
  let F := actualAnalyticSectorL2 A B C hA hC 0
  have ha : AnalyticAt ℂ F (physicalComplexParamMap p) := actual_analytic_sector_L2 cauchyL2 A B C hA hC 0 _ hz
  have hc := physicalComplexParam_realAnalytic hp
  have hL : AnalyticAt ℝ (F ∘ physicalComplexParamMap) p := ha.restrictScalars.comp hc
  have hn : ∀ᶠ x in 𝓝 p, physicalComplexParamMap x ∈ pathEnvelopeDomain A B C :=
    hc.continuousAt ((pathEnvelopeDomain_open A B C).mem_nhds hz)
  have hpos : ∀ᶠ x in 𝓝 p, x ∈ positiveBoseParameters := positiveBoseParameters_open.mem_nhds hp
  refine perturbation bondMeasure (historySector 0) p boseRealZeroKernelAt (F ∘ physicalComplexParamMap)
    (bosePerronRadiusAt classicalPerron) hL ?_ ?_
  · filter_upwards [hpos,hn] with x hx hz'
    simp only [boseRealZeroKernelAt,dif_pos hx,Function.comp_apply]
    exact actual_analytic_sector_L2_specializes A B C hA hC 0 x.1 x.2.1 x.2.2.1 x.2.2.2
      hx.1 hx.2.1 hx.2.2.le hz'
  · filter_upwards [hpos] with x hx
    have hk : boseRealZeroKernelAt x =
        boseSectorKernelL2 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.le 0 := dif_pos hx
    rw [hk,bosePerronRadiusAt,dif_pos hx]
    exact ⟨actualSectorPerron classicalPerron x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2 0,rfl⟩

theorem actual_bose_thermodynamic_pressure_realAnalytic (classicalPerron : ClassicalPositiveKernelPerron)
    (cauchyL2 : ClassicalCauchyDominatedL2) (perturbation : ClassicalSimplePerronPerturbation) :
    AnalyticOnNhd ℝ (boseThermodynamicPressure classicalPerron) positiveBoseParameters := by
  intro p hp
  have hr : 0 < bosePerronRadiusAt classicalPerron p := by
    rw [bosePerronRadiusAt,dif_pos hp]
    exact (actualSectorPerron classicalPerron p.1 p.2.1 p.2.2.1 p.2.2.2 hp.1 hp.2.1 hp.2.2 0).r_pos
  exact ((analyticAt_log hr).comp
    (actual_bose_Perron_radius_analyticAt classicalPerron cauchyL2 perturbation p hp)).div analyticAt_fst hp.1.ne'

theorem actual_bose_common_analytic_pressure (classicalPerron : ClassicalPositiveKernelPerron)
    (cauchyL2 : ClassicalCauchyDominatedL2) (perturbation : ClassicalSimplePerronPerturbation)
    (blockPower : ClassicalDiagonalBlockPower) (traceKernel : ClassicalTraceOfKernel)
    (traceComparison : BoseWinding.FiniteTraceComparison)
    (p : BoseRealParam) (hp : p ∈ positiveBoseParameters)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ}
    (openTrace : BoseWinding.OpenTraceData p.1 p.2.1 p.2.2.1 p.2.2.2 Zlim Nlim)
    (Zcycle : ℕ → ℝ) (cycleLimit : ∀ L, ∀ hL : 3 ≤ L,
      Tendsto (fun Q : ℕ => cyclicBoseHeatCutoff L Q (by omega) p.1 p.2.1 p.2.2.1 p.2.2.2)
        atTop (𝓝 (Zcycle L))) :
    AnalyticAt ℝ (boseThermodynamicPressure classicalPerron) p ∧
    Tendsto (fun L : ℕ => Real.log (Zlim L)/(p.1*(L:ℝ))) atTop (𝓝 (boseThermodynamicPressure classicalPerron p)) ∧
    Tendsto (fun L : ℕ => Real.log (Zcycle L)/(p.1*(L:ℝ))) atTop (𝓝 (boseThermodynamicPressure classicalPerron p)) := by
  refine ⟨actual_bose_thermodynamic_pressure_realAnalytic classicalPerron cauchyL2 perturbation p hp,?_⟩
  unfold boseThermodynamicPressure bosePerronRadiusAt
  rw [dif_pos hp]
  exact actual_bose_common_pressure classicalPerron blockPower traceKernel traceComparison
    hp.1 hp.2.1 hp.2.2 openTrace Zcycle cycleLimit

#print axioms actual_bose_Perron_radius_analyticAt
#print axioms actual_bose_thermodynamic_pressure_realAnalytic
#print axioms actual_bose_common_analytic_pressure
end BoseTransfer
