import LiebActualPhysicalHarrimanKineticBound

/-! The original input to D(f) is only a physical real root and
its compact-C1 approximation. The actual projected AC marginal,
its matching mass and derivative energy bound are constructed
from the proved Hilbert-fibre marginal on the true Cartesian
head/tail space, not assumed as independent hypotheses. -/
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)

structure ActualPhysicalRootApprox (d : ℕ) where
  f : (Fin (d+1)→ℝ)→ℝ
  df : Fin (d+1)→(Fin (d+1)→ℝ)→ℝ
  approx : ℕ→(Fin (d+1)→ℝ)→ℝ
  approxJet : ℕ→Fin (d+1)→(Fin (d+1)→ℝ)→ℝ
  fMeasure : Measurable f
  dfMeasure : ∀ j,Measurable (df j)
  fMem : MemLp f 2
  dfMem : ∀ j,MemLp (df j) 2
  approxContinuous : ∀ l,Continuous (approx l)
  approxJetContinuous : ∀ l j,Continuous (approxJet l j)
  approxCompact : ∀ l,HasCompactSupport (approx l)
  approxJetCompact : ∀ l j,HasCompactSupport (approxJet l j)
  approxDerivative : ∀ l j z t,HasDerivAt (fun s=>approx l (j.insertNth s z)) (approxJet l j (j.insertNth t z)) t
  approxStrong : Tendsto (fun l=>∫ x,(approx l x-f x)^2) atTop (𝓝 0)
  approxJetStrong : ∀ j,Tendsto (fun l=>∫ x,(approxJet l j x-df j x)^2) atTop (𝓝 0)

theorem actual_cartesian_head_tail_continuous :
    Continuous (actualCartesianHeadTail d) := by
  have h (x : E) := actual_cartesian_head_tail_apply x
  simpa only [h] using ((continuous_apply (0:Fin (d+1))).prodMk
    (continuous_pi fun k=>continuous_apply ((0:Fin (d+1)).succAbove k)) :
      Continuous (fun x : E=>(x 0,(0:Fin (d+1)).removeNth x)))

theorem actual_cartesian_head_tail_symm_continuous :
    Continuous (actualCartesianHeadTail d).symm := by
  change Continuous (fun p : ℝ×Z=>actualRetainedCoordinateSplit (0:Fin (d+1)) (p.2,p.1))
  exact (actualRetainedCoordinateSplit_continuous 0).comp (continuous_snd.prodMk continuous_fst)

def actualPhysicalRootProjectedField (F : ActualPhysicalRootApprox d) :
    ActualHilbertCoordinateSobolevField (volume : Measure Z) ℝ := by
  let e := actualCartesianHeadTail d
  have he (p : ℝ×Z) : e.symm p=(0:Fin (d+1)).insertNth p.1 p.2 := by
    unfold e actualCartesianHeadTail
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hC := actual_cartesian_head_tail_continuous (d:=d)
  have hCs := actual_cartesian_head_tail_symm_continuous (d:=d)
  have hp := (actual_cartesian_head_tail_measure d).symm e
  refine {
    value := F.f ∘ e.symm
    jet := F.df 0 ∘ e.symm
    approx := fun l=>F.approx l ∘ e.symm
    approxJet := fun l=>F.approxJet l 0 ∘ e.symm
    valueMem := F.fMem.comp_measurePreserving hp
    jetMem := (F.dfMem 0).comp_measurePreserving hp
    approxContinuous := fun l=>(F.approxContinuous l).comp hCs
    approxJetContinuous := fun l=>(F.approxJetContinuous l 0).comp hCs
    approxCompact := fun l=>actual_coordinate_pullback_hasCompactSupport e.symm hC (F.approx l) (F.approxCompact l)
    approxJetCompact := fun l=>actual_coordinate_pullback_hasCompactSupport e.symm hC (F.approxJet l 0) (F.approxJetCompact l 0)
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro l t y
    simp only [Function.comp_apply,he]
    exact F.approxDerivative l 0 y t
  · simp only [Real.norm_eq_abs,sq_abs,Function.comp_apply]
    apply F.approxStrong.congr'
    filter_upwards [] with l
    exact (hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.approx l x-F.f x)^2)).symm
  · simp only [Real.norm_eq_abs,sq_abs,Function.comp_apply]
    apply (F.approxJetStrong 0).congr'
    filter_upwards [] with l
    exact (hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.approxJet l 0 x-F.df 0 x)^2)).symm

theorem actual_positive_root_to_Harriman_input (F : ActualPhysicalRootApprox d)
    (hm : 0<∫ x,(F.f x)^2) :
    ∃ H : ActualHarrimanPhysicalInput d,
      H.f=F.f ∧ H.df=F.df ∧ H.m=(∫ x,(F.f x)^2) ∧
      (∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2) ∧
      (∫ t,(H.da t)^2)≤∫ x,(F.df 0 x)^2 := by
  let G := actualPhysicalRootProjectedField F
  let e := actualCartesianHeadTail d
  have hp := (actual_cartesian_head_tail_measure d).symm e
  obtain ⟨a,hNonneg,hCont,ha,hd,hAe,hAC,hMass,hEner⟩ :=
    actual_Hilbert_coordinate_field_marginal_AC (volume : Measure Z) G
  let m := ∫ x,(F.f x)^2
  have hMass' : (∫ t,(a t)^2)=m := by
    have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.f x)^2)
    rw [hMass]
    simpa only [G,actualPhysicalRootProjectedField,Real.norm_eq_abs,sq_abs] using h
  let H : ActualHarrimanPhysicalInput d := {
    a := a
    da := G.rootDensityJet
    m := m
    f := F.f
    df := F.df
    approx := F.approx
    approxJet := F.approxJet
    posMass := hm
    aMem := ha
    daMem := hd
    aAC := hAC
    aMass := hMass'
    fMass := rfl
    fMeasure := F.fMeasure
    dfMeasure := F.dfMeasure
    fMem := F.fMem
    dfMem := F.dfMem
    approxContinuous := F.approxContinuous
    approxJetContinuous := F.approxJetContinuous
    approxCompact := F.approxCompact
    approxJetCompact := F.approxJetCompact
    approxDerivative := F.approxDerivative
    approxStrong := F.approxStrong
    approxJetStrong := F.approxJetStrong }
  refine ⟨H,rfl,rfl,rfl,?_,?_⟩
  · filter_upwards [hAe] with t ht
    change (∫ y : Z,(F.f ((0:Fin (d+1)).insertNth t y))^2)=(a t)^2
    rw [ht,ActualHilbertCoordinateSobolevField.rootDensity]
    rw [Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
    simp only [G,actualPhysicalRootProjectedField,Function.comp_apply,Real.norm_eq_abs,sq_abs]
    apply integral_congr_ae
    filter_upwards [] with y
    congr 2
  · change (∫ t,(G.rootDensityJet t)^2)≤_
    have hEq : (∫ p,‖G.jet p‖^2 ∂(volume : Measure ℝ).prod (volume : Measure Z))=∫ x,(F.df 0 x)^2 := by
      have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.df 0 x)^2)
      simpa only [G,actualPhysicalRootProjectedField,Real.norm_eq_abs,sq_abs] using h
    exact hEner.trans_eq hEq

#print axioms actual_cartesian_head_tail_continuous
#print axioms actual_cartesian_head_tail_symm_continuous
#print axioms actualPhysicalRootProjectedField
#print axioms actual_positive_root_to_Harriman_input
end LiebFiniteSpinSewing
