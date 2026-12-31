import SemidiskBoundaryMeasure
import SemidiskBoundaryCutoff
import SemidiskGlobalLipschitz
import Mathlib.MeasureTheory.Measure.Support
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace SemidiskPhysical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

theorem greenMeasure_ball_le_test {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (p:Point) {r:ℝ} (hr:0<r) :
    greenBoundaryMeasure ho hb hn hconv u hu (closedBall p r) ≤
      ENNReal.ofReal (∫ z,mass Ω u z*(planarLaplacian (boundaryCutoff p r) z+firstLambda Ω*boundaryCutoff p r z)) := by
  let f:CompactlySupportedContinuousMap Point ℝ:=⟨⟨boundaryCutoff p r,(boundaryCutoff_smooth p r).continuous⟩,boundaryCutoff_compact p hr⟩
  have H:=RealRMK.rieszMeasure_le_of_eq_one (greenPositiveFunctional ho hb hn hconv u hu)
    (f:=f) (boundaryCutoff_nonneg p r) (isCompact_closedBall p r) (fun z hz=>boundaryCutoff_one p hr z hz)
  have he:=RealRMK.integral_rieszMeasure (greenPositiveFunctional ho hb hn hconv u hu) f
  have hG:=greenBoundaryMeasure_test ho hb hn hconv u hu (boundaryCutoff p r) (boundaryCutoff_smooth p r) (boundaryCutoff_compact p hr)
  exact H.trans_eq (congrArg ENNReal.ofReal (he.symm.trans hG))

theorem greenMeasure_support_boundary {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    (greenBoundaryMeasure ho hb hn hconv u hu).support⊆frontier Ω := by
  let μ:=greenBoundaryMeasure ho hb hn hconv u hu
  intro p hp
  by_contra hpB
  rw [frontier,ho.interior_eq,mem_diff,not_and_or] at hpB
  have hz:∃ r:ℝ,0<r ∧ μ (closedBall p r)=0 := by
    rcases hpB with hpB|hpB
    · have hOpen:IsOpen (closure Ω)ᶜ:=isClosed_closure.isOpen_compl
      obtain ⟨R,hR,hB⟩:=Metric.isOpen_iff.mp hOpen p hpB
      let r:=R/4
      have hr:0<r:=by dsimp [r];positivity
      have hcut:tsupport (boundaryCutoff p r)⊆(closure Ω)ᶜ :=
        (boundaryCutoff_tsupport p hr).trans ((closedBall_subset_ball (by dsimp [r];linarith)).trans hB)
      have hLap:tsupport (planarLaplacian (boundaryCutoff p r))⊆(closure Ω)ᶜ:=lap_tsupport_subset.trans hcut
      have h0:(∫ z,mass Ω u z*(planarLaplacian (boundaryCutoff p r) z+firstLambda Ω*boundaryCutoff p r z))=0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [mass_support Ω ho.measurableSet u] with z hz
        by_cases h:z∈Ω
        · have h1:boundaryCutoff p r z=0:=Function.notMem_support.mp (fun H=>hcut (subset_tsupport _ H) (subset_closure h))
          have h2:planarLaplacian (boundaryCutoff p r) z=0:=Function.notMem_support.mp (fun H=>hLap (subset_tsupport _ H) (subset_closure h))
          rw [h1,h2];simp
        · rw [hz h];simp
      have H:=greenMeasure_ball_le_test ho hb hn hconv u hu p hr
      rw [h0,ENNReal.ofReal_zero] at H
      exact ⟨r,hr,le_antisymm H bot_le⟩
    · obtain ⟨R,hR,hB⟩:=Metric.isOpen_iff.mp ho p (not_not.mp hpB)
      let r:=R/4
      have hr:0<r:=by dsimp [r];positivity
      have hs:tsupport (boundaryCutoff p r)⊆Ω:=(boundaryCutoff_tsupport p hr).trans ((closedBall_subset_ball (by dsimp [r];linarith)).trans hB)
      have h0:=weakGround_distribution u hu _ (boundaryCutoff_smooth p r) (boundaryCutoff_compact p hr) hs
      have H:=greenMeasure_ball_le_test ho hb hn hconv u hu p hr
      rw [h0,ENNReal.ofReal_zero] at H
      exact ⟨r,hr,le_antisymm H bot_le⟩
  obtain ⟨r,hr,h0⟩:=hz
  exact (ne_of_gt ((Measure.mem_support_iff_forall p).mp hp _ (closedBall_mem_nhds p hr))) h0

theorem greenMeasure_ae_boundary {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∀ᵐ z ∂greenBoundaryMeasure ho hb hn hconv u hu,z∈frontier Ω := by
  have H:∀ᵐ z ∂greenBoundaryMeasure ho hb hn hconv u hu,
      z∈(greenBoundaryMeasure ho hb hn hconv u hu).support := Measure.support_mem_ae
  exact H.mono (fun z hz=>greenMeasure_support_boundary ho hb hn hconv u hu hz)

theorem greenMeasure_small_ball_bound {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ B:ℝ,0<B ∧ ∀ p:Point,∀ r:ℝ,0<r → r≤1 →
      greenBoundaryMeasure ho hb hn hconv u hu (closedBall p r)≤ENNReal.ofReal (B*r) := by
  obtain ⟨C,hC⟩:=interiorRep_lipschitz ho hb hn hconv u hu
  let U:=interiorRep u
  let M:=groundMollBound Ω
  let K:Point→ℝ:=boundaryBumpBase
  let D:=∫ z,|planarLaplacian K z|
  let N:=∫ z,K z
  have hM:0≤M:=groundMollBound_nonneg Ω
  have hD:0≤D:=integral_nonneg (fun z=>abs_nonneg _)
  have hN:0≤N:=integral_nonneg (fun z=>boundaryBumpBase.nonneg)
  let B:=2*(C:ℝ)*D+firstLambda Ω*M*N+1
  have hLam:0≤firstLambda Ω:=(firstLambda_positive ho hb hn).le
  have hB:0<B:=by dsimp only [B];positivity
  refine ⟨B,hB,fun p r hr hr1=>?_⟩
  let φ:=boundaryCutoff p r
  have hφ:ContDiff ℝ ∞ φ:=boundaryCutoff_smooth p r
  have hpc:HasCompactSupport φ:=boundaryCutoff_compact p hr
  have hUc:Continuous U:=interiorRep_continuous ho hb hn hconv u hu
  have hI1:Integrable (fun z=>U z*planarLaplacian φ z):=(hUc.mul (lap_continuous hφ)).integrable_of_hasCompactSupport (lap_compact hpc).mul_left
  have hI2:Integrable (fun z=>U z*φ z):=(hUc.mul hφ.continuous).integrable_of_hasCompactSupport hpc.mul_left
  have hI3:Integrable (fun z=>(U z-U p)*planarLaplacian φ z):=((hUc.sub continuous_const).mul (lap_continuous hφ)).integrable_of_hasCompactSupport (lap_compact hpc).mul_left
  have hL:Integrable (planarLaplacian φ):=(lap_continuous hφ).integrable_of_hasCompactSupport (lap_compact hpc)
  have hLap:(∫ z,U z*planarLaplacian φ z)=∫ z,(U z-U p)*planarLaplacian φ z := by
    simp_rw [sub_mul]
    rw [integral_sub hI1 (hL.const_mul _),integral_const_mul,integral_lap_zero hφ hpc,mul_zero,sub_zero]
  have hLapB:(∫ z,(U z-U p)*planarLaplacian φ z)≤2*(C:ℝ)*r*D := by
    have H:(∫ z,(U z-U p)*planarLaplacian φ z)≤∫ z,2*(C:ℝ)*r*|planarLaplacian φ z| := by
      apply integral_mono hI3 (hL.abs.const_mul _)
      intro z
      change (U z-U p)*planarLaplacian φ z≤_
      by_cases hz:planarLaplacian φ z=0
      · simp [hz]
      · have hs: z∈closedBall p (2*r):=boundaryCutoff_tsupport p hr (lap_tsupport_subset (subset_tsupport _ hz))
        have H:=hC.dist_le_mul z p
        rw [Real.dist_eq] at H
        rw [mem_closedBall] at hs
        have H1:|U z-U p|≤2*(C:ℝ)*r:=H.trans (by nlinarith [mul_le_mul_of_nonneg_left hs C.coe_nonneg])
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right H1 (abs_nonneg _))
    rw [integral_const_mul,boundaryCutoff_lap_integral p hr] at H
    exact H
  have hMassB:(∫ z,U z*φ z)≤M*r^2*N := by
    have H:(∫ z,U z*φ z)≤∫ z,M*φ z := by
      apply integral_mono hI2 ((hφ.continuous.integrable_of_hasCompactSupport hpc).const_mul _)
      intro z
      exact mul_le_mul_of_nonneg_right (interiorRep_uniform ho hb hn u hu z).2 (boundaryCutoff_nonneg p r z)
    rw [integral_const_mul,show (∫ z,φ z)=r^2*N from scaledTest_integral boundaryBumpBase.continuous p hr] at H
    convert H using 1
    ring
  have hTest:=greenMeasure_ball_le_test ho hb hn hconv u hu p hr
  apply hTest.trans
  apply ENNReal.ofReal_le_ofReal
  have he:(∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z))=
      ∫ z,U z*(planarLaplacian φ z+firstLambda Ω*φ z) := by
    apply integral_congr_ae
    filter_upwards [interiorRep_ae ho hb hn u hu] with z hz
    change U z=_ at hz
    rw [hz]
  rw [he]
  simp only [mul_add]
  have hI4:Integrable (fun z=>U z*(firstLambda Ω*φ z)) := by
    convert hI2.const_mul (firstLambda Ω) using 1 <;> funext z <;> ring
  rw [integral_add hI1 hI4,hLap]
  have hEq:(∫ z,U z*(firstLambda Ω*φ z))=firstLambda Ω*(∫ z,U z*φ z) := by
    rw [←integral_const_mul];congr 1;funext z;ring
  rw [hEq]
  have h1:=mul_le_mul_of_nonneg_left hMassB hLam
  have h2:r^2≤r:=by nlinarith
  have h3:=mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hLam hM) hN)
  dsimp [B]
  nlinarith only [hLapB,h1,h3,hr.le]

#print axioms greenMeasure_support_boundary
#print axioms greenMeasure_ae_boundary
#print axioms greenMeasure_small_ball_bound
end SemidiskPhysical
