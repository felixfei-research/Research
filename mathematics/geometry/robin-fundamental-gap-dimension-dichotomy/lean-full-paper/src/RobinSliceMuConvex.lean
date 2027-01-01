import RobinSliceMuMonotone
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1000000
def sliceLogSlope (β w : ℝ) := 2-2*(w*β/2)/((evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2)
theorem slice_log_slope_bounds {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    1≤sliceLogSlope β w ∧ sliceLogSlope β w≤2 := by
  have hη : 0<w*β/2 := by positivity
  have hA : 0<(evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2 := by positivity
  have H:=even_root_square_ge_eta_sub_sq hη
  have h1 : 2*(w*β/2)/((evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2)≤1 :=
    (div_le_iff₀ hA).mpr (by linarith)
  have h0 : 0≤2*(w*β/2)/((evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2) := by positivity
  unfold sliceLogSlope
  constructor <;> linarith
theorem slice_log_slope_deriv {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    ∃ d : ℝ,HasDerivAt (sliceLogSlope β) d w ∧ w*d≤1 := by
  let η:=w*β/2
  let R:=(evenRoot η)^2
  let A:=R+η+η^2
  have hη : 0<η:=by dsimp [η]; positivity
  have hR : 0≤R:=sq_nonneg _
  have hA : 0<A:=by dsimp [A]; positivity
  have hηD : HasDerivAt (fun x : ℝ=>x*β/2) (β/2) w := by simpa using ((hasDerivAt_id w).mul_const β).div_const 2
  have hRD := (evenBranchSq_deriv hη).comp w hηD
  have hAD : HasDerivAt (fun x=>(evenRoot (x*β/2))^2+x*β/2+(x*β/2)^2)
      (2*R/A*(β/2)+β/2+2*η*(β/2)) w := by
    convert (hRD.add hηD).add (hηD.pow 2) using 1 <;> simp [A,R,η,Function.comp_def]
  have hD:=((hηD.const_mul 2).div hAD hA.ne').const_sub 2
  change HasDerivAt (sliceLogSlope β) _ w at hD
  refine ⟨_,hD,?_⟩
  have hηA : 2*η≤A := by dsimp [A,R]; linarith [even_root_square_ge_eta_sub_sq hη]
  have hRR : η*(2*R/A)≤R := by
    have H : 2*η/A≤1 := (div_le_iff₀ hA).mpr (by simpa using hηA)
    calc
      _ = R*(2*η/A) := by ring
      _ ≤ R := by simpa using mul_le_mul_of_nonneg_left H hR
  change w*(-((2*(β/2)*A-2*η*(2*R/A*(β/2)+β/2+2*η*(β/2)))/A^2))≤1
  have hWE : w*(β/2)=η := by dsimp [η];ring
  have hEq : w*(-((2*(β/2)*A-2*η*(2*R/A*(β/2)+β/2+2*η*(β/2)))/A^2)) =
      2*η*(η*(2*R/A)+η^2-R)/A^2 := by
    calc
      _ = (-(2*(w*(β/2))*A-2*η*(2*R/A*(w*(β/2))+w*(β/2)+2*η*(w*(β/2)))))/A^2 := by ring
      _ = _ := by rw [hWE]; dsimp [A]; ring
  rw [hEq]
  apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
  have h1 : 2*η*(η*(2*R/A)+η^2-R)≤2*η*η^2 := mul_le_mul_of_nonneg_left (by linarith [hRR]) (by positivity)
  have h2 : 2*η*η^2≤A^2 := by
    dsimp [A]
    nlinarith [sq_nonneg R,sq_nonneg η,mul_nonneg hR hη.le,mul_nonneg hR (sq_nonneg η),sq_nonneg (η^2)]
  simpa using h1.trans h2
theorem slice_mu_second_deriv {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    ∃ d : ℝ,HasDerivAt (deriv (sliceUnitMu β)) d w ∧ 0≤d := by
  obtain ⟨s',hs,hD⟩:=slice_log_slope_deriv hβ hw
  have hM:=slice_unit_mu_pos hβ hw
  have hS:=slice_log_slope_bounds hβ hw
  have hE : deriv (sliceUnitMu β) =ᶠ[𝓝 w] fun t=> -(sliceUnitMu β t/t)*sliceLogSlope β t := by
    filter_upwards [lt_mem_nhds hw] with t ht
    rw [(slice_unit_mu_deriv hβ ht).deriv]
    unfold sliceLogSlope
    ring
  have hU : HasDerivAt (sliceUnitMu β) (-(sliceUnitMu β w/w)*sliceLogSlope β w) w := by
    convert slice_unit_mu_deriv hβ hw using 1
    unfold sliceLogSlope;ring
  have H := ((hU.div (hasDerivAt_id w) hw.ne').neg.mul hs).congr_of_eventuallyEq hE

  refine ⟨_,H,?_⟩
  simp only [id_eq,Pi.neg_apply,Pi.div_apply]
  have he : 0≤sliceLogSlope β w*(sliceLogSlope β w+1)-w*s' := by nlinarith [hS.1,hD]
  have hEq : -((- (sliceUnitMu β w / w) * sliceLogSlope β w * w - sliceUnitMu β w * 1) / w ^ 2) * sliceLogSlope β w +
      -(sliceUnitMu β w / w) * s' = sliceUnitMu β w/w^2*(sliceLogSlope β w*(sliceLogSlope β w+1)-w*s') := by
    field_simp [hw.ne'];ring
  rw [hEq]
  exact mul_nonneg (div_nonneg hM.le (sq_nonneg _)) he
theorem slice_mu_convex {β : ℝ} (hβ : 0<β) : ConvexOn ℝ (Ioi 0) (sliceUnitMu β) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi _)
  · intro w hw
    exact (slice_unit_mu_deriv hβ hw).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact (slice_unit_mu_deriv hβ hw).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    obtain ⟨d,hd,h0⟩:=slice_mu_second_deriv hβ hw
    exact hd.differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    obtain ⟨d,hd,h0⟩:=slice_mu_second_deriv hβ hw
    change 0≤deriv (deriv (sliceUnitMu β)) w
    rw [hd.deriv]
    exact h0
#print axioms slice_log_slope_bounds
#print axioms slice_log_slope_deriv
#print axioms slice_mu_second_deriv
#print axioms slice_mu_convex
end RobinFull
