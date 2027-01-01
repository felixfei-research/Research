import RobinSliceShiftLower
import RobinGap
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
def sliceUnitMu (β w : ℝ) := (evenRoot (w*β/2)/(w/2))^2
theorem even_root_square_ge_eta_sub_sq {η : ℝ} (hη : 0<η) :
    η≤(evenRoot η)^2+η^2 := by
  obtain ⟨hr,he⟩:=evenRoot_pos_spec hη
  let r:=evenRoot η
  change r∈Ioo 0 (π/2) at hr
  change evenCurve r=η at he
  have hcos:=cos_pos_of_mem_Ioo (show r∈Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩)
  have hsin:=sin_nonneg_of_nonneg_of_le_pi hr.1.le (by linarith [hr.2,Real.pi_pos])
  have hsc : sin r*cos r≤r := (mul_le_of_le_one_right hsin (cos_le_one r)).trans (sin_le hr.1.le)
  have hP : η*cos r=r*sin r := by
    rw [←he,evenCurve,tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have hQ : (r^2+η^2)*(cos r)^2=r^2 := by
    have H:=congrArg (fun x : ℝ=>x^2) hP
    have H2:=congrArg (fun x : ℝ=>r^2*x) (sin_sq_add_cos_sq r)
    nlinarith only [H,H2]
  apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hcos))
  rw [hQ]
  calc
    η*cos r ^ 2 = (η*cos r)*cos r := by ring
    _ = r*(sin r*cos r) := by rw [hP];ring
    _ ≤ r^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_left hsc hr.1.le
theorem slice_unit_mu_pos {β w : ℝ} (hβ : 0<β) (hw : 0<w) : 0<sliceUnitMu β w := by
  unfold sliceUnitMu
  exact sq_pos_of_pos (div_pos (evenRoot_pos_spec (by positivity : 0<w*β/2)).1.1 (by positivity))
theorem slice_unit_mu_deriv {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    HasDerivAt (sliceUnitMu β) (sliceUnitMu β w / w *
      (2*(w*β/2)/((evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2)-2)) w := by
  let η:=w*β/2
  have hη : 0<η:=by dsimp [η]; positivity
  have hD : HasDerivAt (fun x : ℝ=>x*β/2) (β/2) w := by
    simpa using ((hasDerivAt_id w).mul_const β).div_const 2
  have H:=(evenBranchSq_deriv hη).comp w hD
  have hW : HasDerivAt (fun x : ℝ=>(x/2)^2) (w/2) w := by
    convert ((hasDerivAt_id w).div_const (2:ℝ)).pow 2 using 1 <;> simp [id] <;> ring
  have H':=H.div hW (show (w/2)^2≠0 by positivity)
  have he : sliceUnitMu β=(fun x=>(evenRoot (x*β/2))^2/(x/2)^2) := by funext x; simp [sliceUnitMu,div_pow]
  rw [he]
  convert H' using 1
  dsimp [η,Function.comp_def]
  have hDen : 0<(evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2:=by positivity
  field_simp [hw.ne',hDen.ne']
theorem slice_unit_mu_log_slope {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    1≤ -w*deriv (sliceUnitMu β) w/sliceUnitMu β w ∧
      -w*deriv (sliceUnitMu β) w/sliceUnitMu β w≤2 := by
  let η:=w*β/2
  have hη : 0<η:=by dsimp [η]; positivity
  let A:=(evenRoot η)^2+η+η^2
  have hA : 0<A:=by dsimp [A]; positivity
  have hA2 : 2*η≤A:=by dsimp [A]; linarith [even_root_square_ge_eta_sub_sq hη]
  have hp:=slice_unit_mu_pos hβ hw
  rw [(slice_unit_mu_deriv hβ hw).deriv]
  change 1≤ -w*(sliceUnitMu β w/w*(2*η/A-2))/sliceUnitMu β w ∧ _≤2
  have HE : -w*(sliceUnitMu β w/w*(2*η/A-2))/sliceUnitMu β w=2-2*η/A := by field_simp [hw.ne',hp.ne',hA.ne'];ring
  rw [HE]
  have hLo : 0≤2*η/A:=by positivity
  have hHi : 2*η/A≤1 := (div_le_iff₀ hA).mpr (by simpa using hA2)
  constructor <;> linarith
theorem slice_gap_energy_lower {l r β : ℝ} (hlr : l<r) (hβ : 0≤β) :
    π^2/(r-l)^2≤sliceGapEnergy l r β := by
  have ha : 0<sliceHalfWidth l r:=by unfold sliceHalfWidth; linarith
  have H:=gap_strictMono.monotoneOn (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl) (show sliceHalfWidth l r*β∈Ici 0 from mem_Ici.mpr (mul_nonneg ha.le hβ)) (mul_nonneg ha.le hβ)
  rw [gap_zero] at H
  unfold gap at H
  unfold sliceGapEnergy sliceGroundEnergy
  rw [div_pow,div_pow,←sub_div]
  have hEq : π^2/(r-l)^2=(π/2)^2/(sliceHalfWidth l r)^2 := by
    unfold sliceHalfWidth
    field_simp [sub_ne_zero.mpr hlr.ne']
  rw [hEq]
  exact div_le_div_of_nonneg_right H (sq_nonneg _)
#print axioms even_root_square_ge_eta_sub_sq
#print axioms slice_unit_mu_pos
#print axioms slice_unit_mu_deriv
#print axioms slice_unit_mu_log_slope
#print axioms slice_gap_energy_lower
end RobinFull
