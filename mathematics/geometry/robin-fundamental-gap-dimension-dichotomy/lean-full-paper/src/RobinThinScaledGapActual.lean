import RobinThinRawGapActual
import RobinThinSmoothSpectrum
import RobinThinLimit
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 1000000
theorem thin_scaled_gap_actual (k : ℕ) {D β : ℝ} (hD : 0<D) (hβ : 0<β) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hε : 0<ε,
        let K:=thinRawScale k D ε hD hε
        0≤robinEigenvalue K β 1-robinEigenvalue K β 0 ∧
        robinEigenvalue K β 1-robinEigenvalue K β 0≤A*Real.exp (-c/Real.sqrt ε) := by
  obtain ⟨B,C,hB,hC,H⟩:=thin_raw_gap_actual k hD hβ
  let c := wallRate k β*D/4
  have hdepth : 0<barrierDepth k β := by
    have := pressureGap_pos k
    unfold barrierDepth
    positivity
  have hc : 0<c := by dsimp [c,wallRate]; positivity
  let T := 2*exteriorDrop k β C/barrierDepth k β
  have hDrop : 0≤exteriorDrop k β C := by
    have Hp : RobinGap.ratio (k+2) (1/10)≤RobinGap.ratio (k+2) (3/40) :=
      (RobinGap.ratio_strictAntiOn _).antitoneOn (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num)
    unfold exteriorDrop
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr Hp)) (by positivity)
  have hT : 0≤T := by dsimp [T]; positivity
  have hEq ε : tailBound k D β C ε = T*Real.exp (-c/Real.sqrt ε) := by
    dsimp [tailBound,T,c]
    congr 2
    ring
  have hTail0 : Tendsto (tailBound k D β C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := (exp_inverse_sqrt_small hc).const_mul T
    rw [mul_zero] at H
    exact H.congr' (Filter.Eventually.of_forall (fun ε => (hEq ε).symm))
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, tailBound k D β C ε≤1/2 :=
    (hTail0.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono fun _ h => h.le
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs0 : Tendsto (fun ε : ℝ => 8*C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul (8*C)
  have hs1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 8*C*ε≤β*pressureGap k :=
    (hs0.eventually_lt_const (mul_pos hβ (pressureGap_pos k))).mono fun _ h => h.le
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioi (0:ℝ) := self_mem_nhdsWithin
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε≤1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono (fun _ h => h.le)
  have hgeo0 : Tendsto (fun ε : ℝ => 4*(k+2:ℝ)*ε^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (hid.pow 2).const_mul (4*(k+2:ℝ))
  have hgeo : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4*(k+2:ℝ)*ε^2≤3*D^2 :=
    (hgeo0.eventually_lt_const (by positivity : 0<3*D^2)).mono (fun _ h => h.le)
  have hsmallB : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*(2*β)≤B := by
    have H : Tendsto (fun ε : ℝ=>ε*(2*β)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hid.mul_const (2*β)
    exact (H.eventually_lt_const hB).mono (fun _ h=>h.le)
  let A := 8*(8/D)^2*T+1
  refine ⟨A,c,by dsimp [A]; positivity,hc,?_⟩
  filter_upwards [ht,hs1,he,hu,hgeo,hsmallB] with ε htail hsmall hε hε₁ hgeo hεB
  have hεp : 0<ε := hε
  obtain ⟨hdL,hdU⟩ := thinRawDiameter_bounds k hD hεp
  let raw := thinRawDiameter k D ε
  have hraw : 0<raw := hD.trans_le hdL
  have hd2 : raw≤2*D := hdU.trans (by
    have hh : D^2+4*(k+2:ℝ)*ε^2≤(2*D)^2 := by nlinarith only [hgeo]
    exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]))
  let s := D/raw
  have hs : 0<s := div_pos hD hraw
  have hsL : 1/2≤s := (le_div_iff₀ hraw).mpr (by linarith only [hd2])
  have hsU : s≤1 := (div_le_one hraw).mpr hdL
  have hbb : β/2≤s*β := by linarith only [mul_le_mul_of_nonneg_right hsL hβ.le]
  have hbb' : s*β≤2*β := by linarith only [mul_le_mul_of_nonneg_right hsU hβ.le,hβ.le]
  obtain ⟨hgap,hgap'⟩:=H ε (s*β) hεp hε₁ hbb hbb' ((mul_le_mul_of_nonneg_left hbb' hεp.le).trans hεB) hsmall htail
  have hInv : s⁻¹≤2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hs).mpr (by linarith only [hsL])
  have hInvSq : (s⁻¹)^2≤4 := by
    convert pow_le_pow_left₀ (inv_pos.mpr hs).le hInv 2 using 1 <;> norm_num
  refine ⟨hεp,?_⟩
  change 0≤robinEigenvalue (scaledCentered (thinPhysicalCentered k D ε hD hεp) s hs) β 1-
      robinEigenvalue (scaledCentered (thinPhysicalCentered k D ε hD hεp) s hs) β 0 ∧
    robinEigenvalue (scaledCentered (thinPhysicalCentered k D ε hD hεp) s hs) β 1-
      robinEigenvalue (scaledCentered (thinPhysicalCentered k D ε hD hεp) s hs) β 0≤A*Real.exp (-c/Real.sqrt ε)
  rw [robin_eigenvalue_scale _ _ hs (by omega) hβ.le 1,robin_eigenvalue_scale _ _ hs (by omega) hβ.le 0,←mul_sub]
  refine ⟨mul_nonneg (sq_nonneg _) hgap,?_⟩
  have hA:=mul_le_mul hInvSq hgap' hgap (by norm_num : (0:ℝ)≤4)
  refine hA.trans ?_
  rw [hEq]
  dsimp [A]
  have hexp:=Real.exp_pos (-c/Real.sqrt ε)
  nlinarith only [hexp]
#print axioms thin_scaled_gap_actual
end RobinFull
