import LiebActualPhysicalComplexMultiplier

/-! The literal normalized Harriman phase in every Cartesian
coordinate is a bounded C1 multiplier with an explicit globally
bounded gradient derived from the AC projected root marginal. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ}
local notation "E" => (Fin (n+1)→ℝ)

def actualHarrimanPhaseMultiplier (a : ℝ→ℝ) (m b : ℝ) (x : E) :=
  normalizedHarrimanPhase a m b (x 0)
def actualHarrimanPhaseMultiplierJet (a : ℝ→ℝ) (m b : ℝ) (j : Fin (n+1)) (x : E) : ℂ :=
  normalizedHarrimanPhase a m b (x 0)*Complex.I*
    ((2*Real.pi*b*((a (x 0))^2/m)*(if j=0 then 1 else 0):ℝ):ℂ)

theorem actual_normalized_Harriman_phase_derivative
    (a : ℝ→ℝ) (m b : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (t : ℝ) :
    HasDerivAt (normalizedHarrimanPhase a m b)
      (normalizedHarrimanPhase a m b t*Complex.I*((2*Real.pi*b*((a t)^2/m):ℝ):ℂ)) t := by
  have hC := actual_harriman_CDF_derivative a m ha hI t
  have h := (((hC.const_mul (2*Real.pi*b)).ofReal_comp).mul_const Complex.I).cexp
  have h' := h.const_smul ((Real.sqrt m)⁻¹:ℝ)
  convert h' using 1
  simp only [normalizedHarrimanPhase,harrimanPhase,Complex.real_smul]
  push_cast
  ring

theorem actual_Harriman_phase_cartesian_jet
    (a : ℝ→ℝ) (m b : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (j : Fin (n+1))
    (z : Fin n→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>actualHarrimanPhaseMultiplier a m b (j.insertNth s z))
      (actualHarrimanPhaseMultiplierJet a m b j (j.insertNth t z)) t := by
  have h2 : HasDerivAt (fun s : ℝ=>j.insertNth (α:=fun _=>ℝ) s z (0:Fin (n+1))) (if j=0 then (1:ℝ) else 0) t := by
    by_cases h : j=0
    · subst j
      simpa [Fin.insertNth_apply_same] using hasDerivAt_id t
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm h)
      rw [if_neg h]
      simp only [←hk,Fin.insertNth_apply_succAbove]
      exact hasDerivAt_const t (z k)
  have h := (actual_normalized_Harriman_phase_derivative a m b ha hI (j.insertNth (α:=fun _=>ℝ) t z (0:Fin (n+1)))).scomp (𝕜:=ℝ) (𝕜':=ℝ) t h2
  convert h using 1
  simp only [actualHarrimanPhaseMultiplierJet,Complex.real_smul]
  push_cast
  ring

theorem actual_Harriman_phase_cartesian_continuity
    (a : ℝ→ℝ) (m b : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) :
    Continuous (actualHarrimanPhaseMultiplier (n:=n) a m b) ∧
      ∀ j,Continuous (actualHarrimanPhaseMultiplierJet (n:=n) a m b j) := by
  have hB : Continuous (normalizedHarrimanPhase a m b) :=
    continuous_iff_continuousAt.mpr fun t=>(actual_normalized_Harriman_phase_derivative a m b ha hI t).continuousAt
  have hM : Continuous (actualHarrimanPhaseMultiplier (n:=n) a m b) := hB.comp (continuous_apply 0)
  refine ⟨hM,fun j=>?_⟩
  unfold actualHarrimanPhaseMultiplierJet
  have hRate : Continuous (fun x : E=> (2*Real.pi*b*((a (x 0))^2/m)*(if j=0 then 1 else 0):ℝ)) := by fun_prop
  exact (hM.mul continuous_const).mul (Complex.continuous_ofReal.comp hRate)

theorem actual_AC_Harriman_phase_bounds
    (a da : ℝ→ℝ) (m b : ℝ) (hm : 0<m) (ha : MemLp a 2) (hd : MemLp da 2)
    (hRep : HasACIntervalRepresentation a da) :
    ∃ K L : ℝ,0≤K ∧ 0≤L ∧ (∀ x : E,‖actualHarrimanPhaseMultiplier a m b x‖≤K) ∧
      (∀ j (x : E),‖actualHarrimanPhaseMultiplierJet a m b j x‖≤L) := by
  let K := (Real.sqrt m)⁻¹
  let M := (Real.sqrt (∫ t,(a t)^2)+Real.sqrt (∫ t,(da t)^2))
  let R := M^2/m
  have hM : 0≤M := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR : 0≤R := by positivity
  let L := K * |2*Real.pi*b| * R
  have hK : 0≤K := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨K,L,hK,by unfold L; positivity,fun x=>actual_normalized_harriman_phase_bound a m b (x 0) m hm le_rfl,?_⟩
  intro j x
  have hRate : (a (x 0))^2/m≤R := by
    apply div_le_div_of_nonneg_right _ hm.le
    simpa only [sq_abs,M] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (actual_AC_L2_marginal_sup a da ha hd hRep (x 0))
  have hBM := actual_normalized_harriman_phase_bound a m b (x 0) m hm le_rfl
  let c := 2*Real.pi*b
  change ‖normalizedHarrimanPhase a m b (x 0)*Complex.I*((c*((a (x 0))^2/m)*(if j=0 then 1 else 0):ℝ):ℂ)‖≤L
  by_cases hj : j=0
  · rw [if_pos hj,mul_one,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
    have h1 : ‖normalizedHarrimanPhase a m b (x 0)‖ * |c| ≤ K * |c| := mul_le_mul_of_nonneg_right hBM (abs_nonneg _)
    have he := mul_le_mul h1 hRate (div_nonneg (sq_nonneg _) hm.le) (mul_nonneg hK (abs_nonneg _))
    rw [←mul_assoc]
    exact he
  · rw [if_neg hj,mul_zero,Complex.ofReal_zero,mul_zero,norm_zero]
    unfold L
    positivity

#print axioms actual_normalized_Harriman_phase_derivative
#print axioms actual_Harriman_phase_cartesian_jet
#print axioms actual_Harriman_phase_cartesian_continuity
#print axioms actual_AC_Harriman_phase_bounds
end LiebFiniteSpinSewing

