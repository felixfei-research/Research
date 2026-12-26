import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ScottKinetic
noncomputable section

open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology

abbrev Space (d:ℕ) := EuclideanSpace ℝ (Fin d)

variable {d:ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def corr (G:(Space d)→H) (v:(Space d)) : ℂ := ∫ x:(Space d),⟪G x,G (x+v)⟫_ℂ

theorem pair_inner_integrable {G J:(Space d)→H}(hg:Integrable G)(hj:Integrable J) :
    Integrable (fun p:(Space d)×(Space d)=>⟪G p.1,J p.2⟫_ℂ) (volume.prod volume) := by
  apply hg.op_fst_snd continuous_inner
    ⟨1,by intro a b; simpa using norm_inner_le_norm a b⟩ hj

theorem corr_pair_integrable {G:(Space d)→H}(hG:Integrable G) :
    Integrable (fun p:(Space d)×(Space d)=>⟪G p.2,G (p.2+p.1)⟫_ℂ) (volume.prod volume) := by
  simpa [Function.comp_def] using (measurePreserving_prod_add_swap (volume : Measure (Space d)) volume).integrable_comp_of_integrable
    (pair_inner_integrable hG hG)

theorem corr_integrable {G:(Space d)→H}(hG:Integrable G) : Integrable (corr G) := by
  have h := (corr_pair_integrable hG).integral_prod_left
  exact h

def l2Corr (G:(Space d)→H)(hG:MemLp G 2 volume)(v:(Space d)):ℂ :=
  ⟪hG.toLp G, (DomAddAct.mk v) +ᵥ hG.toLp G⟫_ℂ

theorem corr_eq_l2Corr (G:(Space d)→H)(hG:MemLp G 2 volume)(v:(Space d)) :
    corr G v=l2Corr G hG v := by
  unfold corr l2Corr
  rw [L2.inner_def]
  apply integral_congr_ae
  have h1:=hG.coeFn_toLp
  have h2:=DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk v) (hG.toLp G)
  have hm : MeasurePreserving (fun x:(Space d)=>v+x) volume volume :=
    measurePreserving_add_left volume v
  have h3 := hm.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h1,h2,h3] with x hx1 hx2 hx3
  simp only [Equiv.symm_apply_apply,vadd_eq_add] at hx2
  rw [hx1,hx2]
  simpa [add_comm] using congrArg (fun a=>⟪G x,a⟫_ℂ) hx3.symm

theorem corr_continuous (G:(Space d)→H)(hG:MemLp G 2 volume) : Continuous (corr G) := by
  rw [show corr G=l2Corr G hG by funext v;exact corr_eq_l2Corr G hG v]
  unfold l2Corr
  letI:Fact ((2:ℝ≥0∞)≠∞):=⟨by simp⟩
  letI:Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩
  apply continuous_const.inner
  exact DomAddAct.continuous_mk.vadd continuous_const

theorem corr_zero (G:(Space d)→H) :
    corr G 0 = (↑(∫ x:(Space d),‖G x‖^2):ℂ) := by
  calc
    corr G 0 = ∫ x:(Space d),(↑(‖G x‖^2):ℂ) := by
      unfold corr
      congr 1
      funext x
      rw [add_zero,inner_self_eq_norm_sq_to_K]
      norm_cast
    _ = _ := integral_ofReal

def canonicalPhase (k x:(Space d)):ℂ :=
  Complex.exp ((↑(-2*Real.pi*⟪x,k⟫_ℝ):ℂ)*I)

theorem canonicalPhase_norm (k x:(Space d)):‖canonicalPhase k x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem canonicalPhase_cont (k:(Space d)):Continuous (canonicalPhase k) := by
  unfold canonicalPhase
  fun_prop

theorem canonicalPhase_conj_add (k x v:(Space d)) :
    (starRingEnd ℂ) (canonicalPhase k x)*canonicalPhase k (x+v)=canonicalPhase k v := by
  unfold canonicalPhase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp [map_mul,Complex.conj_I,inner_add_left]
  push_cast
  rw [map_ofNat]
  ring

theorem canonicalFourier_eq (G:(Space d)→H)(k:(Space d)) :
    𝓕 G k=∫ x:(Space d),canonicalPhase k x • G x :=
  Real.fourierIntegral_eq' G k

theorem phase_density_integrable (G:(Space d)→H)(hG:Integrable G)(k:(Space d)):
    Integrable (fun x=>canonicalPhase k x • G x) := by
  apply Integrable.mono' hG.norm ((canonicalPhase_cont k).aestronglyMeasurable.smul hG.1)
  filter_upwards [] with x
  rw [norm_smul,canonicalPhase_norm,one_mul]

theorem inner_phase_shift (G:(Space d)→H)(k x v:(Space d)):
    canonicalPhase k v • ⟪G x,G (x+v)⟫_ℂ =
      ⟪canonicalPhase k x • G x, canonicalPhase k (x+v) • G (x+v)⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,smul_eq_mul,←mul_assoc,canonicalPhase_conj_add]

theorem phased_corr_pair_integrable (G:(Space d)→H)(hG:Integrable G)(k:(Space d)):
    Integrable (fun p:(Space d)×(Space d)=>canonicalPhase k p.1 • ⟪G p.2,G (p.2+p.1)⟫_ℂ)
      (volume.prod volume) := by
  simp_rw [inner_phase_shift G k]
  have h:=phase_density_integrable G hG k
  simpa [Function.comp_def] using (measurePreserving_prod_add_swap (volume : Measure (Space d)) volume).integrable_comp_of_integrable
    (pair_inner_integrable h h)

theorem inner_integral_left {f:(Space d)→H}(hf:Integrable f)(c:H) :
    (∫ x,⟪f x,c⟫_ℂ)=⟪∫ x,f x,c⟫_ℂ := by
  calc
    (∫ x,⟪f x,c⟫_ℂ) = ∫ x, (starRingEnd ℂ) ⟪c,f x⟫_ℂ := by
      congr 1
      funext x
      exact (inner_conj_symm (𝕜:=ℂ) _ _).symm
    _ = (starRingEnd ℂ) (∫ x,⟪c,f x⟫_ℂ) := integral_conj
    _ = _ := by rw [integral_inner hf c,inner_conj_symm]

/-- Actual Fourier transform of the physical Hilbert autocorrelation:
its value is the square of the Hilbert norm of the actual Fourier
transform. No Plancherel or inverse-transform identity is assumed. -/
theorem actual_corr_fourier (G:(Space d)→H)(hG:Integrable G)(k:(Space d)) :
    𝓕 (corr G) k = (↑‖𝓕 G k‖^2:ℂ) := by
  have hself : (↑‖𝓕 G k‖^2:ℂ)=⟪𝓕 G k,𝓕 G k⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Real.fourierIntegral_eq',hself]
  have h:=phase_density_integrable G hG k
  let Q : (Space d)→H:=fun x=>canonicalPhase k x • G x
  change (∫ v:(Space d),canonicalPhase k v • corr G v)=⟪𝓕 G k,𝓕 G k⟫_ℂ
  simp only [corr,←integral_smul]
  rw [integral_integral_swap (phased_corr_pair_integrable G hG k)]
  simp_rw [inner_phase_shift G k]
  change (∫ x:(Space d),∫ v:(Space d),⟪Q x,Q (x+v)⟫_ℂ)=_
  have hEq:(∫ x:(Space d),∫ v:(Space d),⟪Q x,Q (x+v)⟫_ℂ) =
      ∫ x:(Space d),⟪Q x,(∫ v:(Space d),Q v)⟫_ℂ := by
    congr 1
    funext x
    rw [integral_add_left_eq_self (f:=fun v=>⟪Q x,Q v⟫_ℂ)]
    exact integral_inner h _
  rw [hEq,inner_integral_left h,canonicalFourier_eq]

end
end ScottKinetic
#print axioms ScottKinetic.corr_integrable
#print axioms ScottKinetic.corr_continuous
#print axioms ScottKinetic.actual_corr_fourier
