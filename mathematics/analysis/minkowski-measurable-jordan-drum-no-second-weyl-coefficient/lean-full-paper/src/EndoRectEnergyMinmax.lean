import EndoPhysicalSpectrumIndex
import EndoModeJet
import EndoRectRellichTrace
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000

def endoH1Grad (a b : ℝ) : endoRectH1 a b→L[ℝ] EndoRectGrad a b :=
  (endoRectGradMap a b).comp (endoRectH1 a b).subtypeL

theorem endo_grad_norm (a b : ℝ) (u : endoRectH1 a b) :
    ‖endoH1Grad a b u‖^2 = ‖endoRectDxMap a b u.val‖^2+‖endoRectDyMap a b u.val‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (endoRectDxMap a b u.val),
    ←real_inner_self_eq_norm_sq (endoRectDyMap a b u.val)]
  rfl

def EndoModeBC {a b : ℝ} (s t : Bool) (u : endoRectH1 a b) : Prop :=
    (s=true→EndoDirX u) ∧ (t=true→EndoDirY u)

theorem endoModeBC_smul {a b : ℝ} {s t : Bool} {u : endoRectH1 a b} (c : ℝ)
    (hu : EndoModeBC s t u) : EndoModeBC s t (c • u) := by
  constructor
  · intro H
    obtain ⟨h1,h2⟩ := hu.1 H
    constructor <;> change endoLpRestrict _ (endoRectTraceMap a b (c • u.val))=0 <;>
      rw [map_smul,map_smul]
    · rw [h1,smul_zero]
    · rw [h2,smul_zero]
  · intro H
    obtain ⟨h1,h2⟩ := hu.2 H
    constructor <;> change endoLpRestrict _ (endoRectTraceMap a b (c • u.val))=0 <;>
      rw [map_smul,map_smul]
    · rw [h1,smul_zero]
    · rw [h2,smul_zero]

theorem endoModeBC_add {a b : ℝ} {s t : Bool} {u v : endoRectH1 a b}
    (hu : EndoModeBC s t u) (hv : EndoModeBC s t v) : EndoModeBC s t (u+v) := by
  constructor
  · intro H
    obtain ⟨h1,h2⟩ := hu.1 H
    obtain ⟨h3,h4⟩ := hv.1 H
    constructor <;> change endoLpRestrict _ (endoRectTraceMap a b (u.val+v.val))=0 <;>
      rw [map_add,map_add]
    · rw [h1,h3,zero_add]
    · rw [h2,h4,zero_add]
  · intro H
    obtain ⟨h1,h2⟩ := hu.2 H
    obtain ⟨h3,h4⟩ := hv.2 H
    constructor <;> change endoLpRestrict _ (endoRectTraceMap a b (u.val+v.val))=0 <;>
      rw [map_add,map_add]
    · rw [h1,h3,zero_add]
    · rw [h2,h4,zero_add]

theorem endoModeBC_zero (a b : ℝ) (s t : Bool) : EndoModeBC s t (0 : endoRectH1 a b) := by
  constructor <;> intro H <;> constructor <;> change endoLpRestrict _ (endoRectTraceMap a b 0)=0 <;> simp

def endoBCSubmodule (a b : ℝ) (s t : Bool) : Submodule ℝ (endoRectH1 a b) where
  carrier := {u|EndoModeBC s t u}
  zero_mem' := endoModeBC_zero a b s t
  add_mem' := endoModeBC_add
  smul_mem' := fun c x h => endoModeBC_smul c h

theorem endoModeBC_sum {a b : ℝ} {s t : Bool} {ι : Type*} (z : ι→endoRectH1 a b) (S : Finset ι)
    (hz : ∀ i∈S,EndoModeBC s t (z i)) : EndoModeBC s t (∑ i∈S,z i) :=
  (endoBCSubmodule a b s t).sum_mem hz

theorem endo_modeJet_BC {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (k : ℕ×ℕ) :
    EndoModeBC s t (endoModeJet a b s t k) := by
  constructor
  · intro h;subst s; exact endo_modeJet_dirX ha t k
  · intro h;subst t; exact endo_modeJet_dirY hb s k

theorem endo_low_modes_obstruction {a b E : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : endoRectH1 a b) (hu : EndoModeBC s t u) (hm : endoH1Mass a b u≠0)
    (hzero : ∀ k∈endoModeFinset a b s t E, endoMassCoeff s t u k=0) :
    E*‖endoH1Mass a b u‖^2 < ‖endoH1Grad a b u‖^2 := by
  obtain ⟨hS,hE⟩ := endo_diagonal_energy ha hb s t u hu.1 hu.2
  have hM : Summable (fun k => (endoMassCoeff s t u k)^2) :=
    endo_mode_coeff_summable ha hb s t _
  have hP : (∑' k,(endoMassCoeff s t u k)^2)=‖endoH1Mass a b u‖^2 :=
    endo_mode_parseval ha hb s t _
  have hdiff : Summable (fun k => endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2-E*(endoMassCoeff s t u k)^2) :=
    hS.sub (hM.mul_left E)
  have hnon : ∀ k,0≤endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2-E*(endoMassCoeff s t u k)^2 := by
    intro k
    by_cases hk:k∈endoModeFinset a b s t E
    · rw [hzero k hk];simp
    · have H : E<endoModeEigenvalue a b s t k :=
        lt_of_not_ge (fun H=>(hk ((endo_modeFinset_mem ha hb s t k).mpr H)))
      nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (sq_nonneg (endoMassCoeff s t u k))]
  have ⟨k,hk⟩ : ∃ k,endoMassCoeff s t u k≠0 := by
    by_contra! H
    exact hm (endo_all_modes_unique ha hb s t _ H)
  have hx : E<endoModeEigenvalue a b s t k := lt_of_not_ge (fun H=>hk (hzero k ((endo_modeFinset_mem ha hb s t k).mpr H)))
  have hpos := mul_pos (sub_pos.mpr hx) (sq_pos_of_ne_zero hk)
  have hpositive : 0<endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2-E*(endoMassCoeff s t u k)^2 := by
    nlinarith only [hpos]
  have H := hdiff.tsum_pos hnon k hpositive
  rw [tsum_sub hS (hM.mul_left E),tsum_mul_left,hP,hE,←endo_grad_norm] at H
  exact sub_pos.mp H

#print axioms endo_modeJet_BC
#print axioms endo_low_modes_obstruction
end EndoConnected
