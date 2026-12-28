import ASEPActualVerticalTranslationTelescope
import ASEPActualConveyorEnergy
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

theorem actualVCloudShiftBound (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n) :
    ‖f (tyCloud B)-f B‖^2≤(n:ℝ)*(∑ p∈B,‖vDiff f B p‖^2) := by
  rw [←actualVCloudTelescope]
  have hh:=norm_sum_le B (vDiff f B)
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq B (fun _=>(1:ℝ)) (fun p=>‖vDiff f B p‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hc] at hcs
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr hh).trans hcs

abbrev InitialVMove := Finset Site×Site
abbrev ActiveVMove := Site×Finset Site

def initialVMoves (n:ℕ) : Set InitialVMove := {p|p.1.card=n ∧ p.2∈p.1}
def activeVMoves (n:ℕ) : Set ActiveVMove := {p|p.2.card=n ∧ p.1∈p.2 ∧ ty p.1∉p.2}

def toActiveVMove (n:ℕ) (p:initialVMoves n) : activeVMoves n :=
  ⟨(p.1.2,vCloudCut p.1.2 p.1.1),⟨(vCloudCut_card _ _).trans p.2.1,(vCloudCut_active _ _).mpr p.2.2,vCloudCut_missing _ _⟩⟩

def fromActiveVMove (n:ℕ) (p:activeVMoves n) : initialVMoves n := by
  let B:=vCloudUndo p.1.1 p.1.2
  have hcut:vCloudCut p.1.1 B=p.1.2:=vCloudCut_undo _ _ p.2.2.2
  have hc:=vCloudCut_card p.1.1 B;rw [hcut] at hc
  have hm:p.1.1∈vCloudCut p.1.1 B:=by rw [hcut];exact p.2.2.1
  exact ⟨(B,p.1.1),⟨hc.symm.trans p.2.1,(vCloudCut_active _ _).mp hm⟩⟩

def actualVEdgeEquiv (n:ℕ) : initialVMoves n≃activeVMoves n where
  toFun:=toActiveVMove n
  invFun:=fromActiveVMove n
  left_inv:=by intro p;apply Subtype.ext;exact Prod.ext (vCloudUndo_cut _ _) rfl
  right_inv:=by intro p;apply Subtype.ext;exact Prod.ext rfl (vCloudCut_undo _ _ p.2.2.2)

def vCutEnergy (n:ℕ) (f:Finset Site→ℂ) (p:InitialVMove) : ℝ≥0∞ :=
  if p.1.card=n ∧ p.2∈p.1 then ENNReal.ofReal (‖vDiff f p.1 p.2‖^2) else 0

def vActiveEnergy (n:ℕ) (f:Finset Site→ℂ) (p:ActiveVMove) : ℝ≥0∞ :=
  if p.2.card=n ∧ p.1∈p.2 ∧ ty p.1∉p.2 then ENNReal.ofReal (‖f (swapSet p.1 (ty p.1) p.2)-f p.2‖^2) else 0

theorem actualVEdgeEnergy (n:ℕ) (f:Finset Site→ℂ) : (∑' p,vCutEnergy n f p)=∑' p,vActiveEnergy n f p := by
  classical
  have hS:Function.support (vCutEnergy n f)⊆initialVMoves n:=by
    intro p hp;by_contra hh
    have hh':¬(p.1.card=n ∧ p.2∈p.1):=hh
    exact hp (by rw [vCutEnergy,if_neg hh'])
  have hT:Function.support (vActiveEnergy n f)⊆activeVMoves n:=by
    intro p hp;by_contra hh
    have hh':¬(p.2.card=n ∧ p.1∈p.2 ∧ ty p.1∉p.2):=hh
    exact hp (by rw [vActiveEnergy,if_neg hh'])
  rw [←tsum_subtype_eq_of_support_subset hS,←tsum_subtype_eq_of_support_subset hT]
  trans (∑' p:initialVMoves n,vActiveEnergy n f (actualVEdgeEquiv n p).1)
  · apply tsum_congr;intro p
    have h₁:p.1.1.card=n ∧ p.1.2∈p.1.1:=p.2
    have h₂:(actualVEdgeEquiv n p).1.2.card=n ∧ (actualVEdgeEquiv n p).1.1∈(actualVEdgeEquiv n p).1.2 ∧ ty (actualVEdgeEquiv n p).1.1∉(actualVEdgeEquiv n p).1.2:=(actualVEdgeEquiv n p).2
    rw [vCutEnergy,if_pos h₁,vActiveEnergy,if_pos h₂]
    change ENNReal.ofReal (‖vDiff f p.1.1 p.1.2‖^2)=ENNReal.ofReal (‖f (swapSet p.1.2 (ty p.1.2) (vCloudCut p.1.2 p.1.1))-f (vCloudCut p.1.2 p.1.1)‖^2)
    rw [vDiff,vCloudCut_step]
  · exact Equiv.tsum_eq (actualVEdgeEquiv n) (fun p=>vActiveEnergy n f p.1)

def vShiftMass (n:ℕ) (f:Finset Site→ℂ) : ℝ≥0∞ := ∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖f (tyCloud B)-f B‖^2) else 0

theorem vActive_le_global (n:ℕ) (f:Finset Site→ℂ) : (∑' p,vActiveEnergy n f p)≤complexExchangeEnergy n f := by
  classical
  let F:=fun p:ActiveVMove=>((p.1,ty p.1),p.2)
  have hF:Function.Injective F:=by intro p q h;exact Prod.ext (congrArg (fun e:(Site×Site)×Finset Site=>e.1.1) h) (congrArg (fun e:(Site×Site)×Finset Site=>e.2) h)
  unfold complexExchangeEnergy
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hF _)
  apply ENNReal.tsum_le_tsum;intro p
  unfold vActiveEnergy
  by_cases hp:p.2.card=n ∧ p.1∈p.2 ∧ ty p.1∉p.2
  · rw [if_pos hp]
    have hn:neighbor p.1 (ty p.1):=by simp [neighbor,ty]
    change ENNReal.ofReal (‖f (swapSet p.1 (ty p.1) p.2)-f p.2‖^2) ≤ (if neighbor p.1 (ty p.1) ∧ p.2.card=n then ENNReal.ofReal (‖f p.2-f (swapSet p.1 (ty p.1) p.2)‖^2) else 0)
    rw [if_pos ⟨hn,hp.1⟩,norm_sub_rev]
  · rw [if_neg hp];exact zero_le _

theorem actualVerticalTranslationEnergy (n:ℕ) (f:Finset Site→ℂ) : vShiftMass n f≤(n:ℝ≥0∞)*complexExchangeEnergy n f := by
  classical
  apply le_trans _ (mul_le_mul_left' (vActive_le_global n f) _)
  unfold vShiftMass
  rw [←actualVEdgeEnergy,ENNReal.tsum_prod (f:=fun (B:Finset Site) (p:Site)=>vCutEnergy n f (B,p)),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro B
  by_cases hc:B.card=n
  · rw [if_pos hc]
    have h:=ENNReal.ofReal_le_ofReal (actualVCloudShiftBound n f B hc)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at h
    apply h.trans;gcongr
    rw [tsum_eq_sum (s:=B) (fun p hp=>by simp [vCutEnergy,hc,hp])]
    exact Finset.sum_le_sum fun p hp=>by simp [vCutEnergy,hc,hp]
  · rw [if_neg hc];exact zero_le _

#print axioms actualVEdgeEnergy
#print axioms actualVerticalTranslationEnergy
end
end ASEPTwoPin
