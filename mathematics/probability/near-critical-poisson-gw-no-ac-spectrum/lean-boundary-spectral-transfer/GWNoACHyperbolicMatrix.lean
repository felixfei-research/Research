import GWHighEnergy
import GWNoACHyperbolicDilation
import GWNoACCavity

open MeasureTheory Function GWHighEnergy
noncomputable section
namespace GWNoAC

def cden (A : GWHighEnergy.M) (z : ℂ) : ℂ := (A.c:ℂ)*z+(A.d:ℂ)
def cnum (A : GWHighEnergy.M) (z : ℂ) : ℂ := (A.a:ℂ)*z+(A.b:ℂ)
def cmob (A : GWHighEnergy.M) (z : ℂ) : ℂ := cnum A z / cden A z

theorem cden_ne (A : GWHighEnergy.M) (hA : det A≠0) (z : Upper) : cden A z.val ≠ 0 := by
  intro h
  have hi : (cden A z.val).im=0 := by rw [h]; simp
  have hz : 0<z.val.im := z.property
  simp [cden,Complex.mul_im] at hi
  have hc : A.c=0 := hi.resolve_right hz.ne'
  have hd := congrArg Complex.re h
  simp [cden,hc] at hd
  exact hA (by simp [det,hc,hd])

theorem det_mul_mob (A B : GWHighEnergy.M) : det (GWHighEnergy.mul A B)=det A*det B := by
  simp [GWHighEnergy.det,GWHighEnergy.mul]; ring

theorem det_adjoint_mob (A : GWHighEnergy.M) : det (adj A)=det A := by
  simp [det,adj]; ring

theorem cmob_mul (A B : GWHighEnergy.M) (z : ℂ) (hb : cden B z≠0)
    (ha : cden A (cmob B z)≠0) :
    cden (GWHighEnergy.mul A B) z≠0 ∧
    cmob (GWHighEnergy.mul A B) z=cmob A (cmob B z) := by
  have he : cden (GWHighEnergy.mul A B) z = cden B z * cden A (cmob B z) := by
    simp only [cmob,cden,cnum,GWHighEnergy.mul]
    change (cden B z : ℂ) ≠ 0 at hb
    unfold cden at hb
    push_cast
    field_simp
    ring
  refine ⟨he ▸ mul_ne_zero hb ha,?_⟩
  have hd : cden (GWHighEnergy.mul A B) z≠0 := he ▸ mul_ne_zero hb ha
  simp only [cmob,cden,cnum] at hb ha hd ⊢
  dsimp [GWHighEnergy.mul] at hd ⊢
  push_cast at hd ⊢
  field_simp
  <;> ring

/-- A matrix represents the literal point action on the upper half-plane. -/
def Represents (T : Upper ≃ᵐ Upper) (A : GWHighEnergy.M) : Prop :=
  det A≠0 ∧ ∀ z : Upper,(T z).val=cmob A z.val

theorem represents_trans {T S : Upper ≃ᵐ Upper} {A B : GWHighEnergy.M}
    (hT : Represents T A) (hS : Represents S B) :
    Represents (T.trans S) (GWHighEnergy.mul B A) := by
  refine ⟨by rw [det_mul_mob]; exact mul_ne_zero hS.1 hT.1,?_⟩
  intro z
  change (S (T z)).val=_
  rw [hS.2,hT.2]
  exact (cmob_mul B A z.val (cden_ne A hT.1 z)
    (by rw [←hT.2]; exact cden_ne B hS.1 (T z))).2.symm

theorem represents_eq {T S : Upper ≃ᵐ Upper} {A : GWHighEnergy.M}
    (hT : Represents T A) (hS : Represents S A) : T=S := by
  ext z
  exact (hT.2 z).trans (hS.2 z).symm

theorem shift_rep (t : ℝ) : Represents (shiftU t) (upper t) := by
  refine ⟨by simp [det,upper],?_⟩
  intro z
  change z.val+(t:ℂ)=_
  simp [cmob,cnum,cden,upper]

def moebiusU (E : ℝ) : Upper ≃ᵐ Upper := (shiftU E).trans invU

theorem moebius_area (E : ℝ) : MeasurePreserving (moebiusU E) hyperbolicArea hyperbolicArea :=
  inv_area.comp (shift_area E)

theorem moebiusU_val (E : ℝ) (z : Upper) : (moebiusU E z).val = mobius E z.val := by
  change -(z.val+(E:ℂ))⁻¹=-((E:ℂ)+z.val)⁻¹
  rw [add_comm]

theorem moebius_rep (E : ℝ) : Represents (moebiusU E) (g E) := by
  refine ⟨by simp [det,g],?_⟩
  intro z
  rw [moebiusU_val]
  simp [mobius,cmob,cnum,cden,g,add_comm,div_eq_mul_inv]

theorem moebius_symm_rep (E : ℝ) : Represents (moebiusU E).symm (adj (g E)) := by
  refine ⟨by simp [det,adj,g],?_⟩
  intro z
  change -z.val⁻¹+((-E:ℝ):ℂ)=_
  simp [cmob,cnum,cden,adj,g,div_eq_mul_inv,add_mul,pow_two]
  have hz := upper_ne_zero z
  field_simp [hz]

theorem dilate_rep (k : ℝ) (hk : 0<k) : Represents (dilateU k hk) (diag k) := by
  refine ⟨by simpa [diag,det] using hk.ne',?_⟩
  intro z
  change (k:ℂ)*z.val=_
  simp [cmob,cnum,cden,diag]

theorem lower_rep (q : ℝ) : Represents (lowerU q) (lower (-q)) := by
  refine ⟨by simp [det,lower],?_⟩
  intro z
  change -(-z.val⁻¹+(q:ℂ))⁻¹=_
  have hz := upper_ne_zero z
  have hN : -z.val⁻¹+(q:ℂ)≠0 := upper_ne_zero (shiftU q (invU z))
  have hD := cden_ne (lower (-q)) (by simp [det,lower]) z
  unfold cden at hD
  unfold cmob cnum cden
  simp [lower] at hD ⊢
  field_simp [hz,hN,hD]
  <;> try ring
  rw [show -1+z.val*(q:ℂ)=-(1-z.val*(q:ℂ)) by ring,inv_neg,neg_neg]

#print axioms represents_trans
#print axioms lower_rep
end GWNoAC
