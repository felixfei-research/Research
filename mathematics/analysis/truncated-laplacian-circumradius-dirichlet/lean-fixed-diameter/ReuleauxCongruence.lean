import ReuleauxDomain
namespace TruncatedCircumradius
open Set Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem equilateral_orthonormal_frame (h₂ : Module.finrank ℝ V=2)
    {a b c : V} {D : ℝ} (hD : 0<D) (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D) :
    ∃ B : OrthonormalBasis (Fin 2) ℝ V,
      b-a=D • B 0 ∧ c-a=(D/2) • (B 0+Real.sqrt 3 • B 1) := by
  let p := D⁻¹ • (b-a)
  let q := D⁻¹ • (c-a)
  have hp : ‖p‖=1 := by simp [p,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hab,hD.ne']
  have hq : ‖q‖=1 := by simp [q,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hac,hD.ne']
  have HP : ‖p-q‖=1 := by
    rw [show p-q=D⁻¹ • (b-c) by dsimp [p,q]; rw [← smul_sub]; congr 1; abel]
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hD,hbc,hD.ne']
  have hpq : @inner ℝ V _ p q=1/2 := by
    have H := norm_sub_sq_real p q
    rw [HP,hp,hq] at H
    linarith
  have hqp : @inner ℝ V _ q p=1/2 := (real_inner_comm _ _).trans hpq
  have hpp : @inner ℝ V _ p p=1 := by simp [real_inner_self_eq_norm_sq,hp]
  have hqq : @inner ℝ V _ q q=1 := by simp [real_inner_self_eq_norm_sq,hq]
  let s := Real.sqrt 3
  have hs : 0<s := by dsimp [s]; positivity
  have hs2 : s^2=3 := Real.sq_sqrt (by norm_num)
  let r := s⁻¹ • ((2:ℝ) • q-p)
  have hpr : @inner ℝ V _ p r=0 := by
    change @inner ℝ V _ p (s⁻¹ • ((2:ℝ) • q-p)) = 0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,hpq,hpp]
    ring
  have hrp : @inner ℝ V _ r p=0 := (real_inner_comm _ _).trans hpr
  have hrr : @inner ℝ V _ r r=1 := by
    change @inner ℝ V _ (s⁻¹ • ((2:ℝ) • q-p)) (s⁻¹ • ((2:ℝ) • q-p))=1
    simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right, hpp,hqq,hpq,hqp]
    field_simp [hs.ne']
    nlinarith
  let v : Fin 2 → V := ![p,r]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,hpp,hpr,hrp,hrr]
  let B' := basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent (by simp [h₂])
  have hB' : ⇑B'=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let B := B'.toOrthonormalBasis (hB'.symm ▸ hv)
  have hB : ⇑B=v := (Module.Basis.coe_toOrthonormalBasis _ _).trans hB'
  have hb0 : B 0=p := by rw [show B 0=v 0 from congrFun hB 0]; rfl
  have hb1 : B 1=r := by rw [show B 1=v 1 from congrFun hB 1]; rfl
  refine ⟨B,?_,?_⟩
  · rw [hb0,show D • p=b-a by dsimp [p]; rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul]]
  · rw [hb0,hb1,show s • r=(2:ℝ) • q-p by dsimp [r]; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]]
    rw [show p+((2:ℝ) • q-p)=(2:ℝ) • q by abel,smul_smul,show D/2*2=D by ring]
    dsimp [q]
    rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul]

theorem equilateral_affine_isometry (h₂ : Module.finrank ℝ V=2)
    {a b c a' b' c' : V} {D : ℝ} (hD : 0<D)
    (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D)
    (hab' : ‖b'-a'‖=D) (hac' : ‖c'-a'‖=D) (hbc' : ‖b'-c'‖=D) :
    ∃ E : V ≃ᵃⁱ[ℝ] V, E a=a' ∧ E b=b' ∧ E c=c' := by
  obtain ⟨B,hB,hC⟩ := equilateral_orthonormal_frame h₂ hD hab hac hbc
  obtain ⟨B',hB',hC'⟩ := equilateral_orthonormal_frame h₂ hD hab' hac' hbc'
  let T := B.equiv B' (Equiv.refl (Fin 2))
  let E := ((AffineIsometryEquiv.vaddConst ℝ a).symm.trans T.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst ℝ a')
  have hE (x : V) : E x=T (x-a)+a' := rfl
  have hT (i : Fin 2) : T (B i)=B' i := by simp [T]
  refine ⟨E,?_,?_,?_⟩
  · rw [hE,sub_self,map_zero,zero_add]
  · rw [hE,hB,map_smul,hT,← hB',sub_add_cancel]
  · rw [hE,hC,map_smul,map_add,map_smul,hT,hT,← hC',sub_add_cancel]

theorem map_threeDisks {a b c a' b' c' : V} {D : ℝ} {E : V ≃ᵃⁱ[ℝ] V}
    (ha : E a=a') (hb : E b=b') (hc : E c=c') :
    E '' threeDisks a b c D = threeDisks a' b' c' D := by
  ext x
  rw [← E.toEquiv.apply_symm_apply x]
  constructor
  · rintro ⟨y,hy,H⟩
    have H' : y=E.symm x := E.injective H
    subst y
    refine ⟨?_,?_,?_⟩
    · change dist (E (E.symm x)) a' ≤ D
      rw [← ha,E.isometry.dist_eq]
      exact hy.1
    · change dist (E (E.symm x)) b' ≤ D
      rw [← hb,E.isometry.dist_eq]
      exact hy.2.1
    · change dist (E (E.symm x)) c' ≤ D
      rw [← hc,E.isometry.dist_eq]
      exact hy.2.2
  · intro H
    refine ⟨E.symm x,⟨?_,?_,?_⟩,rfl⟩
    · have HH : dist (E (E.symm x)) a' ≤ D := H.1
      rwa [← ha,E.isometry.dist_eq] at HH
    · have HH : dist (E (E.symm x)) b' ≤ D := H.2.1
      rwa [← hb,E.isometry.dist_eq] at HH
    · have HH : dist (E (E.symm x)) c' ≤ D := H.2.2
      rwa [← hc,E.isometry.dist_eq] at HH
end
end TruncatedCircumradius
