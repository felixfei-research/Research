import LLLProjectedGroundGap
open scoped BigOperators Topology
namespace LLLCharge
noncomputable section

def classOfMode (M : ℕ) (q : ℤ × ℤ) : ZMod M × ZMod M := (q.1,q.2)

def physicalDensityMode {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ)
    (q : ℤ × ℤ) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) : ℂ :=
  dGamma (spinMatrix (physicalWeylMode (M:=m+1) a q)) ψ x

theorem physicalDensityMode_norm {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ)
    (q : ℤ × ℤ) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :
    ‖physicalDensityMode a q ψ x‖ = ‖spinDensityMode (classOfMode (m+1) q) ψ x‖ := by
  have H : physicalDensityMode a q ψ x =
      midpointAliasPhase a q.1 q.2 * spinDensityMode (classOfMode (m+1) q) ψ x := by
    unfold physicalDensityMode spinDensityMode physicalWeylMode classOfMode dGamma
    simp_rw [residueWeyl_fin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : (x i).2=o.2 <;> simp [spinMatrix,h,mul_assoc]
  rw [H,norm_mul,midpointAliasPhase_norm,one_mul]

def classSigmaEquiv (M : ℕ) :
    (Σ c : ZMod M × ZMod M, physicalClass M c.1 c.2) ≃ ℤ × ℤ where
  toFun p := physicalClassIndex p.2
  invFun q := ⟨classOfMode M q,⟨⟨q.1,rfl⟩,⟨q.2,rfl⟩⟩⟩
  left_inv := by
    rintro ⟨⟨b,c⟩,⟨⟨j,hj⟩,⟨k,hk⟩⟩⟩
    change (j:ZMod M)=b at hj
    change (k:ZMod M)=c at hk
    subst b
    subst c
    rfl
  right_inv q := rfl

set_option maxHeartbeats 1000000 in
theorem actual_unfolded_nonscalar_point_form {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0<a) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :
    coulombPointEnergy a ψ x =
      (∑' q : ℤ × ℤ, if classOfMode (m+1) q = 0 then 0 else
        coulombWeight (physicalRadius a q)*‖physicalDensityMode a q ψ x‖^2) /
      (4*Real.pi*((m:ℝ)+1)) := by
  classical
  let M := m+1
  let D := fun b : ZMod M × ZMod M => if b=0 then 0 else ‖spinDensityMode b ψ x‖^2
  let g := fun q : ℤ × ℤ => coulombWeight (physicalRadius a q)*D (classOfMode M q)
  have hg (q : ℤ × ℤ) : g q = if classOfMode M q=0 then 0 else
      coulombWeight (physicalRadius a q)*‖physicalDensityMode a q ψ x‖^2 := by
    unfold g D
    rw [physicalDensityMode_norm]
    change _ = if classOfMode M q=0 then 0 else
      coulombWeight (physicalRadius a q)*‖spinDensityMode (classOfMode M q) ψ x‖^2
    split <;> simp_all
  have HS0 : (∑' q : ℤ × ℤ, if classOfMode (m+1) q = 0 then 0 else
        coulombWeight (physicalRadius a q)*‖physicalDensityMode a q ψ x‖^2) = ∑' q, g q :=
    tsum_congr (fun q => (hg q).symm)
  rw [HS0]
  unfold coulombPointEnergy
  congr 1
  let E := classSigmaEquiv M
  let C := ∑ b : ZMod M × ZMod M, D b
  have hD (b) : 0≤D b := by unfold D; split <;> positivity
  have hu (q : ℤ × ℤ) : 0≤coulombWeight (physicalRadius a q) := by
    unfold coulombWeight physicalRadius
    positivity
  have HS : Summable g := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (hu q) (hD _)) (fun q => ?_)
      ((coulomb_lattice_summability ha).mul_right C)
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun b _ => hD b) (Finset.mem_univ _)) (hu q)
  have H0 (b : ZMod M × ZMod M) (p : physicalClass M b.1 b.2) :
      g (E ⟨b,p⟩) = coulombWeight (physicalRadius a (physicalClassIndex p))*D b := by
    unfold g
    change _ * D (classOfMode M (physicalClassIndex p)) = _
    have hp : classOfMode M (physicalClassIndex p) = b := by
      change (((p.1.val:ℤ):ZMod M),((p.2.val:ℤ):ZMod M)) = b
      exact Prod.ext p.1.property p.2.property
    rw [hp]
    rfl
  have HS' : Summable (g ∘ E) := E.summable_iff.mpr HS
  calc
    _ = ∑ b : ZMod M × ZMod M, ∑' p : physicalClass M b.1 b.2, g (E ⟨b,p⟩) := by
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [H0,tsum_mul_right]
      by_cases hb : b=0 <;> simp [D,hb,classCoulombWeight,M]
    _ = ∑' b : ZMod M × ZMod M, ∑' p : physicalClass M b.1 b.2, g (E ⟨b,p⟩) := (tsum_fintype _).symm
    _ = ∑' z, g (E z) := by
      symm
      apply HS'.tsum_sigma'
      intro b
      simp only [Function.comp_apply,H0]
      apply Summable.mul_right
      exact (coulomb_lattice_summability ha).comp_injective (fun p q H =>
        Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H)))
    _ = _ := E.tsum_eq g

#print axioms actual_unfolded_nonscalar_point_form
end
end LLLCharge

namespace LLLCharge
noncomputable section

def classicalPairSelfCoefficient (a : ℝ) (m : ℕ) : ℝ :=
  (∑' q : ℤ × ℤ, if q=0 then 0 else coulombWeight (physicalRadius a q))/
    (4*Real.pi*((m:ℝ)+1))

def physicalScalarCoefficient (a : ℝ) (m : ℕ) : ℝ :=
  (∑' q : ℤ × ℤ, if q≠0 ∧ classOfMode (m+1) q=0 then
    coulombWeight (physicalRadius a q) else 0)/(4*Real.pi*((m:ℝ)+1))

def physicalPairFourierPoint {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ)
    (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) : ℝ :=
  (∑' q : ℤ × ℤ, if q=0 then 0 else coulombWeight (physicalRadius a q)*
    (‖physicalDensityMode a q ψ x‖^2-(Fintype.card I:ℝ)*‖ψ x‖^2)) /
    (4*Real.pi*((m:ℝ)+1))

theorem physicalScalarCoefficient_nonneg (a : ℝ) (m : ℕ) :
    0≤physicalScalarCoefficient a m := by
  unfold physicalScalarCoefficient
  apply div_nonneg _ (by positivity)
  apply tsum_nonneg
  intro q
  unfold coulombWeight physicalRadius
  split <;> positivity

theorem actual_scalar_mode_norm {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ)
    (q : ℤ × ℤ) (h : classOfMode (m+1) q=0)
    (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :
    ‖physicalDensityMode a q ψ x‖ = (Fintype.card I:ℝ)*‖ψ x‖ := by
  rw [physicalDensityMode_norm,h,spinDensityMode_zero,norm_mul,Complex.norm_natCast]

set_option maxHeartbeats 1000000 in
theorem actual_physical_pair_decomposition_point {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0<a) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :
    physicalPairFourierPoint a ψ x = coulombPointEnergy a ψ x +
      physicalScalarCoefficient a m * (Fintype.card I:ℝ)^2 * ‖ψ x‖^2 -
        classicalPairSelfCoefficient a m * (Fintype.card I:ℝ) * ‖ψ x‖^2 := by
  classical
  let w := fun q : ℤ × ℤ => coulombWeight (physicalRadius a q)
  let A := fun q => if classOfMode (m+1) q=0 then 0 else w q*‖physicalDensityMode a q ψ x‖^2
  let B := fun q => if q≠0 ∧ classOfMode (m+1) q=0 then w q else 0
  let D := fun q => if q=0 then 0 else w q
  let N : ℝ := Fintype.card I
  let p := ‖ψ x‖^2
  have hw : Summable w := coulomb_lattice_summability ha
  have hw0 (q) : 0≤w q := by dsimp [w,coulombWeight,physicalRadius]; positivity
  have HB : Summable B := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hw
    · unfold B; split <;> first | exact le_rfl | exact hw0 q
    · unfold B; split <;> first | exact le_rfl | exact hw0 q
  have HD : Summable D := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hw
    · unfold D; split <;> first | exact le_rfl | exact hw0 q
    · unfold D; split <;> first | exact le_rfl | exact hw0 q
  let R := ∑ b : Fin (m+1) × Fin (m+1), ‖spinDensityMode b ψ x‖^2
  have HA : Summable A := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hw.mul_right R)
    · unfold A
      split
      · exact le_rfl
      · exact mul_nonneg (hw0 q) (sq_nonneg _)
    · unfold A
      split
      · exact mul_nonneg (hw0 q) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · rw [physicalDensityMode_norm]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b : ZMod (m+1) × ZMod (m+1) => ‖spinDensityMode b ψ x‖^2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ (classOfMode (m+1) q))) (hw0 q)
  have H (q : ℤ × ℤ) :
      (if q=0 then 0 else w q*(‖physicalDensityMode a q ψ x‖^2-N*p)) =
        A q + B q*(N^2*p) - D q*(N*p) := by
    by_cases hq : q=0
    · subst q
      simp [A,B,D,classOfMode]
    · by_cases h : classOfMode (m+1) q=0
      · simp only [hq,h,ne_eq,not_false_eq_true,and_self,if_true,if_false,A,B,D]
        rw [actual_scalar_mode_norm a q h]
        unfold N p
        ring
      · simp [hq,h,A,B,D]
        ring
  unfold physicalPairFourierPoint physicalScalarCoefficient classicalPairSelfCoefficient
  rw [actual_unfolded_nonscalar_point_form ha]
  change (∑' q, if q=0 then 0 else w q*(‖physicalDensityMode a q ψ x‖^2-N*p)) /
      (4*Real.pi*((m:ℝ)+1)) = (∑' q, A q)/(4*Real.pi*((m:ℝ)+1)) +
      ((∑' q, B q)/(4*Real.pi*((m:ℝ)+1)))*N^2*p -
      ((∑' q, D q)/(4*Real.pi*((m:ℝ)+1)))*N*p
  simp_rw [H]
  rw [(HA.add (HB.mul_right (N^2*p))).tsum_sub (HD.mul_right (N*p)),
    HA.tsum_add (HB.mul_right (N^2*p)),tsum_mul_right,tsum_mul_right]
  ring

#print axioms actual_physical_pair_decomposition_point
end
end LLLCharge

namespace LLLCharge
noncomputable section

def physicalPairFourierEnergy {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ)
    (ψ : (I → spinOrb m) → ℂ) :=
  ∑ x, physicalPairFourierPoint a ψ x

theorem actual_physical_pair_decomposition {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0<a) (ψ : (I → spinOrb m) → ℂ) (hn : (∑ x,‖ψ x‖^2)=1) :
    physicalPairFourierEnergy a ψ = coulombSpinEnergy a ψ +
      physicalScalarCoefficient a m*(Fintype.card I:ℝ)^2 -
        classicalPairSelfCoefficient a m*(Fintype.card I:ℝ) := by
  unfold physicalPairFourierEnergy coulombSpinEnergy
  simp_rw [actual_physical_pair_decomposition_point ha,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,hn,mul_one]

def physicalPairEnergyValues (m N : ℕ) (a : ℝ) : Set ℝ :=
  { e | ∃ ψ : (Fin N → spinOrb m) → ℂ,
    Antisymmetric ψ ∧ (∑ x, ‖ψ x‖^2)=1 ∧ e=physicalPairFourierEnergy a ψ }

def physicalPairGroundEnergy (m N : ℕ) (a : ℝ) : ℝ :=
  sInf (physicalPairEnergyValues m N a)

theorem physicalPairGroundEnergy_eq {m N : ℕ} {a : ℝ} (ha : 0<a) (hN : N≤(m+1)*2) :
    physicalPairGroundEnergy m N a = projectedGroundEnergy m N a
      (physicalScalarCoefficient a m) (classicalPairSelfCoefficient a m) := by
  classical
  let S := formEnergyValues m N a
  let T := physicalPairEnergyValues m N a
  let d := physicalScalarCoefficient a m*(N:ℝ)^2-classicalPairSelfCoefficient a m*(N:ℝ)
  obtain ⟨ψ,hψ,hn⟩ := finite_slater_exists m N hN
  have hSn : S.Nonempty := ⟨coulombSpinEnergy a ψ,ψ,hψ,hn,rfl⟩
  have hTn : T.Nonempty := ⟨physicalPairFourierEnergy a ψ,ψ,hψ,hn,rfl⟩
  have hSb : BddBelow S := ⟨0, by rintro x ⟨φ,_,_,rfl⟩; exact coulombSpinEnergy_nonnegative a φ⟩
  have hfold (φ : (Fin N → spinOrb m) → ℂ) (hφ : (∑ x,‖φ x‖^2)=1) :
      physicalPairFourierEnergy a φ = coulombSpinEnergy a φ+d := by
    rw [actual_physical_pair_decomposition ha φ hφ,Fintype.card_fin]
    unfold d
    ring
  have hTb : BddBelow T := by
    refine ⟨d,?_⟩
    rintro x ⟨φ,_,hφ,rfl⟩
    rw [hfold φ hφ]
    linarith [coulombSpinEnergy_nonnegative a φ]
  have E : sInf T = sInf S+d := by
    apply le_antisymm
    · have H : sInf T-d ≤ sInf S := by
        apply le_csInf hSn
        rintro x ⟨φ,hφ,hφ',rfl⟩
        have hlt := csInf_le hTb (show physicalPairFourierEnergy a φ ∈ T from ⟨φ,hφ,hφ',rfl⟩)
        rw [hfold φ hφ'] at hlt
        linarith
      linarith
    · apply le_csInf hTn
      rintro x ⟨φ,hφ,hφ',rfl⟩
      rw [hfold φ hφ']
      exact add_le_add_right (csInf_le hSb ⟨φ,hφ,hφ',rfl⟩) _
  change sInf T = sInf S + _ - _
  rw [E]
  unfold d
  ring

theorem actual_explicit_projected_pair_ground_gap :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ a L : ℝ,
      0<a → a≤1 → 1≤L → ((m+1:ℕ):ℝ)*a=L → ((m+1:ℕ):ℝ)*a^2=2*Real.pi →
      c≤physicalPairGroundEnergy m (m+2) a + physicalPairGroundEnergy m m a -
        2*physicalPairGroundEnergy m (m+1) a := by
  obtain ⟨c,hc,H⟩ := actual_projected_LLL_ground_gap
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with m H
  intro a L ha ha' hL hg harea
  rw [physicalPairGroundEnergy_eq ha (show m+2≤(m+1)*2 by omega),
    physicalPairGroundEnergy_eq ha (show m≤(m+1)*2 by omega),
    physicalPairGroundEnergy_eq ha (show m+1≤(m+1)*2 by omega)]
  exact H a L _ _ ha ha' hL hg harea (physicalScalarCoefficient_nonneg a m)

#print axioms actual_physical_pair_decomposition
#print axioms actual_explicit_projected_pair_ground_gap
end
end LLLCharge
