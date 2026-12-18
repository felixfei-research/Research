import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace SignedTFIM
open Filter
open scoped Topology

section Algebra
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem norm_pow_sub_pow_radius (X Y : A) (R : ℝ) (hR : 1 ≤ R)
    (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (n : ℕ) :
    ‖X^n-Y^n‖ ≤ (n:ℝ)*R^n*‖X-Y‖ := by
  have hR0 : 0 ≤ R := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : X^(n+1)-Y^(n+1)=X^n*(X-Y)+(X^n-Y^n)*Y := by
      rw [pow_succ,pow_succ]; noncomm_ring
    rw [hdecomp]
    apply (norm_add_le _ _).trans
    have hbound : ‖X^n*(X-Y)‖ ≤ R^n*‖X-Y‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _))
    have hbound' : ‖(X^n-Y^n)*Y‖ ≤ ((n:ℝ)*R^n*‖X-Y‖)*R :=
      (norm_mul_le _ _).trans (mul_le_mul ih hY (norm_nonneg _) (by positivity))
    apply (add_le_add hbound hbound').trans
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg (pow_nonneg hR0 n) (norm_nonneg (X-Y)))]

theorem norm_near_unit_of_slope_bound (F : ℝ → A) (hF : F 0=1) (t C : ℝ) (ht : 0 < t)
    (h : ‖t⁻¹ • (F t-F 0)‖ ≤ C) : ‖F t‖ ≤ 1+t*C := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul] at h
  have h' := (div_le_iff₀ ht).mp h
  rw [hF] at h'
  rw [show F t = F 0+(F t-F 0) by abel]
  have hn := norm_add_le (F 0) (F t-F 0)
  rw [hF,norm_one] at hn
  rw [mul_comm]
  simpa only [hF] using hn.trans (add_le_add_left h' 1)

noncomputable def trotterδ (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem trotterδ_pos (n : ℕ) : 0 < trotterδ n := by unfold trotterδ; positivity

theorem trotterδ_to_zero_right :
    Tendsto trotterδ atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_inf.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  exact tendsto_principal.mpr (Eventually.of_forall trotterδ_pos)

theorem norm_pow_trotter_radius (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    (1+C*trotterδ n)^(n+1) ≤ Real.exp C := by
  have h := Real.add_one_le_exp (C*trotterδ n)
  have hr : 0 ≤ 1+C*trotterδ n := add_nonneg zero_le_one (mul_nonneg hC (trotterδ_pos n).le)
  calc
    _ ≤ (Real.exp (C*trotterδ n))^(n+1) := pow_le_pow_left₀ hr (by linarith) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold trotterδ
      push_cast
      field_simp

theorem powers_of_same_tangent (F G : ℝ → A) (hF : F 0=1) (hG : G 0=1)
    (D : A) (hdF : HasDerivAt F D 0) (hdG : HasDerivAt G D 0) :
    Tendsto (fun n : ℕ => ‖(F (trotterδ n))^(n+1)-(G (trotterδ n))^(n+1)‖) atTop (𝓝 0) := by
  let C := ‖D‖+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfs := hdF.tendsto_slope_zero_right
  have hgs := hdG.tendsto_slope_zero_right
  have hfs' := hfs.comp trotterδ_to_zero_right
  have hgs' := hgs.comp trotterδ_to_zero_right
  have hbF := hfs'.norm.eventually_lt tendsto_const_nhds (show ‖D‖ < C by dsimp [C]; linarith)
  have hbG := hgs'.norm.eventually_lt tendsto_const_nhds (show ‖D‖ < C by dsimp [C]; linarith)
  have hsmall : Tendsto (fun n : ℕ => ((n:ℝ)+1)*‖F (trotterδ n)-G (trotterδ n)‖) atTop (𝓝 0) := by
    have h := (hfs'.sub hgs').norm
    rw [sub_self,norm_zero] at h
    convert h using 1
    funext n
    simp only [Function.comp_apply,zero_add,hF,hG,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (trotterδ_pos n))]
    unfold trotterδ
    rw [one_div,inv_inv]
  have hlarge := hsmall.const_mul (Real.exp C)
  rw [mul_zero] at hlarge
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlarge
  filter_upwards [hbF,hbG] with n Hf Hg
  have hf : ‖F (trotterδ n)‖ ≤ 1+C*trotterδ n := by
    rw [mul_comm C]
    apply norm_near_unit_of_slope_bound F hF _ C (trotterδ_pos n)
    simpa using Hf.le
  have hg : ‖G (trotterδ n)‖ ≤ 1+C*trotterδ n := by
    rw [mul_comm C]
    apply norm_near_unit_of_slope_bound G hG _ C (trotterδ_pos n)
    simpa using Hg.le
  have hR : 1 ≤ 1+C*trotterδ n :=
    le_add_of_nonneg_right (mul_nonneg hC (trotterδ_pos n).le)
  apply (norm_pow_sub_pow_radius _ _ _ hR hf hg (n+1)).trans
  calc
    _ ≤ ((n+1:ℕ):ℝ)*Real.exp C*‖F (trotterδ n)-G (trotterδ n)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_pow_trotter_radius C hC n) (Nat.cast_nonneg _)) (norm_nonneg _)
    _ = _ := by push_cast; ring

theorem lieTrotterBanach (X Y : A) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ℝ (trotterδ n • X) *
        NormedSpace.exp ℝ (trotterδ n • Y))^(n+1)) atTop (𝓝 (NormedSpace.exp ℝ (X+Y))) := by
  let F := fun t : ℝ => NormedSpace.exp ℝ (t • X)*NormedSpace.exp ℝ (t • Y)
  let G := fun t : ℝ => NormedSpace.exp ℝ (t • (X+Y))
  have hF : F 0=1 := by simp [F, NormedSpace.exp_zero]
  have hG : G 0=1 := by simp [G, NormedSpace.exp_zero]
  have hdF : HasDerivAt F (X+Y) 0 := by
    simpa [F,NormedSpace.exp_zero,add_comm] using
      (hasDerivAt_exp_smul_const X (0:ℝ)).mul (hasDerivAt_exp_smul_const Y (0:ℝ))
  have hdG : HasDerivAt G (X+Y) 0 := by
    simpa [G,NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (X+Y) (0:ℝ)
  have h := powers_of_same_tangent F G hF hG (X+Y) hdF hdG
  have hg (n : ℕ) : (G (trotterδ n))^(n+1)=NormedSpace.exp ℝ (X+Y) := by
    unfold G
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1
    have heq : (((n+1:ℕ):ℝ)*trotterδ n)=1 := by unfold trotterδ; push_cast; field_simp
    rw [heq,one_smul]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [F,hg] using h)


/-- Variable time-slice counts, so both intervals on either side of the quantum
    insertions can be taken on the same mesh. -/
theorem lieTrotterBanach_variableMesh {ι : Type*} {q : Filter ι}
    (X Y : A) (u : ι → ℝ) (n : ι → ℕ) (T : ℝ)
    (hu : Tendsto u q (𝓝[>] (0:ℝ))) (hn : Tendsto (fun i => (n i:ℝ)*u i) q (𝓝 T)) :
    Tendsto (fun i => (NormedSpace.exp ℝ (u i • X)*NormedSpace.exp ℝ (u i • Y))^n i)
      q (𝓝 (NormedSpace.exp ℝ (T • (X+Y)))) := by
  let F := fun t : ℝ => NormedSpace.exp ℝ (t • X)*NormedSpace.exp ℝ (t • Y)
  let G := fun t : ℝ => NormedSpace.exp ℝ (t • (X+Y))
  have hF : F 0=1 := by simp [F, NormedSpace.exp_zero]
  have hG : G 0=1 := by simp [G, NormedSpace.exp_zero]
  have hdF : HasDerivAt F (X+Y) 0 := by
    simpa [F,NormedSpace.exp_zero,add_comm] using
      (hasDerivAt_exp_smul_const X (0:ℝ)).mul (hasDerivAt_exp_smul_const Y (0:ℝ))
  have hdG : HasDerivAt G (X+Y) 0 := by
    simpa [G,NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (X+Y) (0:ℝ)
  have Gpow (i : ι) : G (u i)^n i=G ((n i:ℝ)*u i) := by
    unfold G
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have HG : Tendsto (fun i => (G (u i))^n i) q (𝓝 (G T)) := by
    simp_rw [Gpow]
    exact ((hasDerivAt_exp_smul_const (X+Y) T).continuousAt.tendsto).comp hn
  have huPos : ∀ᶠ i in q, 0 < u i :=
    hu.eventually self_mem_nhdsWithin
  let C := ‖X+Y‖+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfs := hdF.tendsto_slope_zero_right.comp hu
  have hgs := hdG.tendsto_slope_zero_right.comp hu
  have hbF := hfs.norm.eventually_lt tendsto_const_nhds (show ‖X+Y‖<C by dsimp [C]; linarith)
  have hbG := hgs.norm.eventually_lt tendsto_const_nhds (show ‖X+Y‖<C by dsimp [C]; linarith)
  have hdiff : Tendsto (fun i => ‖(u i)⁻¹ • (F (u i)-G (u i))‖) q (𝓝 0) := by
    simpa only [Function.comp_apply,zero_add,hF,hG,← smul_sub,sub_sub_sub_cancel_right,
      sub_self,norm_zero] using (hfs.sub hgs).norm
  have hnSmall : Tendsto (fun i => (n i:ℝ)*‖F (u i)-G (u i)‖) q (𝓝 0) := by
    have H := hn.mul hdiff
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [huPos] with i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)]
    field_simp
  let Amax := Real.exp (C*(T+1))
  have hconst := hnSmall.const_mul Amax
  rw [mul_zero] at hconst
  have hpowers : Tendsto (fun i => ‖(F (u i))^n i-(G (u i))^n i‖) q (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hconst
    filter_upwards [hbF,hbG,huPos,hn.eventually_lt tendsto_const_nhds (show T<T+1 by linarith)] with i Hf Hg hp ht
    let R := 1+C*u i
    have hf : ‖F (u i)‖ ≤ R := by
      dsimp [R]; rw [mul_comm C]
      exact norm_near_unit_of_slope_bound F hF (u i) C hp (by simpa using Hf.le)
    have hg : ‖G (u i)‖ ≤ R := by
      dsimp [R]; rw [mul_comm C]
      exact norm_near_unit_of_slope_bound G hG (u i) C hp (by simpa using Hg.le)
    have hR : 1 ≤ R := le_add_of_nonneg_right (mul_nonneg hC hp.le)
    have hrn : R^n i ≤ Amax := by
      have hExp : R ≤ Real.exp (C*u i) := by dsimp [R]; linarith [Real.add_one_le_exp (C*u i)]
      calc
        _ ≤ (Real.exp (C*u i))^n i := pow_le_pow_left₀ (by linarith) hExp _
        _ = Real.exp (C*((n i:ℝ)*u i)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hC)
    apply (norm_pow_sub_pow_radius _ _ _ hR hf hg (n i)).trans
    calc
      _ ≤ (n i:ℝ)*Amax*‖F (u i)-G (u i)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrn (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hv := (tendsto_zero_iff_norm_tendsto_zero.mpr hpowers).add HG
  simpa only [zero_add,sub_add_cancel] using hv

#print axioms lieTrotterBanach_variableMesh
#print axioms lieTrotterBanach
end Algebra
end SignedTFIM
