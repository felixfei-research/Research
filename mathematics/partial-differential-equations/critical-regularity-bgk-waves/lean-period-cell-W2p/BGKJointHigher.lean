import BGKProfile

noncomputable section
namespace BGKEnergyOrbit
open Filter Set
open scoped Topology SchwartzMap

theorem actual_joint_Cn (g : 𝓢(ℝ,ℝ)) (n : ℕ∞) {φ : ℝ → ℝ} {q : ℝ}
    (hq : 0<q) (hf : ∀ v, |v|<q → g v=g 0)
    (hφ : ContDiff ℝ n φ) (hb : ∀ x, |φ x|<q^2/4) :
    ContDiff ℝ n (fun z : ℝ×ℝ => signedBranch g (φ z.1) z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let A := fun z : ℝ×ℝ => z.2^2/2-φ z.1
  have hA : ContDiff ℝ n A := by dsimp [A]; fun_prop
  by_cases hsmall : A p < q^2/2
  · have K : A ⁻¹' Iio (q^2/2) ∈ 𝓝 p :=
      (isOpen_Iio.preimage hA.continuous).mem_nhds hsmall
    have E : (fun z : ℝ×ℝ => signedBranch g (φ z.1) z.2) =ᶠ[𝓝 p] fun _ => g 0 := by
      filter_upwards [K] with z hz
      exact branch_plateau hq hf (by split_ifs <;> norm_num) hz
    exact contDiffAt_const.congr_of_eventuallyEq E
  · have hp : p.2≠0 := by
      intro hz
      have B := hb p.1
      apply hsmall
      dsimp [A]
      rw [hz]
      nlinarith [neg_abs_le (φ p.1),sq_pos_of_pos hq]
    have hpA : 0 < 2*A p := by nlinarith [sq_pos_of_pos hq]
    have B : ContDiff ℝ n (fun z => (2:ℝ)*A z) := by fun_prop
    have R : ContDiffAt ℝ n Real.sqrt (2*A p) := Real.contDiffAt_sqrt hpA.ne'
    have D : ContDiffAt ℝ n (fun z => Real.sqrt (2*A z)) p := by
      have Q := R.comp p (B.contDiffAt (x:=p))
      exact Q
    let s : ℝ := if p.2<0 then -1 else 1
    have Q : ContDiffAt ℝ n (fun z => g (s*Real.sqrt (2*A z))) p :=
      (g.smooth n).contDiffAt.comp p (contDiffAt_const.mul D)
    have heq : (fun z : ℝ×ℝ => signedBranch g (φ z.1) z.2) =ᶠ[𝓝 p]
        (fun z => g (s*Real.sqrt (2*A z))) := by
      rcases lt_or_gt_of_ne hp with H | H
      · have K : Prod.snd ⁻¹' Iio (0:ℝ) ∈ 𝓝 p :=
          (isOpen_Iio.preimage continuous_snd).mem_nhds H
        filter_upwards [K] with z hz
        have T : z.2<0 := hz
        simp [signedBranch,branch,s,A,H,T]
      · have K : Prod.snd ⁻¹' Ioi (0:ℝ) ∈ 𝓝 p :=
          (isOpen_Ioi.preimage continuous_snd).mem_nhds H
        filter_upwards [K] with z hz
        have T : 0<z.2 := hz
        simp [signedBranch,branch,s,A,H.not_gt,T.not_gt]
    exact Q.congr_of_eventuallyEq heq

end BGKEnergyOrbit
