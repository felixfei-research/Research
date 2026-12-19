import MZFeedbackBochnerAverage
import MZFeedbackOriginalResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniqueness on the actual finite window, without requiring a continuation or
a bound on its possible continuation. The two paths are tested in the original graph. -/
theorem zero_history_on_finite_window
    (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (J : E →ₗᵢ[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (q : ℝ → H) (r : ℝ → E)
    (hqc : Continuous q) (hri : LocallyIntegrable r volume)
    (ho : ∀ t, J.toContinuousLinearMap.adjoint (q t)=0)
    (T : ℝ) (hT : 0<T)
    (hg : ∀ t∈Icc 0 T,
      (MZRaw.prim (fun s=>q s+J (r s)) t,
        q t+J ((ρ:ℂ) • MZRaw.prim r t)) ∈ L.graph) :
    (∀ t∈Icc 0 T,q t=0) ∧ r=ᵐ[volume.restrict (Ioo (0:ℝ) T)] 0 := by
  let j := J.toContinuousLinearMap
  let Q := MZRaw.prim q
  let P := MZRaw.prim r
  have hI (t : ℝ) : IntervalIntegrable r volume 0 t :=
    intervalIntegrable_iff.mpr ((hri.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hqD (t : ℝ) : HasDerivAt Q (q t) t := MZRaw.prim_der hqc t
  have hN (t : ℝ) : HasDerivAt (fun t => ‖Q t‖^2)
      (2*(inner ℂ (Q t) (q t)).re) t := by
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    simpa only [InnerProductSpace.rclikeToReal] using (hqD t).norm_sq
  have hP (t : ℝ) : (MZRaw.prim (fun s=>q s+J (r s)) t) = Q t+j (P t) := by
    change (∫ s in (0:ℝ)..t,q s+j (r s))=(∫ s in (0:ℝ)..t,q s)+j (∫ s in (0:ℝ)..t,r s)
    have hi : IntervalIntegrable (fun s=>j (r s)) volume 0 t :=
      intervalIntegrable_iff.mpr (j.integrable_comp (intervalIntegrable_iff.mp (hI t)))
    rw [intervalIntegral.integral_add (hqc.intervalIntegrable _ _) hi,
      j.intervalIntegral_comp_comm (hI t)]
  have hoQ (t : ℝ) : j.adjoint (Q t)=0 := by
    change j.adjoint (∫ s in (0:ℝ)..t,q s)=0
    rw [←j.adjoint.intervalIntegral_comp_comm (hqc.intervalIntegrable _ _)]
    have he : (fun s => j.adjoint (q s))=0 := funext ho
    rw [he]; exact intervalIntegral.integral_zero
  have hineq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (inner ℂ (Q t) (q t)).re + ρ*‖P t‖^2≤0 := by
    have hh := hg t ht
    rw [hP] at hh
    obtain ⟨u,hu,hLu⟩ := L.mem_graph_iff.mp hh
    have h := hL u
    rw [hu,hLu] at h
    change (inner ℂ (Q t+j (P t)) (q t+j ((ρ:ℂ) • P t))).re≤0 at h
    rw [map_smul,inner_add_left,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right]
      at h
    have h₁ : inner ℂ (Q t) (j (P t))=0 := by
      rw [←j.adjoint_inner_left,hoQ,inner_zero_left]
    have h₂ : inner ℂ (j (P t)) (q t)=0 := by
      rw [←j.adjoint_inner_right,ho,inner_zero_right]
    have h₃ : inner ℂ (j (P t)) (j (P t))=((‖P t‖^2:ℝ):ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖J (P t)‖:ℝ):ℂ)^2=((‖P t‖^2:ℝ):ℂ)
      rw [J.norm_map,Complex.ofReal_pow]
    simp only [h₁,h₂,h₃,mul_zero,zero_add,add_zero,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero] at h
    exact h
  have hmon : AntitoneOn (fun t=> ‖Q t‖^2) (Icc (0:ℝ) T) := by
    have hQC : Continuous Q := continuous_iff_continuousAt.mpr (fun t=>(hqD t).continuousAt)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((hQC.norm.pow 2).continuousOn)
    · intro t ht
      exact (hN t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hN t).deriv]
      have hh := hineq t (interior_subset ht)
      nlinarith only [hh,mul_nonneg hρ.le (sq_nonneg ‖P t‖)]
  have hQ0 : Q 0=0 := by simp [Q,MZRaw.prim]
  have hQ (t : ℝ) (ht : t∈Icc 0 T) : Q t=0 := by
    have he := hmon ⟨le_rfl,hT.le⟩ ht ht.1
    change ‖Q t‖^2≤‖Q 0‖^2 at he
    rw [hQ0,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at he
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)).mp (le_antisymm he (sq_nonneg _)))
  have hq0 (t : ℝ) (ht : t ∈ Icc 0 T) : q t=0 := by
    have h0 : HasDerivWithinAt Q 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (0:H)).congr hQ (hQ t ht)
    have hu : UniqueDiffWithinAt ℝ (Icc 0 T) t := (uniqueDiffOn_Icc hT) t ht
    exact ((hqD t).hasDerivWithinAt.derivWithin hu).symm.trans (h0.derivWithin hu)
  have hPr (t : ℝ) (ht : t ∈ Icc 0 T) : P t=0 := by
    have he := hineq t ht
    rw [hQ t ht,inner_zero_left,Complex.zero_re,zero_add] at he
    by_contra hn
    exact (not_lt_of_ge he) (mul_pos hρ (pow_pos (norm_pos_iff.mpr hn) _))
  refine ⟨hq0,?_⟩
  filter_upwards [(forward_average_bochner r hri).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε⁻¹ • (∫ s in t..t+ε,r s)=0 := by
    have hsv : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < T-t :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht.2))
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hsv] with ε hε hεT
    change 0<ε at hε
    have hh : t+ε∈Icc 0 T := ⟨by linarith [ht.1,hε.le],by linarith⟩
    have hi := intervalIntegral.integral_interval_sub_left (hI (t+ε)) (hI t)
    change P (t+ε)-P t=∫ s in t..t+ε,r s at hi
    rw [←hi,hPr _ hh,hPr t ⟨ht.1.le,ht.2.le⟩,sub_self,smul_zero]
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (he.mono fun _ h=>h.symm))

end MZFeedbackUnrestricted
