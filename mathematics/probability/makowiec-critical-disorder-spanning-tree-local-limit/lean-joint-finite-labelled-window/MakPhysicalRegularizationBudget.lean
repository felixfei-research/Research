import MakRetainedErrMeas
import MakUniformRoot
open MeasureTheory Filter Finset
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer

theorem physical_finite_root_projection_budget
    {Ω V : Type*} [mΩ : MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω→Network V (Sym2 V)) (root : Ω→V)
    (tree : Ω→SimpleGraph V) (env : MeasurableSpace Ω)
    (hTree : ∀ᵐ ω ∂μ,(tree ω).IsTree)
    (hMark : ∀ f,@Measurable Ω Bool mΩ inferInstance (fun ω => treeMark tree ω f))
    (hLaw : @HasConditionalTransfer (Sym2 V) _ Ω mΩ μ (treeMark tree)
      (fun ω => wiredKernel (N ω)) env)
    (hHead : ∀ f i,@MeasurableSet Ω mΩ {ω | (N ω).head f=i})
    (hTail : ∀ f i,@MeasurableSet Ω mΩ {ω | (N ω).tail f=i})
    (hC : ∀ f,@Measurable Ω ℝ mΩ inferInstance (fun ω => (N ω).conductance f))
    {ε : ℝ} (hε : 0<ε)
    (hRoot : (∫⁻ ω,incidentProjectionLoss (N ω) ε (root ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentProjectionLoss (N ω) ε) ∂μ)
    (hRoot' : (∫ ω, (∑ i : V, rootMass (N ω) i ε)/(Fintype.card V:ℝ) ∂μ) =
      ∫ ω,rootMass (N ω) (root ω) ε ∂μ)
    (hDiagI : ∀ f,Integrable (fun ω => wiredKernel (N ω) f f) μ) :
    (∫⁻ ω,incidentProjectionLoss (N ω) ε (root ω) ∂μ)
      ≤ ENNReal.ofReal (2*(∫ ω,rootMass (N ω) (root ω) ε ∂μ)) := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let F (ω : Ω) := ∑ e, (wiredKernel (N ω) e e-regularizedKernel (N ω) ε e e)
  have hF (ω) : 0≤F ω := sum_nonneg fun e _ => by
    simpa only [←projection_error_kernel,projectionError] using
      sub_nonneg.mpr (regularized_under_wired (N ω) hε (vertexDelta e))
  have hR (i : V) : Integrable (fun ω => resolventMatrix (N ω) ε i i) μ := by
    apply (integrable_const (1/ε:ℝ)).mono'
    · exact (resolvent_quadratic_measurable N hHead hTail hC hε (vertexDelta i)
        |>.aestronglyMeasurable).congr (Eventually.of_forall fun ω => by exact edge_basis_pairing _ i)
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        simpa only [rootDiagonal,resolventMatrix,edge_basis_pairing] using rootDiagonal_norm_bound (N ω) hε i
  have hI (e : Sym2 V) : Integrable (fun ω => regularizedKernel (N ω) ε e e) μ := by
    apply (integrable_const (1:ℝ)).mono'
      (measurable_regularized_entry N hHead hTail hC hε e e).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      · have h := real_inner_le_norm (vertexDelta e) (regularized (N ω) ε (vertexDelta e))
        have h' := (regularized_contraction (N ω) hε (vertexDelta e)).2
        rw [delta_norm] at h h'
        rw [one_mul] at h
        simpa only [edge_basis_pairing] using h.trans h'
      · simpa only [edge_basis_pairing] using (regularized_contraction (N ω) hε (vertexDelta e)).1
  have hInt : Integrable F μ := integrable_finset_sum _ (fun e _ => (hDiagI e).sub (hI e))
  have hEq (ω) : uniformRootAverage (incidentProjectionLoss (N ω) ε) =
      ENNReal.ofReal (2*F ω/(Fintype.card V:ℝ)) := by
    unfold uniformRootAverage
    rw [finite_projection_incident_sum_loopless (N ω) hε]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun e _ => by
      simpa only [←projection_error_kernel,projectionError] using
      sub_nonneg.mpr (regularized_under_wired (N ω) hε (vertexDelta e)))]
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    simpa [F,sum_sub_distrib] using (ENNReal.ofReal_div_of_pos (x := 2*F ω) (Nat.cast_pos.mpr (Fintype.card_pos (α := V)))).symm
  rw [hRoot]
  simp_rw [hEq]
  rw [←ofReal_integral_eq_lintegral_ofReal ((hInt.const_mul 2).div_const _)
    (Eventually.of_forall fun ω => div_nonneg (mul_nonneg (by norm_num) (hF ω)) (by positivity)),integral_div,integral_const_mul,mul_div_assoc]
  have hloss := expected_finite_projection_loss N tree env hTree hMark hLaw hε hDiagI hR
  change (∫ ω,F ω ∂μ)/(Fintype.card V:ℝ)=_ at hloss
  rw [hloss,hRoot']
  exact ENNReal.ofReal_le_ofReal (by
    have hn : 0≤1/(Fintype.card V:ℝ) := by positivity
    linarith)

end MakWindow

namespace MakWindow
open WiredTransfer
theorem physical_regularization_two_scale {Ω V₀ E₀ : Type*}
    [MeasurableSpace Ω] [DecidableEq V₀] [DecidableEq E₀] [Infinite V₀]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N₀ : Ω→Network V₀ E₀) (o₀ : Ω→V₀)
    (hConn : ∀ᵐ ω ∂μ, ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      ((N₀ ω).head e=a ∧ (N₀ ω).tail e=b) ∨ ((N₀ ω).tail e=a ∧ (N₀ ω).head e=b)) x y)
    (hMeas : ∀ ε>0,AEStronglyMeasurable (fun ω=>rootMass (N₀ ω) (o₀ ω) ε) μ)
    (Q : ℕ→ℝ→ℝ) (loss : ℕ→ℕ→ℝ≥0∞)
    (hEq3 : ∀ ε>0,Tendsto (fun n => Q n ε) atTop (𝓝 (∫ ω,rootMass (N₀ ω) (o₀ ω) ε ∂μ)))
    (hTrace : ∀ k n,loss k n ≤ ENNReal.ofReal (2*Q n (εSeq k))) :
    ∀ δ>(0:ℝ≥0∞),∀ᶠ k in atTop,∀ᶠ n in atTop, loss k n≤δ := by
  intro δ hδ
  obtain ⟨t,ht,hd⟩ : ∃ t : ℝ,0<t ∧ ENNReal.ofReal (2*t)≤δ := by
    by_cases htop : δ=∞
    · exact ⟨1,by norm_num,by simp [htop]⟩
    · exact ⟨δ.toReal/2,by exact half_pos (ENNReal.toReal_pos hδ.ne' htop),by
         rw [show 2*(δ.toReal/2)=δ.toReal by ring,ENNReal.ofReal_toReal htop]⟩
  have hZero := expected_root_mass_nhds_zero μ N₀ o₀ hConn hMeas
  filter_upwards [select_finite_loss_scale Q _ hEq3 hZero t ht] with k hk
  filter_upwards [hk] with n hn
  exact (hTrace k n).trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans hd)
end MakWindow
