import LiebActualSpatialCutoffGraph

/-! Actual scalar L² error on a particle coordinate times a bounded
compactly supported configuration-space field is L², with an explicit
Fubini bound by the finite volume of the other-coordinate box.
This bridges genuine scalar Sobolev approximants to physical products
without assuming that the approximants preserve the density. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "J" => Fin (N+1)

def actualTailBox (R : ℝ) : Set Y := {y|∀ i j,y i j∈Icc (-2*R) (2*R)}
theorem actual_tail_box_compact (R : ℝ) : IsCompact (actualTailBox (N:=N) (d:=d) R) :=
  isCompact_pi_infinite (fun _=>isCompact_pi_infinite (fun _=>isCompact_Icc))

theorem actual_bounded_compact_head_multiplier_L2 (R M : ℝ) (hM : 0≤M)
    (v : X→H) (D : E→ℝ) (hv : MemLp v 2) (hD : MemLp D 2)
    (hB : ∀ x,‖v x‖≤M) (hZ : ∀ x∉actualSpatialBox R,v x=0) :
    MemLp (fun x=>D (x 0) • v x) 2 ∧
      (∫ x,‖D (x 0) • v x‖^2)≤M^2*(volume (actualTailBox (N:=N) (d:=d) R)).toReal*(∫ x,(D x)^2) := by
  let e := actualPhysicalConsSplit N d
  have he := actual_physical_cons_split_measure N d
  let μ := (volume : Measure E).prod (volume : Measure Y)
  let K : Set Y := actualTailBox R
  have hK := actual_tail_box_compact (N:=N) (d:=d) R
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKfin : volume K≠⊤ := hK.measure_lt_top.ne
  let g (p:E×Y) := (D p.1)^2 * K.indicator (fun _=>M^2) p.2
  have hDI := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hKI' : Integrable (K.indicator (fun _ : Y=>M^2)) volume := by
    apply integrable_indicator_iff hKm |>.mpr
    letI : IsFiniteMeasure ((volume : Measure Y).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact integrable_const _
  have hg : Integrable g μ := hDI.mul_prod hKI'
  let f (p:E×Y) := ‖D p.1 • v (e p)‖^2
  have hDm : AEStronglyMeasurable (fun p:E×Y=>D p.1) μ := hD.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hVm : AEStronglyMeasurable (fun p:E×Y=>v (e p)) μ := hv.aestronglyMeasurable.comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hfM : AEStronglyMeasurable f μ := (hDm.smul hVm).norm.pow 2
  have hBound (p:E×Y) : f p≤g p := by
    by_cases hp : p.2∈K
    · rw [show g p=(D p.1)^2*M^2 by simp [g,hp]]
      change ‖D p.1 • v (e p)‖^2≤_
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).mpr (hB _)) (sq_nonneg _)
    · have hOut : e p∉actualSpatialBox R := by
        intro hz
        apply hp
        intro i j
        simpa only [e,actual_physical_cons_split_apply,Fin.cons_succ] using hz i.succ j
      simp [f,g,hp,hZ _ hOut]
  have hf : Integrable f μ := hg.mono' hfM (Eventually.of_forall fun p=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hBound p)
  have hpF : (fun p:E×Y=>‖D ((e p) 0) • v (e p)‖^2)=f := by
    funext p
    rcases p with ⟨x,y⟩
    simp only [e,f,actual_physical_cons_split_apply,Fin.cons_zero]
  have hVM : AEStronglyMeasurable (fun x:X=>D (x 0) • v x) volume :=
    (hD.aestronglyMeasurable.comp_quasiMeasurePreserving (actual_particle_slot_quasiMeasurePreserving 0)).smul hv.aestronglyMeasurable
  have hI : Integrable (fun x:X=>‖D (x 0) • v x‖^2) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [show (fun x:X=>‖D (x 0) • v x‖^2) ∘ e=f from hpF]
    exact hf
  refine ⟨(memLp_two_iff_integrable_sq_norm hVM).mpr hI,?_⟩
  rw [←he.integral_comp e.measurableEmbedding (fun x:X=>‖D (x 0) • v x‖^2)]
  change (∫ p:E×Y,‖D ((e p) 0) • v (e p)‖^2 ∂μ)≤_
  rw [hpF]
  have hG : (∫ p,g p ∂μ)=M^2*(volume K).toReal*(∫ x,(D x)^2) := by
    rw [integral_prod g hg]
    simp only [g,integral_const_mul,integral_indicator hKm,integral_const,smul_eq_mul,Measure.restrict_apply_univ]
    rw [integral_mul_const]
    simp only [Measure.real,Measure.restrict_apply_univ]
    ring
  rw [←hG]
  exact integral_mono hf hg hBound

#print axioms actual_tail_box_compact
#print axioms actual_bounded_compact_head_multiplier_L2
end LiebFiniteSpinSewing
