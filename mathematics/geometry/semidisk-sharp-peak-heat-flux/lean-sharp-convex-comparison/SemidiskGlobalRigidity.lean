import SemidiskRigidMeasure
import SemidiskChart

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

def fluxCap (k j : ℝ) := k/(2*normFactor k j)
def UnitNormals : Set Point := {n | n.1^2+n.2^2=1}

theorem unitNormals_compact : IsCompact UnitNormals := by
  have hc : IsClosed UnitNormals := isClosed_eq (by fun_prop) continuous_const
  refine ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).prod (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))).of_isClosed_subset hc ?_
  intro n hn
  change n.1^2+n.2^2=1 at hn
  have h₁ : |n.1|≤1 := by
    by_contra H
    have h : 1 < |n.1| := lt_of_not_ge H
    nlinarith only [sq_abs n.1, sq_nonneg n.2,hn,sq_nonneg (|n.1|-1),mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) h]
  have h₂ : |n.2|≤1 := by
    by_contra H
    have h : 1 < |n.2| := lt_of_not_ge H
    nlinarith only [sq_abs n.2,sq_nonneg n.1,hn,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) h]
  exact ⟨(abs_le.mp h₁),(abs_le.mp h₂)⟩

theorem actual_rigid_overlap_data
    (U : Point→ℝ) (hU : Continuous U) (iU : Integrable U)
    {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t) (o n : Point) (hn : n∈UnitNormals) :
    Continuous (rigidMode k j o n) ∧
      Integrable (fun p=>(rigidMode k j o n p)^2) ∧
      Integrable (fun p=>U p*rigidMode k j o n p) ∧
      (∫ p,(rigidMode k j o n p)^2)=1 := by
  have hMP := spatialToLocal_measurePreserving o n hn
  have hNorm := rigidMode_mass hk hj hz hFirst o n hMP
  have hi : Integrable (fun p=>(rigidMode k j o n p)^2) := by
    by_contra H
    rw [integral_undef H] at hNorm
    norm_num at hNorm
  have hc : Continuous (rigidMode k j o n) := by
    unfold rigidMode
    exact (semidiskExtended_continuous hk hz).comp (by unfold spatialToLocal; fun_prop)
  have hM := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  have hUV : Integrable (fun p=>U p*rigidMode k j o n p) := by
    simpa only [mul_comm] using iU.bdd_mul hc.aestronglyMeasurable
      ⟨k*(j/k)/(2*normFactor k j), fun p=> by
        rw [Real.norm_eq_abs]
        exact semidiskExtended_global_bound hk hj.le hM _⟩
  exact ⟨hc,hi,hUV,hNorm⟩

theorem shape_from_ae_sharp_chart_overlap
    (U : Point→ℝ) (hU : Continuous U) (iU : Integrable U)
    (iU2 : Integrable (fun p=>(U p)^2)) (nU : (∫ p,(U p)^2)=1)
    (Ω : Set Point) (hΩ : ∀ p,0<U p ↔ p∈Ω) {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hz : j1 j=0) (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (μ : Measure Point) (g : Point→ℝ) (K : Set Point) (hcK : IsCompact K)
    (hChart : ∀ᵐ o ∂μ,o∈K ∧ ∃ n∈UnitNormals,
      (g o/fluxCap k j)≤∫ p,U p*rigidMode k j o n p) :
    (∀ᵐ o ∂μ,g o≤fluxCap k j) ∧
    (IsLeast {L : ℝ | ∀ᵐ o ∂μ,g o≤L} (fluxCap k j) →
       ∃ o∈K,∃ n∈UnitNormals,Ω=spatialToLocal o n ⁻¹' domain (j/k)) := by
  have hcap : 0<fluxCap k j := by
    unfold fluxCap
    exact div_pos hk (mul_pos (by norm_num) (normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)))
  have hG o n hn := actual_rigid_overlap_data U hU iU hk hj hz hFirst o n hn
  constructor
  · filter_upwards [hChart] with o ho
    obtain ⟨n,hn,hineq⟩ := ho.2
    obtain ⟨hV,iV,iUV,nV⟩ := hG o n hn
    have hp := (normalized_overlap_rigidity U _ hU hV iU2 iV iUV nU nV).1
    have hh := (div_le_iff₀ hcap).1 (hineq.trans hp)
    simpa only [one_mul] using hh
  · intro hLeast
    let T m : ℝ := fluxCap k j*(1-1/((m:ℝ)+2))
    have hT (m : ℕ) : T m<fluxCap k j := by
      unfold T
      calc
        _ < fluxCap k j*1 := mul_lt_mul_of_pos_left (by linarith [show 0<(1:ℝ)/((m:ℝ)+2) by positivity]) hcap
        _ = _ := mul_one _
    have hSel (m : ℕ) : ∃ o∈K,∃ n∈UnitNormals,T m<g o ∧ (g o/fluxCap k j)≤∫ p,U p*rigidMode k j o n p := by
      have bad : ¬(∀ᵐ o ∂μ,g o≤T m) := fun H=>not_le_of_gt (hT m) (hLeast.2 H)
      by_contra H
      apply bad
      filter_upwards [hChart] with o ho
      apply le_of_not_gt
      intro hg
      obtain ⟨n,hn,hi⟩ := ho.2
      exact H ⟨o,ho.1,n,hn,hg,hi⟩
    choose o ho n hn hTo hOv using hSel
    obtain ⟨s,hs,σ,hσ,hσT⟩ := (hcK.prod unitNormals_compact).tendsto_subseq
      (x:=fun m=>(o m,n m)) (fun m=>⟨ho m,hn m⟩)
    have hoT : Tendsto (fun m=>o (σ m)) atTop (𝓝 s.1) := continuous_fst.continuousAt.tendsto.comp hσT
    have hnT : Tendsto (fun m=>n (σ m)) atTop (𝓝 s.2) := continuous_snd.continuousAt.tendsto.comp hσT
    have hOvT := rigidMode_overlap_continuity U hU iU hk hj hz hFirst hoT hnT
    have hnum : Tendsto (fun m : ℕ=>1-1/((m:ℝ)+2)) atTop (𝓝 1) := by
      have hNat : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hNat)
    have hLower m : 1-1/((σ m:ℝ)+2)≤
        ∫ p,U p*rigidMode k j (o (σ m)) (n (σ m)) p := by
      apply le_trans _ (hOv (σ m))
      apply (le_div_iff₀ hcap).2
      simpa only [T,mul_comm (1-1/((σ m:ℝ)+2))] using (hTo (σ m)).le
    have h1 : 1≤∫ p,U p*rigidMode k j s.1 s.2 p :=
      le_of_tendsto_of_tendsto (hnum.comp hσ.tendsto_atTop) hOvT
        (Eventually.of_forall hLower)
    obtain ⟨hV,iV,iUV,nV⟩ := hG s.1 s.2 hs.2
    refine ⟨s.1,hs.1,s.2,hs.2,?_⟩
    exact rigid_shape_of_normalized_overlap U _ hU hV iU2 iV iUV nU nV Ω _
      hΩ (fun p=>semidiskExtended_pos hk hj hz hFirst _) h1

#print axioms shape_from_ae_sharp_chart_overlap
end SemidiskModel
