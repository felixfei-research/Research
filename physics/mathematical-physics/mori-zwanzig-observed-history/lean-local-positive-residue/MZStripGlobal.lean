import MZStripLaplace
import MZResidueObserved
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology

open Matrix Set Filter Metric
open scoped Topology Matrix.Norms.Elementwise
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem high_strip_matrix (C C₁ C₂ : ℝ → Matrix I I ℂ)
    (hc0 : C 0=1) (M M₁ M₂ γ γ₀ : ℝ)
    (hM : 0≤M) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (hgap : γ₀<γ)
    (hC : ∀ i j,ContinuousOn (fun t => C t i j) (Ici 0))
    (hC₁ : ∀ i j,ContinuousOn (fun t => C₁ t i j) (Ici 0))
    (hC₂ : ∀ i j,ContinuousOn (fun t => C₂ t i j) (Ioi 0))
    (dd : ∀ i j t,0<t → HasDerivAt (fun s => C s i j) (C₁ t i j) t)
    (dd₁ : ∀ i j t,0<t → HasDerivAt (fun s => C₁ s i j) (C₂ t i j) t)
    (dec : ∀ i j t,0<t → ‖C t i j‖≤M*Real.exp (-γ*t))
    (dec₁ : ∀ i j t,0<t → ‖C₁ t i j‖≤M₁*Real.exp (-γ*t))
    (dec₂ : ∀ i j t,0<t → ‖C₂ t i j‖≤M₂*Real.exp (-γ*t))
    (z : ℂ) (hz₀ : -γ₀≤z.re) (hz : z≠0) :
    let G := Matrix.of fun i j => laplace (fun t => C t i j) z
    ‖z • G-(1 : Matrix I I ℂ)‖ ≤ (‖C₁ 0‖ + M₂/(γ-γ₀))/‖z‖ := by
  dsimp only
  have hdiff : 0 < γ-γ₀ := sub_pos.mpr hgap
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  change ‖z*laplace (fun t => C t i j) z - (1 : Matrix I I ℂ) i j‖ ≤ _
  rw [←hc0]
  refine (laplace_high_frequency (fun t => C t i j) (fun t => C₁ t i j) (fun t => C₂ t i j)
    M M₁ M₂ γ γ₀ hM hM₁ hM₂ hgap (hC i j) (hC₁ i j) (hC₂ i j)
    (dd i j) (dd₁ i j) (dec i j) (dec₁ i j) (dec₂ i j) z hz₀ hz).trans ?_
  gcongr
  exact Matrix.norm_entry_le_entrywise_sup_norm (C₁ 0)

theorem determinant_nonzero_far (G : ℂ → Matrix I I ℂ) (γ₀ A : ℝ) (hA : 0≤A)
    (hbound : ∀ z, -γ₀≤z.re → z≠0 → ‖z • G z - (1 : Matrix I I ℂ)‖≤A/‖z‖) :
    ∃ R>0, ∀ z, -γ₀≤z.re → R≤‖z‖ → (G z).det≠0 := by
  have ho : IsOpen {B : Matrix I I ℂ | B.det≠0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho (1 : Matrix I I ℂ) (by simp)
  refine ⟨A/ε+1,by positivity,?_⟩
  intro z hz hfar
  have hzp : 0<‖z‖ := lt_of_lt_of_le (by positivity : 0<A/ε+1) hfar
  have hzn : z≠0 := norm_pos_iff.mp hzp
  have he : A/‖z‖<ε := (div_lt_iff₀ hzp).mpr (by
    have h := (div_lt_iff₀ hε).mp (show A/ε<‖z‖ by linarith)
    nlinarith)
  have hd := hball (show z • G z ∈ ball (1 : Matrix I I ℂ) ε from by
    rw [mem_ball,dist_eq_norm]
    exact (hbound z hz hzn).trans_lt he)
  change (z • G z).det≠0 at hd
  rwa [Matrix.det_smul,mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hzn)] at hd

theorem compact_strip_zeros_finite (D : ℂ → ℂ) (γ γ₀ R : ℝ) (hgap : γ₀<γ)
    (hAn : AnalyticOnNhd ℂ D {z | -γ<z.re})
    (hw : ∃ z, -γ<z.re ∧ D z≠0)
    (hfar : ∀ z, -γ₀≤z.re → R≤‖z‖ → D z≠0) :
    {z | -γ₀≤z.re ∧ D z=0}.Finite := by
  let S : Set ℂ := {z | -γ₀≤z.re ∧ D z=0}
  let K : Set ℂ := closedBall 0 R ∩ {z | -γ₀≤z.re}
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hSK : S⊆K := by
    intro z hz
    refine ⟨?_,hz.1⟩
    rw [mem_closedBall,dist_zero_right]
    exact (lt_of_not_ge fun h => hfar z hz.1 h hz.2).le
  by_contra! hinf
  obtain ⟨x,hx,hacc⟩ := (show S.Infinite from hinf).exists_accPt_of_subset_isCompact hK hSK
  have hFr : ∃ᶠ z in 𝓝[≠] x, D z=0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun z hz => hz.2)
  have hU : IsPreconnected {z : ℂ | -γ<z.re} := by
    apply Convex.isPreconnected
    exact (convex_Ioi (-γ)).linear_preimage Complex.reCLM.toLinearMap
  have hxU : x ∈ {z : ℂ | -γ<z.re} := by
    change -γ<x.re
    have hx' : -γ₀≤x.re := hx.2
    linarith
  obtain ⟨w,hw₁,hw₂⟩ := hw
  exact hw₂ (hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hxU hFr hw₁)

theorem finite_negative_gap (S : Set ℂ) (hS : S.Finite) (γ₀ : ℝ) (hγ₀ : 0<γ₀) :
    ∃ η, 0<η ∧ η≤γ₀ ∧ ∀ z∈S, z.re<0 → η < -z.re := by
  classical
  refine Set.Finite.induction_on (motive := fun T _ => ∃ η : ℝ, 0<η ∧ η≤γ₀ ∧ ∀ z∈T, z.re<0 → η < -z.re) S hS ?_ ?_
  · exact ⟨γ₀,hγ₀,le_rfl,by simp⟩
  · intro a s ha hs ih
    obtain ⟨η,hη,hηγ,hgap⟩ := ih
    by_cases h : a.re<0
    · refine ⟨min η (-a.re/2),lt_min hη (by linarith),
        min_le_left _ _ |>.trans hηγ,?_⟩
      intro z hz hzneg
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (hgap z hz hzneg)
    · refine ⟨η,hη,hηγ,?_⟩
      intro z hz hzneg
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact (h hzneg).elim
      · exact hgap z hz hzneg

theorem strip_only_imaginary_zeros (D : ℂ → ℂ) {γ₀ : ℝ} (hγ₀ : 0<γ₀)
    (hS : {z | -γ₀≤z.re ∧ D z=0}.Finite)
    (hRight : ∀ z,0<z.re → D z≠0) :
    {z | z.re=0 ∧ D z=0}.Finite ∧
    ∃ η, 0<η ∧ η≤γ₀ ∧ {z | -η≤z.re ∧ D z=0} = {z | z.re=0 ∧ D z=0} := by
  refine ⟨hS.subset ?_,?_⟩
  · intro z hz
    exact ⟨by rw [hz.1]; linarith,hz.2⟩
  obtain ⟨η,hη,hηγ,hgap⟩ := finite_negative_gap _ hS γ₀ hγ₀
  refine ⟨η,hη,hηγ,?_⟩
  ext z
  constructor
  · intro hz
    have hneg : ¬ z.re<0 := fun hn => by
      have hs : z∈{z | -γ₀≤z.re ∧ D z=0} := ⟨by linarith [hz.1],hz.2⟩
      linarith [hgap z hs hn,hz.1]
    exact ⟨le_antisymm (le_of_not_gt (fun h => hRight z h hz.2)) (le_of_not_gt hneg),hz.2⟩
  · intro hz
    exact ⟨by rw [hz.1]; linarith,hz.2⟩

end MZResidue
