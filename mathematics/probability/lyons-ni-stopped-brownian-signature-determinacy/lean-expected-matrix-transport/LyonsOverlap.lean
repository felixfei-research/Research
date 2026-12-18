import LyonsDisk
import Mathlib.Analysis.Analytic.IsolatedZeros
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LyonsTransport
theorem eqOn_of_denseSeq {f g : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hd : ∀ n, denseSeq ℂ n ∈ U → f (denseSeq ℂ n) = g (denseSeq ℂ n)) :
    EqOn f g U := by
  intro x hx
  have hc : x ∈ closure (Set.range (denseSeq ℂ) ∩ U) := by
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨y, hy, hyD⟩ := (denseRange_denseSeq ℂ).inter_open_nonempty _ (hV.inter ho) ⟨x,hxV,hx⟩
    exact ⟨y, hy.1,hyD,hy.2⟩
  exact (show EqOn f g (closure (Set.range (denseSeq ℂ) ∩ U) ∩ U) from
    fun y hy => by
      have h := hf.continuousWithinAt hy.2
      have h' := hg.continuousWithinAt hy.2
      letI : (𝓝[Set.range (denseSeq ℂ) ∩ U] y).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hy.1
      apply tendsto_nhds_unique_of_eventuallyEq
        (h.mono (Set.inter_subset_right : Set.range (denseSeq ℂ) ∩ U ⊆ U))
        (h'.mono (Set.inter_subset_right : Set.range (denseSeq ℂ) ∩ U ⊆ U))
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨n,rfl⟩ := hz.1
      exact hd n hz.2) ⟨hc,hx⟩

/-- Patch scalar samples by the identity theorem, with no integrability of the candidate. -/
theorem transport_representative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Set ℂ) (hD : IsPreconnected D) (F : ℂ → L2 Ω μ)
    (g : Ω → ℂ → ℂ) (hg : ∀ᵐ ω ∂μ, AnalyticOnNhd ℂ (g ω) D)
    (loc : ∀ z ∈ D, ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ z ∈ U ∧ U ⊆ D ∧
      ∃ f : Ω → ℂ → ℂ, (∀ᵐ ω ∂μ, AnalyticOnNhd ℂ (f ω) U) ∧
        ∀ x ∈ U, (fun ω => F x ω) =ᵐ[μ] fun ω => f ω x)
    (V : Set ℂ) (hV : IsOpen V) (hVD : (D ∩ V).Nonempty)
    (seed : ∀ x ∈ V, (fun ω => F x ω) =ᵐ[μ] fun ω => g ω x) :
    ∀ x ∈ D, (fun ω => F x ω) =ᵐ[μ] fun ω => g ω x := by
  let good : Set ℂ := {x | ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧
    ∀ w ∈ W, (fun ω => F w ω) =ᵐ[μ] fun ω => g ω w}
  have hopen : IsOpen good := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨W,hW,hx,he⟩
    exact mem_of_superset (hW.mem_nhds hx) fun y hy => ⟨W,hW,hy,he⟩)
  have hsub : D ⊆ good := by
    apply hD.subset_of_closure_inter_subset hopen
    · obtain ⟨x,hx,hxV⟩ := hVD
      exact ⟨x,hx,⟨V,hV,hxV,seed⟩⟩
    · rintro z ⟨hz,hzD⟩
      obtain ⟨U,hU,hconn,hzU,hUD,f,hf,hrep⟩ := loc z hzD
      obtain ⟨y,hyU,hyG⟩ := mem_closure_iff.mp hz U hU hzU
      let W := U ∩ good
      have hWo : IsOpen W := hU.inter hopen
      have hd : ∀ᵐ ω ∂μ, ∀ n, denseSeq ℂ n ∈ W →
          f ω (denseSeq ℂ n) = g ω (denseSeq ℂ n) := by
        rw [ae_all_iff]
        intro n
        by_cases hn : denseSeq ℂ n ∈ W
        · obtain ⟨A,_,ha,he⟩ := hn.2
          exact ((hrep _ hn.1).symm.trans (he _ ha)).mono fun _ hh _ => hh
        · exact Filter.Eventually.of_forall fun _ hh => False.elim (hn hh)
      refine ⟨U,hU,hzU,fun x hx => (hrep x hx).trans ?_⟩
      filter_upwards [hd,hf,hg] with ω hn hfa hga
      have hgaU := hga.mono hUD
      have he := eqOn_of_denseSeq hWo
        (hfa.continuousOn.mono inter_subset_left) (hgaU.continuousOn.mono inter_subset_left) hn
      letI := NormedField.nhdsNE_neBot y
      have hyw : ∀ᶠ w in 𝓝[≠] y, w ∈ W :=
        mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds (show y ∈ W from ⟨hyU,hyG⟩))
      have hev : ∀ᶠ w in 𝓝[≠] y, f ω w = g ω w := hyw.mono fun _ hw => he hw
      exact hfa.eqOn_of_preconnected_of_frequently_eq hgaU hconn hyU hev.frequently hx
  intro x hx
  obtain ⟨U,_,hu,ha⟩ := hsub hx
  exact ha _ hu

#print axioms transport_representative
