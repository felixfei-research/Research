import MZFeedbackOriginalResolvent
import MZFeedbackLift

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]

theorem smooth_initial_feedback
    (L : H →ₗ.[ℂ] H) (hLc : L.IsClosed)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (hd : MZYosida.Dissipative (compressed K R ρ))
    (hs : Function.Surjective (MZYosida.shift (compressed K R ρ) ρ))
    (hAg : (compressed K R ρ).graph=graph K R ρ)
    (g : (compressed K R ρ).domain) :
    ∃ r : ℝ → H, Continuous r ∧ (∀ t≥0, r t∈Kᗮ) ∧
      ∀ t≥0,
        let q := MZYosida.clampedOrbit (compressed K R ρ) hd hρ hs (g:K)
        (MZRaw.prim (fun s => (q s:H)+r s) t,
          (q t:H)-(g:H)+(ρ:ℂ) • MZRaw.prim r t) ∈ L.graph := by
  let A := compressed K R ρ
  let q := MZYosida.clampedOrbit A hd hρ hs (g:K)
  let a := MZYosida.clampedOrbit A hd hρ hs (A g)
  let v := fun t => hiddenLift K R ρ (q t) (a t)
  let r := fun t => v t-(q t:H)
  have hq := MZYosida.clampedOrbit_cont A hd hρ hs (g:K)
  have ha := MZYosida.clampedOrbit_cont A hd hρ hs (A g)
  have hqc : Continuous (fun s => (q s:H)) := continuous_subtype_val.comp hq
  have hac : Continuous (fun s => (a s:H)) := continuous_subtype_val.comp ha
  have hvc : Continuous v :=
    R.continuous.comp ((continuous_const.smul hqc).sub hac)
  have hrc : Continuous r := hvc.sub hqc
  have hgra (t : ℝ) (ht : 0≤t) : (q t,a t) ∈ graph K R ρ := by
    rw [←hAg]
    change (q t, a t) ∈ A.graph
    dsimp only [q,a]
    rw [MZYosida.clampedOrbit_agree A hd hρ hs _ ht,
      MZYosida.clampedOrbit_agree A hd hρ hs _ ht]
    let k := MZYosida.shift A ρ g
    have hk := MZYosida.res_graph A hd hρ hs (MZYosida.limitS A hd hρ hs t k)
    rw [← MZYosida.limitS_commute_res A hd hρ hs ht k,
      MZYosida.res_shift A hd hρ hs g] at hk
    have hval : (ρ:ℝ) • MZYosida.limitS A hd hρ hs t (g:K) -
          MZYosida.limitS A hd hρ hs t k = MZYosida.limitS A hd hρ hs t (A g) := by
      change _ - MZYosida.limitS A hd hρ hs t (MZYosida.shift A ρ g) = _
      rw [MZYosida.shift_apply,map_sub, (MZYosida.limitS A hd hρ hs t).map_smul_of_tower,sub_sub_cancel]
    rwa [hval] at hk
  have hv (t : ℝ) (ht : 0≤t) : Q K (v t)=q t := hiddenLift_projection K R ρ (hgra t ht)
  refine ⟨r,hrc,fun t ht => ?_,?_⟩
  · simpa only [hv t ht] using remainder_in_perp K (v t)
  · intro t ht
    change (MZRaw.prim (fun s => (q s:H)+r s) t,(q t:H)-(g:H)+(ρ:ℂ) • MZRaw.prim r t) ∈ L.graph
    have hai : MZRaw.prim (fun s => (a s:H)) t = (q t:H)-(g:H) := by
      have he := MZYosida.classical_integrated_original A hd hρ hs g ht
      rw [← MZYosida.clampedOrbit_agree A hd hρ hs _ ht,
        ← MZYosida.clampedPrim_agree A hd hρ hs _ ht] at he
      change (∫ s in 0..t,K.subtypeL (a s))=(q t:H)-(g:H)
      rw [K.subtypeL.intervalIntegral_comp_comm (ha.intervalIntegrable _ _)]
      exact (congrArg (fun x : K => (x:H)) he).symm
    by_cases hz : t=0
    · subst t
      have hq0 : q 0=(g:K) :=
        (MZYosida.clampedOrbit_agree A hd hρ hs _ le_rfl).trans (MZYosida.limitS_zero A hd hρ hs _)
      simp [MZRaw.prim,hq0]
    have he : MZRaw.prim (fun s => (a s:H)+(ρ:ℂ) • r s) t =
        (q t:H)-(g:H)+(ρ:ℂ) • MZRaw.prim r t := by
      unfold MZRaw.prim
      rw [intervalIntegral.integral_add (hac.intervalIntegrable _ _)
        ((continuous_const.smul hrc).intervalIntegrable _ _),intervalIntegral.integral_smul]
      change MZRaw.prim (fun s => (a s:H)) t+_ = _
      rw [hai]
    rw [←he]
    exact MZRawDyson.graph_interval_integral L.graph hLc (lt_of_le_of_ne ht (Ne.symm hz))
      (fun s => (q s:H)+r s) (fun s => (a s:H)+(ρ:ℂ) • r s)
      ((hqc.add hrc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hac.add (continuous_const.smul hrc)).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
        have hp := hiddenLift_original_graph K L R ρ hR (q s) (a s)
        change (v s,(a s:H)+(ρ:ℂ) • r s) ∈ L.graph at hp
        convert hp using 1
        change ((q s:H)+r s,_)=(v s,_)
        congr 1
        dsimp [r]; abel)

end MZFeedbackUnrestricted
