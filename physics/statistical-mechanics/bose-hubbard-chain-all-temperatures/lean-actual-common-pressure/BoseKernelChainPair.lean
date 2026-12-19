import BoseKernelIterates

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical
variable {A : Type*} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]

theorem positiveKernelIterate_ae_congr (k l : A×A → ℝ≥0∞) (hkl : k =ᵐ[m.prod m] l)
    (f g : A → ℝ≥0∞) (hfg : f =ᵐ[m] g) (n : ℕ) :
    positiveKernelIterate m k f n =ᵐ[m] positiveKernelIterate m l g n := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    filter_upwards [Measure.ae_ae_of_ae_prod hkl] with a ha
    rw [positiveKernelIterate,positiveKernelIterate]
    apply lintegral_congr_ae
    filter_upwards [ha,ih] with b hb h
    rw [hb,h]

theorem kernel_powers_linear_chain_raw (K : HistL2 (m.prod m)) (f g : HistL2 m)
    (k : A×A → ℝ) (hk : Measurable k) (hKr : k =ᵐ[m.prod m] K)
    (hn : ∀ z, 0 ≤ k z) (hf : ∀ᵐ a ∂m, 0 ≤ f a) (hg : ∀ᵐ a ∂m, 0 ≤ g a)
    (kr : A×A → ℝ≥0∞) (Fr Gr : A → ℝ≥0∞)
    (hkr : Measurable kr) (hFr : Measurable Fr) (hGr : Measurable Gr)
    (hK : kr =ᵐ[m.prod m] fun z => ENNReal.ofReal (k z))
    (hF : Fr =ᵐ[m] fun a => ENNReal.ofReal (f a))
    (hG : Gr =ᵐ[m] fun a => ENNReal.ofReal (g a))
    (n : ℕ) :
    (∫⁻ H : Fin (n+1) → A, Gr (H 0) * (∏ i : Fin n, kr (H i.castSucc,H i.succ)) * Fr (H (Fin.last n))
      ∂(Measure.pi fun _ => m)) =
        ENNReal.ofReal ⟪((actualKernelTransfer m K)^n) f,g⟫_ℝ := by
  let u := ((actualKernelTransfer m K)^n) f
  have hu := kernel_powers_positive_formula m K f k hk hKr hn hf Fr hF n
  have hge := positiveKernelIterate_ae_congr m kr (fun z => ENNReal.ofReal (k z)) hK Fr Fr (ae_eq_refl _) n
  have hp : ∀ᵐ a ∂m, 0 ≤ u a ∧ ENNReal.ofReal (u a) = positiveKernelIterate m kr Fr n a := by
    filter_upwards [hu,hge] with a ha hb
    exact ⟨ha.1,ha.2.trans hb.symm⟩
  have hR : ENNReal.ofReal ⟪u,g⟫_ℝ =
      ∫⁻ a, Gr a * positiveKernelIterate m kr Fr n a ∂m := by
    rw [L2.inner_def]
    have hi := L2.integrable_inner (𝕜:=ℝ) u g
    have hh : ∀ᵐ a ∂m, 0 ≤ ⟪u a,g a⟫_ℝ := by
      filter_upwards [hp,hg] with a ha hb
      exact mul_nonneg hb ha.1
    rw [ofReal_integral_eq_lintegral_ofReal hi hh]
    apply lintegral_congr_ae
    filter_upwards [hp,hg,hG] with a ha hb hc
    change ENNReal.ofReal (g a * u a) = _
    rw [ENNReal.ofReal_mul hb,ha.2,hc]
  rw [hR]
  let G : A × (Fin n → A) → ℝ≥0∞ := fun z => Gr z.1 * positiveKernelChainFrom kr Fr n z.1 z.2
  have hgm : Measurable G := (hGr.comp measurable_fst).mul (positiveKernelChainFrom_measurable kr Fr hkr hFr n)
  have hmap := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).lintegral_map_equiv G
    (MeasurableEquiv.piFinSuccAbove (fun _ => A) (0 : Fin (n+1)))
  change (∫⁻ z,G z ∂m.prod (Measure.pi fun _ : Fin n => m)) =
        (∫⁻ H,G (MeasurableEquiv.piFinSuccAbove (fun _ => A) (0 : Fin (n+1)) H)
          ∂(Measure.pi fun _ : Fin (n+1) => m)) at hmap
  simp_rw [finSucc_split_zero] at hmap
  calc
    _ = ∫⁻ H : Fin (n+1) → A, G (H 0, fun i => H i.succ) ∂(Measure.pi fun _ => m) := by
      apply lintegral_congr
      intro H
      unfold G
      rw [positiveKernelChainFrom_explicit, mul_assoc]
    _ = ∫⁻ z,G z ∂m.prod (Measure.pi fun _ : Fin n => m) := hmap.symm
    _ = _ := by
      rw [lintegral_prod G hgm.aemeasurable]
      apply lintegral_congr
      intro a
      have hm : Measurable (fun y : Fin n → A => positiveKernelChainFrom kr Fr n a y) :=
        (positiveKernelChainFrom_measurable kr Fr hkr hFr n).comp
          (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul (Gr a) hm).trans
        (congrArg ((Gr a) * ·) (positiveKernelChainFrom_integral m kr Fr hkr hFr n a))

#print axioms kernel_powers_linear_chain_raw
end BoseTransfer
