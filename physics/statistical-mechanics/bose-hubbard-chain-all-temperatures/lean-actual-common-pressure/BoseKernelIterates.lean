import BoseKernelFubini

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical
variable {A : Type*} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]

def positiveKernelIterate (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞) : ℕ → A → ℝ≥0∞
  | 0 => f
  | n+1 => fun x => ∫⁻ y, k (x,y) * positiveKernelIterate k f n y ∂m

theorem positiveKernelIterate_measurable (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f) (n : ℕ) :
    Measurable (positiveKernelIterate m k f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ((hk.mul (ih.comp measurable_snd))).lintegral_prod_right'

theorem kernel_powers_positive_formula (K : HistL2 (m.prod m)) (f : HistL2 m)
    (k : A×A → ℝ) (hk : Measurable k) (hKr : k =ᵐ[m.prod m] K)
    (hn : ∀ z, 0 ≤ k z) (hf : ∀ᵐ a ∂m, 0 ≤ f a)
    (F : A → ℝ≥0∞) (hF : F =ᵐ[m] fun a => ENNReal.ofReal (f a))
    (n : ℕ) :
    ∀ᵐ a ∂m, 0 ≤ ((actualKernelTransfer m K)^n) f a ∧
      ENNReal.ofReal (((actualKernelTransfer m K)^n) f a) =
        positiveKernelIterate m (fun z => ENNReal.ofReal (k z)) F n a := by
  induction n with
  | zero =>
    filter_upwards [hf,hF] with a ha hfa
    simpa [positiveKernelIterate] using And.intro ha hfa.symm
  | succ n ih =>
    let T := actualKernelTransfer m K
    have hpow : T^(n+1) = T * T^n := pow_succ' _ _
    rw [hpow]
    have hi := actualKernelTransfer_positive_formula m K ((T^n) f) k hk hKr hn (ih.mono (fun _ h => h.1))
    filter_upwards [hi] with a ha
    refine ⟨ha.1,ha.2.trans ?_⟩
    change (∫⁻ b, ENNReal.ofReal (k (a,b)) * ENNReal.ofReal ((T^n) f b) ∂m) = _
    rw [positiveKernelIterate]
    apply lintegral_congr_ae
    filter_upwards [ih] with b hb
    rw [hb.2]

def positiveKernelChainFrom (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞) :
    (n : ℕ) → A → (Fin n → A) → ℝ≥0∞
  | 0, x, _ => f x
  | n+1, x, h => k (x,h 0) * positiveKernelChainFrom k f n (h 0) (fun i => h i.succ)

theorem positiveKernelChainFrom_measurable (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f) (n : ℕ) :
    Measurable fun z : A × (Fin n → A) => positiveKernelChainFrom k f n z.1 z.2 := by
  induction n with
  | zero => exact hf.comp measurable_fst
  | succ n ih =>
    have h0 : Measurable (fun z : A × (Fin (n+1) → A) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have htail : Measurable (fun z : A × (Fin (n+1) → A) => fun i : Fin n => z.2 i.succ) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact (hk.comp (measurable_fst.prodMk h0)).mul (ih.comp (h0.prodMk htail))

lemma finSucc_split_zero (n : ℕ) (z : Fin (n+1) → A) :
    MeasurableEquiv.piFinSuccAbove (fun _ => A) (0 : Fin (n+1)) z =
      (z 0,fun i => z i.succ) := by
  ext i <;> simp [MeasurableEquiv.piFinSuccAbove,Fin.tail]

theorem positiveKernelChainFrom_integral (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f) (n : ℕ) (a : A) :
    (∫⁻ H, positiveKernelChainFrom k f n a H ∂(Measure.pi fun _ : Fin n => m)) =
      positiveKernelIterate m k f n a := by
  induction n generalizing a with
  | zero => simp [positiveKernelChainFrom,positiveKernelIterate,Measure.pi_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => A) (0 : Fin (n+1))
    let g : A × (Fin n → A) → ℝ≥0∞ := fun z => k (a,z.1) * positiveKernelChainFrom k f n z.1 z.2
    have hg : Measurable g := (hk.comp (measurable_const.prodMk measurable_fst)).mul
      (positiveKernelChainFrom_measurable k f hk hf n)
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).lintegral_map_equiv g e
    change (∫⁻ z,g z ∂m.prod (Measure.pi fun _ : Fin n => m)) =
      (∫⁻ H,g (MeasurableEquiv.piFinSuccAbove (fun _ => A) (0 : Fin (n+1)) H)
        ∂(Measure.pi fun _ : Fin (n+1) => m)) at hE
    simp_rw [finSucc_split_zero] at hE
    change (∫⁻ H, g (H 0,fun i => H i.succ) ∂(Measure.pi fun _ : Fin (n+1) => m)) = _
    rw [← hE,lintegral_prod g hg.aemeasurable]
    simp only [g]
    have he (x : A) : (∫⁻ (y : Fin n → A), k (a,x) * positiveKernelChainFrom k f n x y
        ∂(Measure.pi fun _ => m)) = k (a,x) * positiveKernelIterate m k f n x := by
      have hm : Measurable (fun y : Fin n → A => positiveKernelChainFrom k f n x y) :=
        (positiveKernelChainFrom_measurable k f hk hf n).comp
          (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul (k (a,x)) hm).trans (congrArg ((k (a,x)) * ·) (ih x))
    simp_rw [he,positiveKernelIterate]

theorem positiveKernelChainFrom_explicit (k : A×A → ℝ≥0∞) (f : A → ℝ≥0∞) (n : ℕ)
    (H : Fin (n+1) → A) :
    positiveKernelChainFrom k f n (H 0) (fun i => H i.succ) =
      (∏ i : Fin n, k (H i.castSucc,H i.succ)) * f (H (Fin.last n)) := by
  induction n with
  | zero => simp [positiveKernelChainFrom]
  | succ n ih =>
    rw [positiveKernelChainFrom,Fin.prod_univ_succ,mul_assoc]
    have hh := ih (fun i => H i.succ)
    rw [hh]
    rfl

#print axioms kernel_powers_positive_formula
#print axioms positiveKernelChainFrom_integral
end BoseTransfer
