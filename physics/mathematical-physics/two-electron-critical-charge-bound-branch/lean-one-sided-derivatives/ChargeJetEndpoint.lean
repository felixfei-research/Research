import ChargeFiniteJetError
import Mathlib.Analysis.Calculus.FDeriv.Extend
open Set Filter Topology Metric Finset
open scoped ContDiff
namespace CriticalChargeJets

noncomputable def endpointJet (e : ℕ→ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else (k.factorial:ℝ)*e k

noncomputable def extendedJet (E : ℝ→ℝ) (e : ℕ→ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x=0 then endpointJet e k else iteratedDeriv k E x

theorem jetPolynomial_continuous (e : ℕ→ℝ) (n k : ℕ) :
    Continuous (iteratedDeriv k (physicalJetPolynomial e n)) := by
  have hh : ContDiff ℝ ∞ (physicalJetPolynomial e n) := by
    have hs : ContDiff ℂ ∞ (fun z => Quasimode.Λ (fun j => (e j:ℂ)) z n) := by
      unfold Quasimode.Λ
      fun_prop
    exact Complex.reCLM.contDiff.comp ((hs.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  exact hh.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)

theorem jetPolynomial_zero (e : ℕ→ℝ) {n k : ℕ} (h : k≤n) :
    iteratedDeriv k (physicalJetPolynomial e n) 0 = endpointJet e k := by
  have hf := real_part_iterate (physicalJetPolynomial_analytic e n (0:ℝ)) k
  change iteratedDeriv k (physicalJetPolynomial e n) 0 =
    (iteratedDeriv k (fun z=>Quasimode.Λ (fun j=>(e j:ℂ)) z n) ((0:ℝ):ℂ)).re at hf
  rw [hf,Complex.ofReal_zero,polynomial_exact_zero_jet (fun j=>(e j:ℂ)) h]
  by_cases hk : k=0
  · simp [endpointJet,hk]
  · simp [endpointJet,hk,Complex.mul_re]

theorem right_jet_limit (E : ℝ→ℝ) (e : ℕ→ℝ) (k : ℕ)
    (H : ∃ C≥0, ∀ᶠ x : ℝ in 𝓝[>] 0,
      |iteratedDeriv k E x-iteratedDeriv k (physicalJetPolynomial e k) x|≤C*x^(k+1-k)) :
    Tendsto (iteratedDeriv k E) (𝓝[>] 0) (𝓝 (endpointJet e k)) := by
  obtain ⟨C,hC,h⟩ := H
  have h0 : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.const_mul C
  have hz := squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (by simpa only [show k+1-k=1 by omega,pow_one] using h) h0
  have hErr : Tendsto (fun x=>iteratedDeriv k E x-iteratedDeriv k (physicalJetPolynomial e k) x)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hz)
  have hP := (jetPolynomial_continuous e k k).continuousAt (x := 0) |>.tendsto
  rw [jetPolynomial_zero e le_rfl] at hP
  have hR := hErr.add (hP.mono_left nhdsWithin_le_nhds)
  simpa only [sub_add_cancel,zero_add] using hR

theorem extended_jet_derivative {E : ℝ→ℝ} {e : ℕ→ℝ} {r : ℝ} (hr : 0<r)
    (hDiff : ∀ k x, x∈Ioo 0 r → DifferentiableAt ℝ (iteratedDeriv k E) x)
    (hLim : ∀ k, Tendsto (iteratedDeriv k E) (𝓝[>] 0) (𝓝 (endpointJet e k)))
    (k : ℕ) {x : ℝ} (hx : x∈Ico 0 r) :
    HasDerivWithinAt (extendedJet E e k) (extendedJet E e (k+1) x) (Ico 0 r) x := by
  have hEqAt (j : ℕ) {x : ℝ} (hx : x≠0) :
      iteratedDeriv j E =ᶠ[𝓝 x] extendedJet E e j := by
    have hne : ∀ᶠ y : ℝ in 𝓝 x, y≠0 :=
      isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx
    exact hne.mono fun y hy => (if_neg hy).symm
  by_cases hx0 : x=0
  · subst x
    have hf : Tendsto (extendedJet E e k) (𝓝[>] 0) (𝓝 (endpointJet e k)) :=
      (hLim k).congr' (eventually_mem_nhdsWithin.mono (fun y (hy : y∈Ioi (0:ℝ)) =>
        (if_neg hy.ne').symm))
    have hc : ContinuousWithinAt (extendedJet E e k) (Ioo 0 r) 0 := by
      change Tendsto _ _ (𝓝 (extendedJet E e k 0))
      rw [extendedJet,if_pos rfl]
      exact hf.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    have hdiff : DifferentiableOn ℝ (extendedJet E e k) (Ioo 0 r) := fun x hx =>
      ((hDiff k x hx).congr_of_eventuallyEq (hEqAt k hx.1.ne').symm).differentiableWithinAt
    have hder : Tendsto (deriv (extendedJet E e k)) (𝓝[>] 0) (𝓝 (endpointJet e (k+1))) := by
      apply (hLim (k+1)).congr'
      filter_upwards [Ioo_mem_nhdsGT hr] with y hy
      rw [iteratedDeriv_succ]
      exact (hEqAt k hy.1.ne').deriv_eq
    have hh := hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hc (Ioo_mem_nhdsGT hr) hder
    simpa [extendedJet] using hh.mono (Ico_subset_Ici_self (a := (0:ℝ)) (b := r))
  · have hxp : x∈Ioo 0 r := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),hx.2⟩
    have hD := (hDiff k x hxp).hasDerivAt.congr_of_eventuallyEq (hEqAt k hx0).symm
    rw [extendedJet,if_neg hx0,iteratedDeriv_succ]
    exact hD.hasDerivWithinAt

theorem smooth_with_right_jet {E : ℝ→ℝ} {e : ℕ→ℝ} {r : ℝ} (hr : 0<r)
    (h0 : E 0=0)
    (hDiff : ∀ k x, x∈Ioo 0 r → DifferentiableAt ℝ (iteratedDeriv k E) x)
    (hLim : ∀ k, Tendsto (iteratedDeriv k E) (𝓝[>] 0) (𝓝 (endpointJet e k))) :
    ContDiffOn ℝ ∞ E (Ico 0 r) ∧ ∀ k, iteratedDerivWithin k E (Ico 0 r) 0 = endpointJet e k := by
  let S := Ico (0:ℝ) r
  have hUnique : UniqueDiffOn ℝ S := uniqueDiffOn_Ico _ _
  have hx0 : (0:ℝ)∈S := ⟨le_rfl,hr⟩
  have hExt0 : extendedJet E e 0 = E := by
    funext x
    by_cases hx : x=0
    · subst x; simp [extendedJet,endpointJet,h0]
    · simp [extendedJet,hx]
  have hD (j : ℕ) (x : ℝ) (hx : x∈S) :=
    extended_jet_derivative hr hDiff hLim j hx
  have hh (m : ℕ) : ∀ j : ℕ, ContDiffOn ℝ m (extendedJet E e j) S := by
    induction m with
    | zero =>
      intro j
      exact contDiffOn_zero.2 fun x hx => (hD j x hx).continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hUnique]
      refine ⟨fun x hx => (hD j x hx).differentiableWithinAt,by simp,?_⟩
      exact (ih (j+1)).congr (fun x hx => (hD j x hx).derivWithin (hUnique x hx))
  have hExt (k : ℕ) : EqOn (iteratedDerivWithin k E S) (extendedJet E e k) S := by
    induction k with
    | zero => simp [hExt0,EqOn]
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      have hd := (hD k x hx).congr ih (ih hx)
      exact hd.derivWithin (hUnique x hx)
  refine ⟨?_,fun k => (hExt k hx0).trans (by simp [extendedJet])⟩
  rw [contDiffOn_infty]
  intro n
  simpa [hExt0] using hh n 0
end CriticalChargeJets
