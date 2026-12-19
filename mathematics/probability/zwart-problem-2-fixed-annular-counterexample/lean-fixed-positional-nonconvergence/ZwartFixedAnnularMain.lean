import ZwartMainPhysics
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {Ω PE LE W : Type*} [MeasurableSpace Ω] [MeasurableSpace PE] [MeasurableSpace LE]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [HasOuterApproxClosed W]
variable {Residual : Type}

def empty_observe (windows : (ℕ→Bool)→ℕ→ℕ→ℝ→Measure W) (policy : ℕ→Bool)
    (j : ℕ) (F : W→ᵇ ℝ) (n : ℕ) (T : ℝ) := ∫ x,F x ∂windows policy j n T

/-- A fixed PS/LCFS table defeats local-J1 convergence. The inputs named
in this statement are the original pure FCLTs, independent marked replay,
Poisson excursion block SLLNs, hit-conditioned roughness, and reset,
and the usual continuous-limit implication for shifted J1 windows. -/
theorem actual_fixed_positional_annular_nonconvergence
    {α : ℝ} (hα : 1<α) (hα2 : α<2)
    (P : Measure PE) (L : Measure LE) [SFinite P] [SFinite L]
    (pValue : PE→ℝ→ℝ) (pζ : PE→ℝ) (lζ : LE→ℝ)
    (pWin : ℕ→PE×ℝ→W) (lWin : ℕ→LE×ℝ→W) (read : W→ℝ→ℝ) (lo hi : W→ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hpζ : Measurable pζ) (hlζ : Measurable lζ)
    (hpW : ∀ j, Measurable (pWin j)) (hlW : ∀ j, Measurable (lWin j))
    (hMeanP0 : meanDuration P pζ≠0) (hMeanPT : meanDuration P pζ≠⊤)
    (hMeanLT : meanDuration L lζ≠⊤)
    (hRead : ∀ j e s v, v∈Icc 0 1 → read (pWin j (e,s)) v=pValue e (s+smallBand j*v))
    (hExtrema : ∀ w a b, (∀ v∈Icc 0 1,a≤read w v ∧ read w v≤b) → a≤lo w ∧ hi w≤b)
    (hBorel : ∀ j, MeasurableSet (bandEvent (separatingExponent α) read lo hi j))
    (PSHit : ∀ β>(α-1)/2, ∃ hit A, MeasurableSet A ∧ 0<((P hit)⁻¹ • P.restrict hit) A ∧
      A∩hit⊆roughExcursion β pValue pζ)
    (LCFSRegular : ∀ β<(α-1)/α, ∀ j, ∀ᵐ e ∂L, ∀ s, (e,s)∈allowedStarts lζ (smallBand j) →
      HolderAround β (read (lWin j (e,s))) (Icc 0 1))
    (law : ℕ→PhysicalMarkedLaw (R:=Residual) (queueScale α) W)
    (hPhysicalRender : ∀ j n θ xs q, q∈xs →
      lo ((law j).rendering n θ xs) ≤ (q.length:ℝ)/queueScale α n ∧
      (q.length:ℝ)/queueScale α n ≤ hi ((law j).rendering n θ xs))
    (emptyWindows : (ℕ→Bool)→ℕ→ℕ→ℝ→Measure W)
    (νP νL : Measure Ω) (hνP : IsProbabilityMeasure νP) (hνL : IsProbabilityMeasure νL)
    (limitP limitL : ℕ→ℝ×Ω→W)
    (hPureP : ∀ j (F : W→ᵇ ℝ),
      PureQueueWindowInputs ⟨νP,hνP,limitP j,P,pζ,smallBand j,pWin j⟩ F
        (stationary_window_expectation (queueScale α) (law j) F (fun _=>true))
        (empty_observe emptyWindows (fun _=>true) j F))
    (hPureL : ∀ j (F : W→ᵇ ℝ),
      PureQueueWindowInputs ⟨νL,hνL,limitL j,L,lζ,smallBand j,lWin j⟩ F
        (stationary_window_expectation (queueScale α) (law j) F (fun _=>false))
        (empty_observe emptyWindows (fun _=>false) j F))
    (hReset : ∀ policy j (F : W→ᵇ ℝ),
      LateReset (stationary_window_expectation (queueScale α) (law j) F policy)
        (empty_observe emptyWindows policy j F))
    (LocalJ1Convergence : (ℕ→Bool)→Prop)
    (hJ1 : ∀ policy, LocalJ1Convergence policy →
      ∀ j (F : W→ᵇ ℝ) T, 0≤T → ∃ z,
        Tendsto (fun n=>empty_observe emptyWindows policy j F n T) atTop (𝓝 z)) :
    ∃ fixedPolicy : ℕ→Bool, ¬LocalJ1Convergence fixedPolicy := by
  let r := queueScale α
  let hr : Tendsto r atTop atTop := scale_diverges hα
  obtain ⟨hβL,hβR⟩ := exponent_window hα hα2
  obtain ⟨hit,A,hA,hHit,hOn⟩ := PSHit _ hβL
  have hRough := roughness_from_hit_conditioning P hit A _ hA hHit hOn
  obtain ⟨j,F,hBand,hDistinct⟩ := actual_excursion_window_distinction (separatingExponent α)
    P L pValue pζ lζ pWin lWin read lo hi hlo hhi hpζ hlζ hpW hlW hMeanP0 hMeanPT hMeanLT
    hRead hExtrema hBorel hRough (LCFSRegular _ hβR)
  let pData : PureWindowData W Ω PE := ⟨νP,hνP,limitP j,P,pζ,smallBand j,pWin j⟩
  let lData : PureWindowData W Ω LE := ⟨νL,hνL,limitL j,L,lζ,smallBand j,lWin j⟩
  letI : SFinite pData.excursions := inferInstanceAs (SFinite P)
  letI : SFinite lData.excursions := inferInstanceAs (SFinite L)
  have hPS := pure_queue_window_limit pData F _ _ (hPureP j F)
  have hLCFS := pure_queue_window_limit lData F _ _ (hPureL j F)
  let fixed := oneFixedPolicy r hr
  have ha : 0<smallBand j/2 := by unfold smallBand; positivity
  obtain ⟨hPE,hLO⟩ := actual_mixed_distinct_limits r hr (law j) lo hi (smallBand j/2)
    (largeBand j+1) ha (hPhysicalRender j) F hBand hPS hLCFS
  let a := fun n=>subseq r hr (2*n)
  let b := fun n=>subseq r hr (2*n+1)
  have hsa : Tendsto a atTop atTop :=
    (strictMono_nat_of_lt_succ (sub_lt_next r hr)).tendsto_atTop.comp
      (strictMono_nat_of_lt_succ (fun _=>by omega)).tendsto_atTop
  have hsb : Tendsto b atTop atTop :=
    (strictMono_nat_of_lt_succ (sub_lt_next r hr)).tendsto_atTop.comp
      (strictMono_nat_of_lt_succ (fun _=>by omega)).tendsto_atTop
  let S := stationary_window_expectation r (law j) F fixed
  have hneg := no_convergent_empty_windows_of_two_subseq S (empty_observe emptyWindows fixed j F)
    a b hsa hsb _ _ hDistinct hPE hLO (hReset fixed j F)
  exact ⟨fixed,fun hh => hneg (hJ1 fixed hh j F)⟩
end
end ZwartFixed
