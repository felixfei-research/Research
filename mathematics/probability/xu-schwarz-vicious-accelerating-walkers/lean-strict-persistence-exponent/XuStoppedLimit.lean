import XuStoppedPaths
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace XuSchwarz
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def survivesTo (x v : Walkers N) (B : ℝ→Walkers N) (s : ℝ) : Prop :=
  ∀ t∈Icc 0 s,StrictMono (lampertiX x v B t)

noncomputable def killedTerminal (h : ℝ×ℝ→ℝ) (x v : Walkers N)
    (B : ℝ→Walkers N) (s : ℝ) : ℝ := by
  classical
  exact if survivesTo x v B s then
    thirdProduct h (lampertiX x v B s) (lampertiV v B s) else 0

theorem product_at_terminal {h : ℝ×ℝ→ℝ} (hzero : ∀ u≤0,h (0,u)=0)
    (x v : Walkers N) (B : ℝ→Walkers N) (hB : ∀ i,Continuous (fun t=>B t i))
    {s T : ℝ} (hT : 0<T)
    (hStay : survivesTo x v B s → T=s)
    (hBefore : ∀ t∈Ioo 0 T,StrictMono (lampertiX x v B t))
    (hHit : ¬survivesTo x v B s→∃ i j : Fin N,i<j ∧ lampertiX x v B T j=lampertiX x v B T i) :
    Real.exp (pairCountExponent N*T)*thirdProduct h (lampertiX x v B T) (lampertiV v B T)=
      Real.exp (pairCountExponent N*s)*killedTerminal h x v B s := by
  classical
  unfold killedTerminal
  split_ifs with hs
  · rw [hStay hs]
  · rcases hHit hs with ⟨i,j,hij,hij0⟩
    have hvel := first_contact_velocity_nonpos hT hij0
      (fun t ht=>hBefore t ht hij) (actual_lamperti_position_derivative x v B hB T)
    rw [boundary_third_product_zero h _ _ hij hij0 hvel hzero,mul_zero,mul_zero]

theorem actual_lamperti_paths_continuous (x v : Walkers N) (B : ℝ→Walkers N)
    (hB : ∀ i,Continuous (fun s=>B s i)) (i : Fin N) :
    Continuous (fun t=>lampertiX x v B t i) ∧ Continuous (fun t=>lampertiV v B t i) := by
  constructor
  · exact continuous_iff_continuousAt.2 (fun t=>(actual_lamperti_position_derivative x v B hB t i).continuousAt)
  · unfold lampertiV
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add ((hB i).comp (Real.continuous_exp.sub continuous_const)))

theorem stopped_product_pointwise (h : ℝ×ℝ→ℝ) (x v : Walkers N) (B : ℝ→Walkers N)
    (hB : ∀ i,Continuous (fun s=>B s i)) (hCont : ContinuousOn h {p | 0≤p.1})
    {T : ℝ} (Tn : ℕ→ℝ) (hTime : Tendsto Tn atTop (𝓝 T))
    (hOrder : ∀ n,StrictMono (lampertiX x v B (Tn n)))
    (hWeakOrder : Monotone (lampertiX x v B T)) :
    Tendsto (fun n=>Real.exp (pairCountExponent N*Tn n)*
      thirdProduct h (lampertiX x v B (Tn n)) (lampertiV v B (Tn n))) atTop
      (𝓝 (Real.exp (pairCountExponent N*T)*
        thirdProduct h (lampertiX x v B T) (lampertiV v B T))) := by
  have hH (p : AscPair N) (hp : p∈ascPairs N) :
      Tendsto (fun n=>h (lampertiX x v B (Tn n) p.2-lampertiX x v B (Tn n) p.1,
        lampertiV v B (Tn n) p.2-lampertiV v B (Tn n) p.1)) atTop
       (𝓝 (h (lampertiX x v B T p.2-lampertiX x v B T p.1,
         lampertiV v B T p.2-lampertiV v B T p.1))) := by
    have hlt := (Finset.mem_filter.mp hp).2
    let g : ℝ→ℝ×ℝ := fun t=>(lampertiX x v B t p.2-lampertiX x v B t p.1,
        lampertiV v B t p.2-lampertiV v B t p.1)
    have hg : Continuous g :=
      (((actual_lamperti_paths_continuous x v B hB p.2).1.sub
        (actual_lamperti_paths_continuous x v B hB p.1).1)).prodMk
      (((actual_lamperti_paths_continuous x v B hB p.2).2.sub
        (actual_lamperti_paths_continuous x v B hB p.1).2))
    refine (hCont (g T) (sub_nonneg.mpr (hWeakOrder hlt.le))).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hg.continuousAt.tendsto.comp hTime,.of_forall fun n=>sub_nonneg.mpr ((hOrder n hlt).le)⟩
  have hh := tendsto_finset_prod _ hH
  unfold thirdProduct
  exact (Real.continuous_exp.continuousAt.tendsto.comp (hTime.const_mul (pairCountExponent N))).mul hh

theorem actual_stopped_expectation_converges
    (μ : Measure Ω) (h : ℝ×ℝ→ℝ) (x v : Walkers N) (B : Ω→ℝ→Walkers N)
    {s : ℝ} (hs : 0<s) (T : Ω→ℝ) (Tn : ℕ→Ω→ℝ)
    (hCont : ContinuousOn h {p | 0≤p.1}) (hzero : ∀ u≤0,h (0,u)=0)
    (hGrowth : ∃ C≥0,∃ k : ℕ,∀ a u,0≤a→|h (a,u)|≤C*(1+|a|+|u|)^k)
    (hPath : ∀ᵐ ω ∂μ, (∀ i, Continuous (fun t=> B ω t i)) ∧
      0<T ω ∧ (survivesTo x v (B ω) s→T ω=s) ∧
      (∀ t∈Ioo 0 (T ω), StrictMono (lampertiX x v (B ω) t)) ∧
      (¬survivesTo x v (B ω) s→∃ i j : Fin N,i<j ∧
        lampertiX x v (B ω) (T ω) j=lampertiX x v (B ω) (T ω) i) ∧
      Monotone (lampertiX x v (B ω) (T ω)) ∧
      Tendsto (fun n=>Tn n ω) atTop (𝓝 (T ω)) ∧
      (∀ n,0≤Tn n ω ∧ Tn n ω≤s ∧ StrictMono (lampertiX x v (B ω) (Tn n ω))))
    (hMeas : ∀ n,AEStronglyMeasurable (fun ω=>Real.exp (pairCountExponent N*Tn n ω)*
      thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω))) μ)
    (pathCap : Ω→ℝ)
    (hCap : ∀ᵐ ω ∂μ,0≤pathCap ω ∧ ∀ t∈Icc 0 s,∀ i,
      |lampertiX x v (B ω) t i|≤pathCap ω ∧ |lampertiV v (B ω) t i|≤pathCap ω)
    (hIntegrable : ∀ k : ℕ,Integrable (fun ω=>(1+4*pathCap ω)^k) μ) :
    Tendsto (fun n=>∫ ω,Real.exp (pairCountExponent N*Tn n ω)*
      thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω)) ∂μ)
      atTop (𝓝 (Real.exp (pairCountExponent N*s)*
        ∫ ω,killedTerminal h x v (B ω) s ∂μ)) := by
  obtain ⟨C,hC,k,hCk⟩ := hGrowth
  let m := (ascPairs N).card
  have hp : 0≤pairCountExponent N := by
    by_cases hN : 0<N
    · rw [←pair_count_degree hN]; positivity
    · have hn : N=0 := by omega
      simp [pairCountExponent,hn]
  let K := Real.exp (pairCountExponent N*s)*C^m
  let bound : Ω→ℝ := fun ω=>K*(1+4*pathCap ω)^(k*m)
  have hBound : ∀ n,∀ᵐ ω ∂μ, ‖Real.exp (pairCountExponent N*Tn n ω)*
        thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω))‖≤bound ω := by
    intro n
    filter_upwards [hPath,hCap] with ω H hCapa
    rcases H.2.2.2.2.2.2.2 n with ⟨ht0,hts,htm⟩
    let X := lampertiX x v (B ω) (Tn n ω)
    let Y := lampertiV v (B ω) (Tn n ω)
    have hPair (p : AscPair N) (hp : p∈ascPairs N) :
        |h (X p.2-X p.1,Y p.2-Y p.1)|≤C*(1+4*pathCap ω)^k := by
      have hl := (Finset.mem_filter.mp hp).2
      have hX : |X p.2-X p.1| ≤ 2*pathCap ω :=
        (abs_sub _ _).trans (by linarith [(hCapa.2 _ ⟨ht0,hts⟩ p.1).1,(hCapa.2 _ ⟨ht0,hts⟩ p.2).1])
      have hY : |Y p.2-Y p.1| ≤ 2*pathCap ω :=
        (abs_sub _ _).trans (by linarith [(hCapa.2 _ ⟨ht0,hts⟩ p.1).2,(hCapa.2 _ ⟨ht0,hts⟩ p.2).2])
      refine (hCk _ _ (sub_nonneg.mpr (htm hl).le)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
    have he : Real.exp (pairCountExponent N*Tn n ω)≤Real.exp (pairCountExponent N*s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts hp)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),thirdProduct,Finset.abs_prod]
    refine (mul_le_mul he (Finset.prod_le_prod (fun _ _=>abs_nonneg _) hPair)
      (by positivity) (Real.exp_pos _).le).trans_eq ?_
    simp only [bound,K,m,Finset.prod_const,mul_pow,pow_mul]
    ring
  have hLim : ∀ᵐ ω ∂μ,
      Tendsto (fun n=>Real.exp (pairCountExponent N*Tn n ω)*
        thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω))) atTop
      (𝓝 (Real.exp (pairCountExponent N*s)*killedTerminal h x v (B ω) s)) := by
    filter_upwards [hPath] with ω H
    rcases H with ⟨hB,hT,hStay,hBefore,hHit,hWeak,hTime,hStop⟩
    rw [←product_at_terminal hzero x v (B ω) hB hT hStay hBefore hHit]
    exact stopped_product_pointwise h x v (B ω) hB hCont _ hTime
      (fun n=>(hStop n).2.2) hWeak
  rw [←integral_const_mul]
  exact tendsto_integral_filter_of_dominated_convergence bound (.of_forall hMeas)
    (.of_forall hBound) ((hIntegrable _).const_mul K) hLim

end XuSchwarz
