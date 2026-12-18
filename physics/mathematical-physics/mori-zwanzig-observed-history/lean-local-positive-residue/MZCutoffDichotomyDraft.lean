import MZCutoffFastTailDraft
import MZCutoffFirstPassDraft

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private theorem integral_iterateWeight (q N t : ℝ) (n : ℕ) :
    (∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) =
      N*((q*t)^(n+1)/((n+1).factorial:ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => q*(N*((q*u)^n/(n.factorial:ℝ)))) t]
  simp only [sub_self,sub_zero,mul_pow]
  have e (u : ℝ) : q * (N * (q^n*u^n/(n.factorial:ℝ))) =
      (q*N*q^n/(n.factorial:ℝ))*u^n := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ']
  have hne : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

private theorem local_supremum_integrated {B C X : ℝ → Mat} (hB : Continuous B)
    (hC : ContinuousOn C (Ici 0)) (hX : ContinuousOn X (Ici 0))
    (h_eqC : ∀ t≥0, C t=1+forwardMatrix B C t)
    (h_eqX : ∀ t≥0, X t=1+forwardMatrix B X t) :
    ∀ t≥0, C t=X t := by
  intro T hT
  let δ := fun t => C t-X t
  have hcδ : ContinuousOn δ (Ici 0) := hC.sub hX
  have hd (t : ℝ) (ht : 0≤t) : δ t=forwardMatrix B δ t := by
    unfold δ
    rw [h_eqC t ht,h_eqX t ht]
    have hI (f : ℝ → Mat) (hf : ContinuousOn f (Ici 0)) :
        IntervalIntegrable (fun s => B s * f (t-s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      exact hB.continuousOn.mul
        (hf.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_nonneg.mpr hx.2))
    unfold forwardMatrix
    simp_rw [Matrix.mul_sub]
    rw [intervalIntegral.integral_sub (hI C hC) (hI X hX)]
    abel
  obtain ⟨p,hp,hM⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) (hB.norm.continuousOn)
  obtain ⟨v,hv,hN⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) ((hcδ.mono (fun s hs => hs.1)).norm)
  let M := ‖B p‖
  let N := ‖δ v‖
  let q := (Fintype.card I:ℝ)*M
  have hM₀ : 0≤M := norm_nonneg _
  have hN₀ : 0≤N := norm_nonneg _
  have hq : 0≤q := by positivity
  have hIter (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      ‖δ t‖≤ N*((q*t)^n/(n.factorial:ℝ)) := by
    induction n generalizing t with
    | zero => simpa using hN ht
    | succ n ih =>
      rw [hd t ht.1]
      unfold forwardMatrix
      calc
        _ ≤ ∫ s : ℝ in 0..t, ‖B s*δ (t-s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ))) := by
          rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((show Continuous (fun s : ℝ => q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) by
              fun_prop).intervalIntegrable 0 t).1
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs' : s∈Icc (0:ℝ) T := ⟨hs.1.le,hs.2.trans ht.2⟩
          have hu : t-s∈Icc (0:ℝ) T :=
            ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
          calc
            _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖δ (t-s)‖) := mat_norm_mul_dim _ _
            _ ≤ (Fintype.card I:ℝ)*(M*(N*((q*(t-s))^n/(n.factorial:ℝ)))) := by
              gcongr
              exacts [hM hs',ih _ hu]
            _ = _ := by dsimp [q]; ring
        _ = _ := integral_iterateWeight q N t n
  have hL : Tendsto (fun n : ℕ => N*((q*T)^n/(n.factorial:ℝ))) atTop (𝓝 0) :=
    ((Real.summable_pow_div_factorial (q*T)).mul_left N).tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in (atTop : Filter ℕ), ‖δ T‖≤N*((q*T)^n/(n.factorial:ℝ)) :=
    Eventually.of_forall fun n : ℕ => hIter n T ⟨hT,le_rfl⟩
  have ha : ‖δ T‖≤0 :=
    (isClosed_Ici (a := ‖δ T‖)).mem_of_tendsto hL hev
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))

theorem sharp_cutoff_integrated_solution_unique {K C X : ℝ → Mat}
    (D : Mat) (τ : ℝ) (hK : Continuous K)
    (hC : ContinuousOn C (Ici 0)) (hX : ContinuousOn X (Ici 0))
    (hc : ∀ t≥0,C t=1+forwardMatrix (cutoffIntegratedKernel K D τ) C t)
    (hx : ∀ t≥0,X t=1+forwardMatrix (cutoffIntegratedKernel K D τ) X t) :
    ∀ t≥0,C t=X t := by
  have hB : Continuous (cutoffIntegratedKernel K D τ) := by
    unfold cutoffIntegratedKernel
    exact continuous_const.sub ((intervalIntegral.continuous_primitive
      (fun a b => hK.intervalIntegrable a b) 0).comp (continuous_id.min continuous_const))
  exact local_supremum_integrated hB hC hX hc hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

/-- The actual raw sharp cutoff converges uniformly exactly in the no-pole case.
Both directions use one observed memory kernel and the same unique integrated
cutoff response at each cutoff time. -/
theorem observed_sharp_cutoff_iff_no_poles (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (K : ℝ → Mat) (F : ℝ → ℝ → Mat),
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      Continuous K ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      (∀ τ≥0, ContinuousOn (F τ) (Ici 0) ∧ F τ 0=1 ∧
        (∀ t≥0,F τ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) (F τ) t) ∧
        ∀ X : ℝ → Mat, ContinuousOn X (Ici 0) →
          (∀ t≥0,X t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) X t) →
          ∀ t≥0,X t=F τ t) ∧
      ((∀ ε>0,∃ T≥0,∀ τ≥T,∀ t≥0,‖F τ t-C 0 t‖<ε) ↔ ¬ P.Nonempty) := by
  classical
  obtain ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,hExist⟩ :=
    observed_memory_sharp_cutoff_variation U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  let F := fun τ : ℝ => if h : 0≤τ then Classical.choose (hExist τ h) else fun _ => (1:Mat)
  have hSel (τ : ℝ) (ht : 0≤τ) :
      ContinuousOn (F τ) (Ici 0) ∧ F τ 0=1 ∧
      (∀ t≥0,F τ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) (F τ) t) ∧
      (∀ t≥0,F τ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) (F τ) t) ∧
      ∀ t∈Icc (0:ℝ) τ,F τ t=C 0 t := by
    simpa only [F,dif_pos ht] using Classical.choose_spec (hExist τ ht)
  have hCmat : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  have hγ : 0<γ := hγ₀.trans hgap
  let MC := M 0+‖(1:Mat)‖
  have hMC : 0≤MC := add_nonneg (hM 0) (norm_nonneg _)
  have hBound (a : ℝ) (haγ : a≤γ) (t : ℝ) (ht : 0≤t) : ‖C 0 t‖≤MC*Real.exp (-a*t) := by
    by_cases hz : t=0
    · subst t
      rw [hC0',mul_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_left (hM 0)
    · have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
      have hB : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
        (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
          (fun i j => hdec 0 (by decide) i j t hp)
      exact hB.trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg (1:Mat)))
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr haγ) ht]))
        (Real.exp_nonneg _) hMC)
  refine ⟨P,K,F,hP,hK,hSym,?_,?_⟩
  · intro τ ht
    obtain ⟨hcont',hinit,hint,hvar,hag⟩ := hSel τ ht
    exact ⟨hcont',hinit,hint,fun X hX heq =>
      sharp_cutoff_integrated_solution_unique (C 1 0) τ hK hX hcont' heq hint⟩
  constructor
  · intro hup hp
    have hR (p : P) : R p 0≠0 := by
      intro hzero
      have hRange := (hPSD p).2
      have hinj : Function.Injective (actualG U J p.val).mulVec := by
        intro a b hab
        apply sub_eq_zero.mp
        have hh : a-b∈{u | (actualG U J p.val).mulVec u=0} := by
          change (actualG U J p.val).mulVec (a-b)=0
          rw [Matrix.mulVec_sub,hab,sub_self]
        rw [←hRange] at hh
        obtain ⟨v,hv⟩ := hh
        rwa [hzero,Matrix.zero_mulVec,eq_comm] at hv
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
        ((hP p.val).mp p.property).2
    have hCb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖C 0 t‖≤MC := by
      simpa using hBound 0 hγ.le t ht.1
    obtain ⟨ε,hε,T,hT⟩ := actual_persistent_cutoff_obstruction P hp (fun p => R p 0)
      hR (fun p => ((hP p.val).mp p.property).1) hC0' hCmat hK hKf hmode
      A (η/2) MC 1 hA (by positivity) hMC zero_lt_one hCb
      (fun t ht => by simpa only [neg_div] using hKb t ht)
    obtain ⟨T',hT',hup⟩ := hup ε hε
    let τ := max T T'
    have ht : 0≤τ := hT'.trans (le_max_right _ _)
    obtain ⟨hc,hinit,hint,hvar,hag⟩ := hSel τ ht
    obtain ⟨s,hs,hlo⟩ := hT τ (le_max_left _ _) (F τ) hc hvar hag
    exact (not_lt_of_ge hlo) (hup τ (le_max_right _ _) _ (add_nonneg ht hs.1))
  · intro hnp ε hε
    have hEmpty : IsEmpty P := ⟨fun p => hnp ⟨p.val,p.property⟩⟩
    let a := min γ (η/4)
    have ha : 0<a := lt_min hγ (by linarith)
    have hag : a≤γ := min_le_left _ _
    have haη : 2*a≤η/2 := by have H : a≤η/4 := min_le_right _ _; linarith
    have hFast (t : ℝ) (ht : 0<t) : ‖K t‖≤A*Real.exp (-(2*a)*t) := by
      have hz : purePoleTerms P (fun p => R p 0) t=0 := by simp [purePoleTerms]
      rw [hmode,hz,zero_add]
      exact (hKb t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg (sub_nonneg.mpr haη) ht.le])) hA)
    let Q := (Fintype.card I:ℝ)^2*MC*A*(4/a^2)
    have hQ : 0≤Q := by positivity
    have hLim : Tendsto (fun τ : ℝ => Q*Real.exp (-a*τ)) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id)
      simpa [Function.comp_def,neg_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => Q) atTop (𝓝 Q)).mul hh
    have hMaj : Tendsto (fun τ : ℝ => (2*MC)*(Q*Real.exp (-a*τ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2*MC) atTop (𝓝 (2*MC))).mul hLim
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((hLim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).and
      (hMaj.eventually_lt_const hε))
    refine ⟨max 0 T,le_max_left _ _,?_⟩
    intro τ hτ t ht
    have hτ0 := (le_max_left _ _).trans hτ
    have ⟨hsmall,hεsmall⟩ := hT τ ((le_max_right _ _).trans hτ)
    obtain ⟨hc,hinit,hint,hvar,hagree⟩ := hSel τ hτ0
    let q := Q*Real.exp (-a*τ)
    have hb : ‖F τ t-C 0 t‖≤MC*q/(1-q) :=
      actual_fast_tail_uniform_bound hτ0 ha hMC hA (hBound a hag) hFast hc hvar (by linarith) t ht
    have hq₀ : 0≤q := by positivity
    have hden : 0<1-q := by linarith
    have hUp : MC*q/(1-q)≤(2*MC)*q := (div_le_iff₀ hden).mpr (by
      have hh : 0≤(MC*q)*(1-2*q) := mul_nonneg (mul_nonneg hMC hq₀) (by linarith)
      nlinarith)
    exact hb.trans_lt (hUp.trans_lt hεsmall)

#print axioms observed_sharp_cutoff_iff_no_poles
end MZResidue
