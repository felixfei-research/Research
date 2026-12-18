import GibbsUniformGap
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ

noncomputable def periodicGibbsFlow (f : A) (n : ℕ) (b : Block k) : ℝ :=
  cycExpectation (cyclicEnergy f (n:=n)) (fun u => sampleFlow (cyclicWindow u) b)
theorem periodicGibbsFlow_normalized (f : A) (n : ℕ) : Flow S T (periodicGibbsFlow f n) := by
  classical
  let N := n+k+1
  let E := cyclicEnergy f (n:=n)
  let Z := ∑ u, Real.exp (-E u)
  have hZ : 0 < Z := cycZ_pos E
  have hf (u : Fin N → Bool) : Flow S T (sampleFlow (cyclicWindow u)) :=
    periodic_sampleFlow (by dsimp [N]; omega) S T (cyclicWindow u) (cyclicWindow_compatible u)
  unfold periodicGibbsFlow cycExpectation
  refine ⟨?_,?_,?_⟩
  · intro b
    exact div_nonneg (Finset.sum_nonneg (fun u _ => mul_nonneg (Real.exp_pos _).le ((hf u).1 b))) hZ.le
  · rw [← Finset.sum_div,Finset.sum_comm]
    simp_rw [← Finset.mul_sum,fun u => (hf u).2.1,mul_one]
    exact div_self hZ.ne'
  · intro v
    have ho (z : Block k → Fin k → Bool) :
        outflow z (periodicGibbsFlow f n) v =
          (∑ u : Fin N → Bool, Real.exp (-E u)*outflow z (sampleFlow (cyclicWindow u)) v)/Z := by
      classical
      unfold outflow periodicGibbsFlow cycExpectation
      have he (b : Block k) :
          (if z b = v then (∑ u, Real.exp (-E u) * sampleFlow (cyclicWindow u) b) / Z else 0) =
            (∑ u, Real.exp (-E u) * (if z b=v then sampleFlow (cyclicWindow u) b else 0))/Z := by
        by_cases hh : z b=v <;> simp [hh]
      calc
        _ = (∑ b : Block k, (∑ u : Fin N→Bool, Real.exp (-E u)*
            (if z b=v then sampleFlow (cyclicWindow u) b else 0))/Z) :=
          Finset.sum_congr rfl (fun b _ => he b)
        _ = _ := by
          rw [← Finset.sum_div]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
    change outflow S (periodicGibbsFlow f n) v = outflow T (periodicGibbsFlow f n) v
    rw [ho,ho]
    simp_rw [fun u => (hf u).2.2 v]

theorem periodic_flow_energy_mean (f g : A) (n : ℕ) :
    mean (periodicGibbsFlow f n) g =
      cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy g (n:=n)) / ((n+k+1:ℕ):ℝ) := by
  classical
  unfold mean periodicGibbsFlow cycExpectation
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum]
  change (∑ u : Fin (n+k+1)→Bool, Real.exp (-cyclicEnergy f u) *
    mean (sampleFlow (cyclicWindow u)) g) / _ = _
  simp_rw [sampleFlow_mean]
  change (∑ u : Fin (n+k+1)→Bool, Real.exp (-cyclicEnergy f u) *
    (cyclicEnergy g u / ((n+k+1:ℕ):ℝ))) / _ = _
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  rw [div_right_comm]

theorem literal_thermal_target_minimizes (A₀ : A) (r : A) (hr : Flow S T r)
    (ls : ℕ → ℕ) (hls : Tendsto ls atTop atTop)
    (hlim : Tendsto (fun n => periodicGibbsFlow A₀ (ls n)) atTop (nhds r)) :
    ∀ g : A, exactBinaryObjective r hr A₀ ≤ exactBinaryObjective r hr g := by
  intro g
  have hF := (periodic_pressure_matches_actual_free r hr A₀).comp hls
  have hG := (periodic_pressure_matches_actual_free r hr g).comp hls
  let h := g-A₀
  have hc : Continuous (fun r : A => mean r h) := by
    unfold mean
    apply continuous_finset_sum
    intro e _
    exact (continuous_apply e).mul continuous_const
  have hl := hc.continuousAt.tendsto.comp hlim
  have hh : ∀ n, periodicLogPartition A₀ (ls n) / ((ls n+k+1:ℕ):ℝ) -
      mean (periodicGibbsFlow A₀ (ls n)) h ≤ periodicLogPartition g (ls n) / ((ls n+k+1:ℕ):ℝ) := by
    intro n
    have hJ := periodic_log_jensen (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) 1
    have hg : A₀+(1:ℝ) • h=g := by simp [h]
    have hh' : periodicLogPartition A₀ (ls n) -
        cycExpectation (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) ≤ periodicLogPartition g (ls n) := by
      have hh' : periodicLogPartition A₀ (ls n) -
          cycExpectation (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) ≤
            periodicLogPartition (A₀+(1:ℝ) • h) (ls n) := by
        simpa only [periodicLogPartition,cyclic_energy_add_penalty,one_mul] using hJ
      rwa [hg] at hh'
    have hL : (0:ℝ)<((ls n+k+1:ℕ):ℝ) := by positivity
    have hd := div_le_div_of_nonneg_right hh' hL.le
    rwa [sub_div,← periodic_flow_energy_mean] at hd
  have hLL : exactBinaryObjective r hr A₀ + mean r h - mean r h ≤ exactBinaryObjective r hr g := by
    apply le_of_tendsto_of_tendsto ((hF.add tendsto_const_nhds).sub hl) hG
    exact Eventually.of_forall (fun n => by
      have hk := hh n
      simp only [Function.comp_def]
      have hm : mean r h = mean r g - mean r A₀ := by
        unfold h mean
        simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      linarith)
  linarith

theorem exists_periodicGibbs_flow_limit (f : A) :
    ∃ r : A, Flow S T r ∧ ∃ ls : ℕ→ℕ, StrictMono ls ∧
      Tendsto (fun n => periodicGibbsFlow f (ls n)) atTop (nhds r) := by
  have hk : IsCompact (Set.pi Set.univ (fun _ : Block k => Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem (n : ℕ) : periodicGibbsFlow f n ∈ Set.pi Set.univ (fun _ : Block k => Icc (0:ℝ) 1) := by
    intro b _
    let q := periodicGibbsFlow f n
    have hq := periodicGibbsFlow_normalized f n
    refine ⟨hq.1 b,?_⟩
    have hh := Finset.single_le_sum (f:=q) (fun e _ => hq.1 e) (Finset.mem_univ b)
    have he : ∑ e, q e=1 := hq.2.1
    rwa [he] at hh
  obtain ⟨r,hr,ls,hls,ht⟩ := hk.tendsto_subseq hmem
  refine ⟨r,⟨(fun b => (hr b (mem_univ b)).1),?_,?_⟩,ls,hls,ht⟩
  · have h := (continuous_finset_sum Finset.univ (fun i (_:i ∈ Finset.univ) =>
      (continuous_apply i : Continuous (fun r : A => r i)))).continuousAt.tendsto.comp ht
    have he : (fun n => ∑ e, periodicGibbsFlow f (ls n) e) = (fun _ : ℕ => (1:ℝ)) :=
      funext (fun n => (periodicGibbsFlow_normalized f (ls n)).2.1)
    change Tendsto (fun n => ∑ e, periodicGibbsFlow f (ls n) e) atTop (nhds (∑ e,r e)) at h
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro v
    have cont (z : Block k → Fin k → Bool) : Continuous (fun q : A => outflow z q v) := by
      unfold outflow
      apply continuous_finset_sum
      intro e _
      by_cases he : z e=v <;> simp [he,continuous_apply,continuous_const]
    have h₁ := (cont S).continuousAt.tendsto.comp ht
    have h₂ := (cont T).continuousAt.tendsto.comp ht
    change Tendsto (fun n => outflow S (periodicGibbsFlow f (ls n)) v) atTop (nhds (outflow S r v)) at h₁
    change Tendsto (fun n => outflow T (periodicGibbsFlow f (ls n)) v) atTop (nhds (outflow T r v)) at h₂
    have he : (fun n => outflow S (periodicGibbsFlow f (ls n)) v) =
        (fun n => outflow T (periodicGibbsFlow f (ls n)) v) :=
      funext (fun n => (periodicGibbsFlow_normalized f (ls n)).2.2 v)
    rw [he] at h₁
    exact tendsto_nhds_unique h₁ h₂
end GibbsFit.Binary
