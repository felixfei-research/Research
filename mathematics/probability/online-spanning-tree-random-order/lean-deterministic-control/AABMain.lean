import AABValue
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace OnlineTreeControl

theorem uniform_mesh_error_tendsto_zero (K : ℕ) (h M A : ℝ) (L Lc B : ℝ≥0) :
    Tendsto (fun n : ℕ => costErr K A L Lc B (h/(n+1:ℕ)) (M/(n+1:ℕ)) h) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hd := (tendsto_const_nhds.div_atTop hn :
    Tendsto (fun n : ℕ => h/(n+1:ℕ)) atTop (𝓝 0))
  have hr := (tendsto_const_nhds.div_atTop hn :
    Tendsto (fun n : ℕ => M/(n+1:ℕ)) atTop (𝓝 0))
  have hc : Continuous (fun p : ℝ×ℝ => costErr K A L Lc B p.1 p.2 h) := by
    unfold costErr stateErr
    fun_prop
  have ht : Tendsto (fun n : ℕ => (h/(n+1:ℕ),M/(n+1:ℕ))) atTop (𝓝 (0,0)) := hd.prodMk_nhds hr
  simpa [Function.comp_def,costErr,stateErr] using hc.continuousAt.tendsto.comp ht

set_option maxHeartbeats 1200000 in
theorem continuous_value_rational_mesh_enclosure (K : ℕ) (h M A : ℚ)
    (hh : 0 < h) (hM : 0 < M) (hA : 0 ≤ A) (ε : ℚ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ δ : ℚ, 0 < δ ∧ 2*δ < ε ∧
      let q := finiteGridValue K (n+1) (n+1) (h/(n+1:ℕ)) M A
      (q-δ:ℚ) ≤ continuousValue K h M A ∧
      continuousValue K h M A ≤ (q+δ:ℚ) := by
  obtain ⟨L,Lc,B,C,hL,hLc,hB,hC⟩ := uniform_control_model K (M:ℝ)
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hA' : 0 ≤ (A:ℝ) := by exact_mod_cast hA
  have hε' : 0 < (ε:ℝ) := by exact_mod_cast hε
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n : ℕ => (h:ℝ)/(n+1:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hc0 : Tendsto (fun n : ℕ => (h:ℝ)/(n+1:ℕ)*((M:ℝ)*(2*(K:ℝ)^3+(K:ℝ)^2))) atTop (𝓝 0) := by
    simpa using hd.mul_const ((M:ℝ)*(2*(K:ℝ)^3+(K:ℝ)^2))
  have hsmall := hc0.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have hE := (uniform_mesh_error_tendsto_zero K (h:ℝ) (M:ℝ) (A:ℝ) L Lc B).eventually_lt_const
    (show (0:ℝ) < (ε:ℝ)/2 by positivity)
  obtain ⟨n,hnS,hnE⟩ := (hsmall.and hE).exists
  let N := n+1
  let dt : ℚ := h/N
  have hN : 0 < N := by dsimp [N]; omega
  have hdt : 0 < dt := div_pos hh (by exact_mod_cast hN)
  have hclock : meshTime (dt:ℝ) N = (h:ℝ) := by
    dsimp [meshTime,dt]
    push_cast
    have hne : (N:ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hCFL : (dt:ℝ)*((M:ℝ)*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1 := by
    change ((h/(N:ℚ):ℚ):ℝ)*_ ≤ _
    push_cast
    exact hnS.le
  have H := finite_enclosure_at_mesh K N N dt M A hdt hM hA hN hCFL L Lc B C hL hLc hB hC
  dsimp only at H
  rw [hclock] at H
  let E := costErr K (A:ℝ) L Lc B (dt:ℝ) ((M:ℝ)/N) (h:ℝ)
  have hEsmall : E < (ε:ℝ)/2 := by
    simpa [E,dt,N] using hnE
  have hE0 : 0 ≤ E := by
    unfold E costErr stateErr
    have hdt' : 0 ≤ (dt:ℝ) := by exact_mod_cast hdt.le
    positivity
  obtain ⟨δ,hδlo,hδhi⟩ := exists_rat_btwn hEsmall
  refine ⟨n,δ,?_,?_,?_⟩
  · exact_mod_cast (hE0.trans_lt hδlo)
  · exact_mod_cast (show (2:ℝ)*(δ:ℝ)<(ε:ℝ) by linarith)
  · change ((finiteGridValue K N N dt M A-δ:ℚ):ℝ) ≤ continuousValue K h M A ∧
      continuousValue K h M A ≤ ((finiteGridValue K N N dt M A+δ:ℚ):ℝ)
    rw [Rat.cast_sub,Rat.cast_add]
    exact ⟨(by linarith only [H.1,hδlo]),(by linarith only [H.2,hδlo])⟩

#print axioms continuous_value_rational_mesh_enclosure
end OnlineTreeControl
