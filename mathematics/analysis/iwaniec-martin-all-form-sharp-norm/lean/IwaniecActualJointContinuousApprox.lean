import IwaniecActualBoundedL1Interpolation
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E]

theorem actual_bounded_integrable_joint_continuous_approx (f:V→E) (hf:Integrable f)
    (B:ℝ) (hB:0<B) (hfb:∀ x,‖f x‖≤B) :
    ∃ g:ℕ→V→E, (∀ j,Continuous (g j) ∧ HasCompactSupport (g j)) ∧
      ∀ p:ℝ≥0∞,1≤p→p≠⊤→Tendsto (fun j=>eLpNorm (f-g j) p volume) atTop (𝓝 0) := by
  have hbase (j:ℕ) := (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le (by simp : (1:ℝ≥0∞)≠⊤)
      (ε:=ENNReal.ofReal (1/((j:ℝ)+1))) (by positivity)
  choose g hgK hgerr hgc hgM using hbase
  let a (j:ℕ):V→E := actualNormClip B ∘ g j
  have haC (j:ℕ):Continuous (a j) := (actual_norm_clip_continuous B hB).comp (hgc j)
  have haK (j:ℕ):HasCompactSupport (a j) := (hgK j).comp_left (actual_norm_clip_zero B)
  refine ⟨a,fun j=>⟨haC j,haK j⟩,?_⟩
  have hA (j:ℕ):eLpNorm (f-a j) 1 volume≤(2:ℝ≥0∞)*ENNReal.ofReal (1/((j:ℝ)+1)) := by
    have hpoint (x:V):‖(f-a j) x‖₊≤(2:ℝ≥0)*‖(f-g j) x‖₊ := by
      exact_mod_cast actual_norm_clip_error B hB (f x) (g j x) (hfb x)
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (μ:=volume) (Eventually.of_forall hpoint) 1
    exact h.trans (mul_le_mul_left' (hgerr j) 2)
  have hl:= ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at hl
  have hl2:=ENNReal.Tendsto.const_mul (a:=2) hl (Or.inr (by simp))
  rw [mul_zero] at hl2
  have h1:Tendsto (fun j=>eLpNorm (f-a j) 1 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2 (fun _=>zero_le _) hA
  have hb (j:ℕ) (x:V):‖(f-a j) x‖ₑ≤ENNReal.ofReal (2*B) := by
    rw [← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    have ha : ‖a j x‖≤B := actual_norm_clip_norm_le B hB (g j x)
    exact (norm_sub_le (f x) (a j x)).trans (by linarith [hfb x,ha])
  intro p hp hpt
  exact actual_bounded_L1_interpolation_limit (fun j=>f-a j) _ ENNReal.ofReal_ne_top hb h1 p hp hpt

theorem actual_simple_joint_continuous_approx (f:SimpleFunc V E) (hf:Integrable f) :
    ∃ g:ℕ→V→E, (∀ j,Continuous (g j) ∧ HasCompactSupport (g j)) ∧
      ∀ p:ℝ≥0∞,1≤p→p≠⊤→Tendsto (fun j=>eLpNorm (⇑f-g j) p volume) atTop (𝓝 0) := by
  let B:ℝ:=(f.range.sup (fun x=>‖x‖₊):ℝ≥0)+1
  have hB:0<B := by dsimp [B];positivity
  have hb (x:V):‖f x‖≤B := by
    have h : ‖f x‖₊≤f.range.sup (fun x=>‖x‖₊) := Finset.le_sup (f.mem_range_self x)
    change ‖f x‖≤_
    exact (by exact_mod_cast h : ‖f x‖≤(f.range.sup (fun x=>‖x‖₊):ℝ≥0)).trans (by dsimp [B];linarith)
  exact actual_bounded_integrable_joint_continuous_approx f hf B hB hb

#print axioms IwaniecMartin.actual_bounded_integrable_joint_continuous_approx
#print axioms IwaniecMartin.actual_simple_joint_continuous_approx
end IwaniecMartin
