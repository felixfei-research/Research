import SteklovSmoothNormLink

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

private theorem steklov_scaled_trace_real {m M δ x y z w : ℝ} {C : ℝ≥0}
    (hm : 0<m) (hδ : 0<δ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (h : ENNReal.ofReal (δ*m^2)*ENNReal.ofReal x^2≤
      4*(C:ℝ≥0∞)*(ENNReal.ofReal 4*ENNReal.ofReal y^2+
        ENNReal.ofReal (4*δ^2*M^2)*(ENNReal.ofReal z^2+ENNReal.ofReal w^2))) :
    x^2≤(16*(C:ℝ)/m^2/δ)*y^2+(16*(C:ℝ)*M^2/m^2*δ)*(z^2+w^2) := by
  have H:=ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)] at H
  norm_num [ENNReal.toReal_pow,ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal hy,
    ENNReal.toReal_ofReal hz,ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal (by positivity : 0≤δ*m^2),
    ENNReal.toReal_ofReal (by positivity : 0≤4*δ^2*M^2),ENNReal.coe_toReal] at H
  have H' := (le_div_iff₀ (show 0<δ*m^2 from by positivity)).2 (by
    nlinarith only [H] : x^2*(δ*m^2)≤16*(C:ℝ)*y^2+16*(C:ℝ)*δ^2*M^2*(z^2+w^2))
  apply H'.trans_eq
  field_simp
  <;> ring

private theorem steklov_scaled_coercivity_real {M x y z w : ℝ} {D : ℝ≥0}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (h : ENNReal.ofReal x^2≤4*(ENNReal.ofReal (M^2)*(D:ℝ≥0∞)*ENNReal.ofReal y^2+
      ENNReal.ofReal (2*M^2)*(ENNReal.ofReal z^2+ENNReal.ofReal w^2))) :
    x^2≤4*M^2*(D:ℝ)*y^2+8*M^2*(z^2+w^2) := by
  have H:=ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)] at H
  norm_num [ENNReal.toReal_pow,ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal hy,
    ENNReal.toReal_ofReal hz,ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal (sq_nonneg M),
    ENNReal.toReal_ofReal (by positivity : 0≤2*M^2),ENNReal.coe_toReal] at H
  nlinarith only [H]

theorem steklov_H1_trace_estimate (K : DiameterAlignedBody) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧∀ (u : steklovH1 K) δ,0<δ→δ≤1/2 →
      ‖steklovTraceMap K u.val‖^2 ≤
        (A/δ)*‖steklovMassMap K u.val‖^2+
          (B*δ)*(‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2) := by
  obtain ⟨m,M,C,hm,hM,H⟩:=steklov_physical_smooth_trace_bound K
  let A:=16*(C:ℝ)/m^2
  let B:=16*(C:ℝ)*M^2/m^2
  refine ⟨A,B,by dsimp [A];positivity,by dsimp [B];positivity,fun u δ hδ hδ2=>?_⟩
  let S : Set (SteklovGraph K):={v | ‖steklovTraceMap K v‖^2≤
    (A/δ)*‖steklovMassMap K v‖^2+(B*δ)*(‖steklovDxMap K v‖^2+‖steklovDyMap K v‖^2)}
  have hS : IsClosed S:=isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(steklovSmoothCore K:Set (SteklovGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have h:=H f hf δ hδ hδ2
  rw [steklov_smooth_trace_link K hf,steklov_smooth_mass_link K hf,steklov_smooth_energy_link K hf] at h
  exact steklov_scaled_trace_real hm hδ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h

theorem steklov_H1_coercivity (K : DiameterAlignedBody) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧∀ u : steklovH1 K,
      ‖steklovMassMap K u.val‖^2≤A*‖steklovTraceMap K u.val‖^2+
        B*(‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2) := by
  obtain ⟨M,D,hM,H⟩:=steklov_physical_smooth_coercivity K
  let A:=4*M^2*(D:ℝ)
  let B:=8*M^2
  refine ⟨A,B,by dsimp [A];positivity,by dsimp [B];positivity,fun u=>?_⟩
  let S : Set (SteklovGraph K):={v | ‖steklovMassMap K v‖^2≤
    A*‖steklovTraceMap K v‖^2+B*(‖steklovDxMap K v‖^2+‖steklovDyMap K v‖^2)}
  have hS : IsClosed S:=isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(steklovSmoothCore K:Set (SteklovGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have h:=H f hf
  rw [steklov_smooth_trace_link K hf,steklov_smooth_mass_link K hf,steklov_smooth_energy_link K hf] at h
  exact steklov_scaled_coercivity_real (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h

#print axioms steklov_H1_trace_estimate
#print axioms steklov_H1_coercivity
end SharpSteklov
