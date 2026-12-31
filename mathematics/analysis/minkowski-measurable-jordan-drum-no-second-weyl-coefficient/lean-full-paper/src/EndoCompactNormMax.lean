import EndoHilbertWeakSubsequence
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Real Set Filter Metric
open scoped Topology InnerProductSpace
namespace EndoConnected
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

def EndoSequentialCompactLinear (J:E→L[ℝ] F):Prop :=
  ∀ x:ℕ→E,(∃ C:ℝ,∀ n,‖x n‖≤C)→∃ y:F,∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (J∘x∘φ) atTop (𝓝 y)

theorem endo_norm_approx (J:E→L[ℝ] F) (hJ:0<‖J‖) {δ:ℝ} (hδ:0<δ) (hd:δ<‖J‖):
    ∃ x:E,‖x‖=1 ∧ ‖J‖-δ<‖J x‖ := by
  by_contra! H
  have hb:‖J‖≤‖J‖-δ:=ContinuousLinearMap.opNorm_le_bound J (sub_nonneg.mpr hd.le) (fun x=>by
    by_cases hx:x=0
    · simp [hx]
    · have hn:0<‖x‖:=norm_pos_iff.mpr hx
      let u: E := (‖x‖⁻¹:ℝ)•x
      have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      have hd:=H u hu
      have he:‖J u‖=‖x‖⁻¹*‖J x‖:=by
        change ‖J ((‖x‖⁻¹:ℝ)•x)‖=_
        rw [show J ((‖x‖⁻¹:ℝ)•x)=(‖x‖⁻¹:ℝ)•J x from (J.restrictScalars ℝ).map_smul _ _,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
      rw [he,←div_eq_inv_mul] at hd
      exact (div_le_iff₀ hn).mp hd)
  linarith

theorem endo_norm_maximizing_sequence (J:E→L[ℝ] F) (hJ:0<‖J‖):
    ∃ x:ℕ→E,(∀ n,‖x n‖=1) ∧ Tendsto (fun n=>‖J (x n)‖) atTop (𝓝 ‖J‖) := by
  have H(n:ℕ):∃ x:E,‖x‖=1 ∧ ‖J‖-‖J‖/((n:ℝ)+2)<‖J x‖:=
    endo_norm_approx J hJ (by positivity) (div_lt_self hJ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1<(n:ℝ)+2))
  choose x hx hbound using H
  refine ⟨x,hx,?_⟩
  have ht:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he:Tendsto (fun n:ℕ=>‖J‖/((n:ℝ)+2)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_mul ‖J‖
  have hL:Tendsto (fun n:ℕ=>‖J‖-‖J‖/((n:ℝ)+2)) atTop (𝓝 ‖J‖):=by simpa using tendsto_const_nhds.sub he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds (fun n=>(hbound n).le)
    (fun n=>by simpa [hx n] using J.le_opNorm (x n))

theorem endo_compact_norm_attained (J:E→L[ℝ] F) (hJ:0<‖J‖) (hc:EndoSequentialCompactLinear J):
    ∃ x:E,‖x‖=1 ∧ ‖J x‖=‖J‖ := by
  obtain ⟨x,hx,hmax⟩:=endo_norm_maximizing_sequence J hJ
  obtain ⟨y,φ,hφ,hy⟩:=hc x ⟨1,fun n=>(hx n).le⟩
  have hyn:‖y‖=‖J‖:=tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hy) (hmax.comp hφ.tendsto_atTop)
  have hC:CauchySeq (x∘φ) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ:=min (1/2:ℝ) (ε^2/16)
    have hδ:0<δ:=lt_min (by norm_num) (by positivity)
    have hδ1:δ≤1/2:=min_le_left _ _
    have hδ2:δ≤ε^2/16:=min_le_right _ _
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hy (‖J‖*δ) (by positivity)
    refine ⟨N,fun i hi j hj=>?_⟩
    have h1:=hN i hi
    have h2:=hN j hj
    simp only [Function.comp_apply,dist_eq_norm] at h1 h2
    have hS:‖(J (x (φ i))-y)+(J (x (φ j))-y)‖<2*‖J‖*δ:=
      (norm_add_le _ _).trans_lt (by linarith)
    have hR:‖(2:ℝ)•y‖≤‖J (x (φ i))+J (x (φ j))‖+
        ‖(J (x (φ i))-y)+(J (x (φ j))-y)‖:=by
      have H:=norm_sub_le (J (x (φ i))+J (x (φ j))) ((J (x (φ i))-y)+(J (x (φ j))-y))
      rw [show (J (x (φ i))+J (x (φ j)))-((J (x (φ i))-y)+(J (x (φ j))-y))=(2:ℝ)•y by module] at H
      exact H
    rw [norm_smul,show ‖(2:ℝ)‖=2 by norm_num,hyn,←map_add] at hR
    have hOp:=J.le_opNorm (x (φ i)+x (φ j))
    have hh:‖J‖*(2*(1-δ))<‖J‖*‖x (φ i)+x (φ j)‖:=by nlinarith
    have hsum:2*(1-δ)<‖x (φ i)+x (φ j)‖:=(mul_lt_mul_left hJ).mp hh
    have hsum0:0≤2*(1-δ):=by linarith
    have hSsq:=pow_lt_pow_left₀ hsum hsum0 (by norm_num : (2:ℕ)≠0)
    have hPar:=parallelogram_law_with_norm ℝ (x (φ i)) (x (φ j))
    rw [hx,hx] at hPar
    have hDiff:‖x (φ i)-x (φ j)‖^2<ε^2:=by
      have H:16*δ≤ε^2:=by linarith
      nlinarith [sq_nonneg δ]
    simpa only [Function.comp_apply,dist_eq_norm] using (show ‖x (φ i)-x (φ j)‖<ε from by nlinarith [norm_nonneg (x (φ i)-x (φ j))])
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete hC
  have huN:‖u‖=1:=tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hu)
    (show Tendsto (fun n=>‖x (φ n)‖) atTop (𝓝 1) from by simp [hx])
  have hJu:J u=y:=tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hu) hy
  exact ⟨u,huN,hJu.symm ▸ hyn⟩

#print axioms endo_norm_approx
#print axioms endo_norm_maximizing_sequence
#print axioms endo_compact_norm_attained
end EndoConnected
