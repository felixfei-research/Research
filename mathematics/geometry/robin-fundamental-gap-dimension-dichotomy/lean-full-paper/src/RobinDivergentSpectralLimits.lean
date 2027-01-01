import RobinDivergentSequence
import RobinStripLimitData
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 2400000
namespace DivergentEigenSequence
def shifted (d:DivergentEigenSequence) (n:ℕ) (i:Fin 2):ℝ:=(alignedLocalizationRadius (d.s.K n) (d.s.β n))^2*(d.E n i-alignedThreshold (d.s.K n) (d.s.β n))
theorem shifted_nonneg (d:DivergentEigenSequence) (n:ℕ) (i:Fin 2):0≤d.shifted n i:=by
  have H:=aligned_shifted_physical_lower (d.s.K n) (d.s.hβ n) (C:=0) (by norm_num) (d.u n i) (d.hEigen n i) (d.hMass n i)
  have h0:alignedClippedPotential (d.s.K n) (d.s.β n) 0=fun _=>0:=by funext x;unfold alignedClippedPotential;exact min_eq_left (le_max_left _ _)
  rw [h0] at H
  simp only [zero_mul,integral_zero,add_zero] at H
  apply mul_nonneg (sq_nonneg _)
  exact (add_nonneg (sq_nonneg _) (by positivity)).trans H
theorem shifted_gap_zero (d:DivergentEigenSequence):Tendsto (fun n=>d.shifted n 1-d.shifted n 0) atTop (𝓝 0):=by
  have H (n:ℕ):d.shifted n 1-d.shifted n 0=(alignedLocalizationRadius (d.s.K n) (d.s.β n))^2*alignedPhysicalGap (d.s.K n) (d.s.β n):=by
    unfold shifted E alignedPhysicalGap;norm_num;ring
  simp_rw [H]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp d.s.hGap)
  intro n
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hr:=aligned_localization_radius_le_one (d.s.K n) (d.s.β n)
  have hr0:=aligned_localization_radius_pos (d.s.K n) (d.s.hβ n)
  exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)
end DivergentEigenSequence
structure DivergentSpectralLimits where
  d:DivergentEigenSequence
  p:ℝ
  k:ℝ
  e₀:ℝ
  hp:0≤p
  hK:0≤k ∧ k≤π
  hP:(Tendsto (fun n=>d.s.β n*alignedThickness (d.s.K n)) atTop (𝓝 p) ∧ k=2*evenRoot (p/2)) ∨
    (Tendsto (fun n=>d.s.β n*alignedThickness (d.s.K n)) atTop atTop ∧ k=π)
  hE:∀ i,Tendsto (fun n=>d.shifted n i) atTop (𝓝 e₀)
namespace DivergentSpectralLimits
def subseq (s:DivergentSpectralLimits) (φ:ℕ→ℕ) (hφ:StrictMono φ):DivergentSpectralLimits:={
  d:=s.d.subseq φ hφ
  p:=s.p
  k:=s.k
  e₀:=s.e₀
  hp:=s.hp
  hK:=s.hK
  hP:=by
    rcases s.hP with ⟨h,hk⟩|⟨h,hk⟩
    · exact Or.inl ⟨h.comp hφ.tendsto_atTop,hk⟩
    · exact Or.inr ⟨h.comp hφ.tendsto_atTop,hk⟩
  hE:=fun i=>(s.hE i).comp hφ.tendsto_atTop
}
theorem exists_of_eigen (d:DivergentEigenSequence):Nonempty DivergentSpectralLimits := by
  obtain ⟨e₀,he₀,φ,hφ,hE⟩:=isCompact_Icc.tendsto_subseq (x:=fun n=>d.shifted n 0) (fun n=>⟨d.shifted_nonneg n 0,d.hE n 0⟩)
  let D:=d.subseq φ hφ
  have hE0 (i:Fin 2):Tendsto (fun n=>D.shifted n i) atTop (𝓝 e₀):=by
    fin_cases i
    · exact hE
    · have H:=(D.shifted_gap_zero.add hE)
      rw [zero_add] at H
      exact H.congr (fun n=>by change D.shifted n 1-D.shifted n 0+D.shifted n 0=D.shifted n 1;ring)
  rcases nonnegative_sequence_subseq_limit_or_infty (fun n=>D.s.β n*alignedThickness (D.s.K n)) (fun n=>mul_nonneg (D.s.hβ n).le (aligned_thickness_spec (D.s.K n)).2.1.le) with ⟨p,ψ,hψ,hP⟩|hP
  · have hp:0≤p:=le_of_tendsto_of_tendsto tendsto_const_nhds hP (Eventually.of_forall (fun n=>mul_nonneg (D.s.hβ (ψ n)).le (aligned_thickness_spec (D.s.K (ψ n))).2.1.le))
    have hk:0≤2*evenRoot (p/2) ∧ 2*evenRoot (p/2)≤π:=by
      rcases hp.eq_or_lt with h|h
      · rw [←h,zero_div,evenRoot_zero,mul_zero];exact ⟨le_rfl,pi_pos.le⟩
      · have hr:=(evenRoot_pos_spec (half_pos h)).1
        constructor <;> linarith [hr.1,hr.2]
    exact ⟨⟨D.subseq ψ hψ,p,2*evenRoot (p/2),e₀,hp,hk,Or.inl ⟨hP,rfl⟩,fun i=>(hE0 i).comp hψ.tendsto_atTop⟩⟩
  · exact ⟨⟨D,0,π,e₀,le_rfl,⟨pi_pos.le,le_rfl⟩,Or.inr ⟨hP,rfl⟩,hE0⟩⟩
end DivergentSpectralLimits
#print axioms DivergentEigenSequence.shifted_gap_zero
#print axioms DivergentSpectralLimits.exists_of_eigen
end RobinFull
