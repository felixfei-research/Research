import SemidiskBlowupActual
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_flat_limit {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    (hZ:∀ p:Point,p.2≤0→U p=0) (g:ℝ)
    (hGreen:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>∫ p,physicalBlowup U r p*planarLaplacian φ p) (𝓝[>] 0)
        (𝓝 (g*(∫ x:ℝ,φ (x,0))))) :
    ∀ ε>0,∀ᶠ r:ℝ in 𝓝[>] 0,∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε := by
  intro ε hε
  by_contra h
  have hf : ∃ᶠ r:ℝ in 𝓝[>] 0,¬(∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε) := not_eventually.1 h
  have hf' : ∃ᶠ r:ℝ in 𝓝[>] 0,0<r ∧ ¬(∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε) :=
    (hf.and_eventually self_mem_nhdsWithin).mono (fun r h=>⟨h.2,h.1⟩)
  obtain ⟨r,hr,hbad⟩ := frequently_iff_seq_forall.1 hf'
  obtain ⟨σ,hσ,hK⟩:=actual_blowup_cluster hU hZ g hGreen r hr (fun n=>(hbad n).1)
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have H:=Metric.tendstoUniformlyOn_iff.mp (hK K hKc) ε hε
  obtain ⟨n,hn⟩:=H.exists
  apply (hbad (σ n)).2
  intro θ hθ
  let p:Point:=(Real.cos θ,Real.sin θ)
  have hp:p∈K:=⟨⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩⟩
  have hh:=hn p hp
  rw [Real.dist_eq] at hh
  have hsin:0≤Real.sin θ:=(Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  change |g*max (Real.sin θ) 0 - U (r (σ n)*Real.cos θ,r (σ n)*Real.sin θ)/r (σ n)|<ε at hh
  rw [max_eq_left hsin,abs_sub_comm] at hh
  exact hh.le

#print axioms actual_flat_limit
end SemidiskPhysical
