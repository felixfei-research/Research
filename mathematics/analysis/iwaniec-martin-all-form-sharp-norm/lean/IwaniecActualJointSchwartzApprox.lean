import IwaniecActualCompactJointSmooth
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem actual_joint_Schwartz_approx (f:V→E) (p q:ℝ≥0∞) (hp:1≤p) (hpt:p≠⊤) (hq:1≤q) (hqt:q≠⊤)
    (hf:MemLp f p volume) (hfq:MemLp f q volume) (ε:ℝ) (hε:0<ε) :
    ∃ g:𝓢(V,E), HasCompactSupport g ∧ eLpNorm (f-(g:V→E)) p volume≤ENNReal.ofReal ε ∧
      eLpNorm (f-(g:V→E)) q volume≤ENNReal.ofReal ε := by
  let u:=hf.aestronglyMeasurable.mk f
  have hu : f=ᵐ[volume] u:=hf.aestronglyMeasurable.ae_eq_mk
  have hum := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hup:MemLp u p volume := (memLp_congr_ae hu).mp hf
  have huq:MemLp u q volume := (memLp_congr_ae hu).mp hfq
  have hp0:p≠0:=ne_of_gt (zero_lt_one.trans_le hp)
  have hq0:q≠0:=ne_of_gt (zero_lt_one.trans_le hq)
  let a (j:ℕ):SimpleFunc V E:=SimpleFunc.approxOn u hum (range u∪{0}) 0 (by simp) j
  have h1 := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hpt hum hup.2
  have h2 := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hqt hum huq.2
  have hε':0<ENNReal.ofReal (ε/3) := by positivity
  have he:= (h1.eventually (gt_mem_nhds hε')).and (h2.eventually (gt_mem_nhds hε'))
  obtain ⟨j,hjp,hjq⟩:=he.exists
  have hap:MemLp (a j) p volume:=SimpleFunc.memLp_approxOn_range hum hup j
  have hai:Integrable (a j) := (SimpleFunc.memLp_iff_integrable hp0 hpt).mp hap
  obtain ⟨b,hb,hbl⟩:=actual_simple_joint_continuous_approx (a j) hai
  obtain ⟨k,hkp,hkq⟩:=((hbl p hp hpt).eventually (gt_mem_nhds hε')).and
      ((hbl q hq hqt).eventually (gt_mem_nhds hε')) |>.exists
  obtain ⟨g,hg,hgp,hgq⟩:=actual_compact_joint_smooth_approx (b k) (hb k).1 (hb k).2
      p q hp0 hpt hq0 hqt (ε/3) (by positivity)
  have fmeas:=hf.aestronglyMeasurable
  have ameas: AEStronglyMeasurable (a j) volume := (a j).aestronglyMeasurable
  have bmeas := (hb k).1.aestronglyMeasurable (μ:=volume)
  have gmeas:=g.continuous.aestronglyMeasurable (μ:=volume)
  have heq: f-(a j:V→E)=ᵐ[volume] u-(a j:V→E):=hu.sub Filter.EventuallyEq.rfl
  have hsubp:eLpNorm (f-(a j:V→E)) p volume≤ENNReal.ofReal (ε/3) := by
    rw [eLpNorm_congr_ae heq,←eLpNorm_neg,neg_sub]
    exact hjp.le
  have hsubq:eLpNorm (f-(a j:V→E)) q volume≤ENNReal.ofReal (ε/3) := by
    rw [eLpNorm_congr_ae heq,←eLpNorm_neg,neg_sub]
    exact hjq.le
  refine ⟨g,hg,?_,?_⟩
  · calc
      _=eLpNorm ((f-(a j:V→E))+((a j:V→E)-b k)+(b k-(g:V→E))) p volume := by
        congr 1; abel
      _≤eLpNorm ((f-(a j:V→E))+((a j:V→E)-b k)) p volume+eLpNorm (b k-(g:V→E)) p volume :=
        eLpNorm_add_le ((fmeas.sub ameas).add (ameas.sub bmeas)) (bmeas.sub gmeas) hp
      _≤ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3) :=
        add_le_add ((eLpNorm_add_le (fmeas.sub ameas) (ameas.sub bmeas) hp).trans (add_le_add hsubp hkp.le)) hgp
      _=ENNReal.ofReal ε := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1 <;> ring
  · calc
      _=eLpNorm ((f-(a j:V→E))+((a j:V→E)-b k)+(b k-(g:V→E))) q volume := by
        congr 1; abel
      _≤eLpNorm ((f-(a j:V→E))+((a j:V→E)-b k)) q volume+eLpNorm (b k-(g:V→E)) q volume :=
        eLpNorm_add_le ((fmeas.sub ameas).add (ameas.sub bmeas)) (bmeas.sub gmeas) hq
      _≤ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3) :=
        add_le_add ((eLpNorm_add_le (fmeas.sub ameas) (ameas.sub bmeas) hq).trans (add_le_add hsubq hkq.le)) hgq
      _=ENNReal.ofReal ε := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1 <;> ring

#print axioms IwaniecMartin.actual_joint_Schwartz_approx
end IwaniecMartin
