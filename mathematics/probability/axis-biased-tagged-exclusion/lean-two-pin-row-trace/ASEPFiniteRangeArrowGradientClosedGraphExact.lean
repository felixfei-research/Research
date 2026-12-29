import ASEPFiniteRangeArrowGradientHilbertGraph
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem asepFiniteRangeArrowGradientCylinderNormExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    let a:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)
    let ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
      (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
    ‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2=2*actualPalmGraphEnergy a:=by
  intro a ha
  have h:=asepFiniteRangeArrowGradientGraphMass ρ hρ hρ1 D hD p hp hpos a ha
  change ENNReal.ofReal (‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2)=
      ∑'e:ASEPFiniteRangeArrowIndex D,ENNReal.ofReal (‖asepFiniteRangeArrowGradientCoeff ρ D p g e‖^2) at h
  rw [asepFiniteRangeArrowGradientCylinderMass ρ hρ hρ1 D hD p hp V g hG] at h
  have hNon:0≤2*actualPalmGraphEnergy a:=mul_nonneg (by norm_num) (neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos a ha))
  have heq:-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re=2*actualPalmGraphEnergy a:=by unfold a actualPalmGraphEnergy;simp
  rw [heq] at h
  have hh:=congrArg ENNReal.toReal h
  change ENNReal.toReal (ENNReal.ofReal (‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2))=
    ENNReal.toReal (ENNReal.ofReal (2*actualPalmGraphEnergy a)) at hh
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal hNon] using hh

theorem asepFiniteRangeArrowGradientClosedGraphExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2=2*actualPalmGraphEnergy a:=by
  let V:=asepFiniteRangeCylinderGraph ρ D p
  have hcl:a∈closure (V:Set _):=ha
  have hApprox:∀n:ℕ,∃q∈V,dist a q<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose q hq hdist using hApprox
  let hq' (n:ℕ):(q n)∈V.topologicalClosure:=V.le_topologicalClosure (hq n)
  let G:=asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos
  let U:=fun n:ℕ=>G (q n) (hq' n)
  have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have haQ:Tendsto q atTop (𝓝 a):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h:=hinv (Iio_mem_nhds hε)
    filter_upwards [h] with n hn
    exact (dist_comm a (q n) ▸ hdist n).trans hn
  have hU:Tendsto U atTop (𝓝 (G a ha)):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h:∀ᶠn:ℕ in atTop,dist (q n) a<ε/2:=Metric.tendsto_nhds.mp haQ _ (by linarith)
    filter_upwards [h] with n hn
    rw [dist_eq_norm] at hn ⊢
    have hb:=asepFiniteRangeArrowGradientGraphNormDifference ρ hρ hρ1 D hD p hp hpos (q n) a (hq' n) ha
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    apply hb.trans_lt
    nlinarith [sq_nonneg ε,norm_nonneg (q n-a)]
  have hE:Continuous (fun q:GlobalCloudL2×GlobalCloudL2=>2*actualPalmGraphEnergy q):=
    continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg
  have hL:Tendsto (fun n:ℕ=>‖U n‖^2) atTop (𝓝 (‖G a ha‖^2)):=hU.norm.pow 2
  have hR:Tendsto (fun n:ℕ=>2*actualPalmGraphEnergy (q n)) atTop (𝓝 (2*actualPalmGraphEnergy a)):=
    (hE.tendsto a).comp haQ
  have hh:∀n:ℕ,‖U n‖^2=2*actualPalmGraphEnergy (q n):=by
    intro n
    obtain ⟨S,g,hg,he⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos (q n) (hq n)
    unfold U
    have h:=asepFiniteRangeArrowGradientCylinderNormExact ρ hρ hρ1 D hD p hp hpos S g hg
    -- The proof-dependent gradient is the same coefficient function, hence proof irrelevance.
    let b:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp S g hg,asepFiniteRangeCylinderGeneratorLp ρ D p S g hg)
    have hb:b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
      (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨S,g,hg,rfl⟩)
    have hGb:G (q n) (hq' n)=G b hb:=by
      apply lp.ext
      funext e
      change asepFiniteRangeArrowGradientCoeff ρ D p (q n).1 e=asepFiniteRangeArrowGradientCoeff ρ D p b.1 e
      rw [he]
    rw [hGb,he]
    exact h
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall hh)) hR

#print axioms asepFiniteRangeArrowGradientCylinderNormExact
#print axioms asepFiniteRangeArrowGradientClosedGraphExact
end
end ASEPTwoPin
