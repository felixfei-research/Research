import SemidiskActualDirichletGraph
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def graphToProduct (Ω : Set Point) : H10 Ω→L[ℝ] GradGraph :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp (H10 Ω).subtypeL

def enclosedRectMap {Ω : Set Point} {x y a b : ℝ} (ha:0<a) (hb:0<b)
    (hΩ:Ω⊆openRect x y a b) : H10 Ω→L[ℝ] endoRectH1 a b :=
  ((rectLift x y a b).comp (graphToProduct Ω)).codRestrict (endoRectH1 a b)
    (fun u=>rectLift_closed ha hb hΩ _ u.property)

theorem mass_support (Ω : Set Point) (hΩ:MeasurableSet Ω) (u : H10 Ω) :
    ∀ᵐ z ∂(volume:Measure Point),z∉Ω→mass Ω u z=0 :=
  (endo_restrict_zero_iff Ω hΩ _).mp (endo_dirichlet_support Ω hΩ u.property).1

theorem enclosed_mass_norm {Ω : Set Point} (hΩ:MeasurableSet Ω) {x y a b : ℝ}
    (hsub:Ω⊆openRect x y a b) (u : H10 Ω) :
    ‖endoAffinePullback (show (0:ℝ)<1 by norm_num) x y a b (mass Ω u)‖=‖mass Ω u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖endoAffinePullbackLinear (show (0:ℝ)<1 by norm_num) x y a b (mass Ω u)‖^2=_
  rw [endo_affine_pullback_norm_sq,inv_one,one_pow,one_mul,one_mul,one_mul,endo_Lp_norm_sq]
  have hs:Ω⊆rect x y a b := fun z hz=>⟨⟨(hsub hz).1.1.le,(hsub hz).1.2.le⟩,⟨(hsub hz).2.1.le,(hsub hz).2.2.le⟩⟩
  have hM:MeasurableSet (rect x y a b) := measurableSet_Icc.prod measurableSet_Icc
  have he : (∫ z in (rect x y a b)ᶜ,(mass Ω u z)^2)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hM.compl,(mass_support Ω hΩ u).filter_mono (ae_mono Measure.restrict_le_self)] with z hz hu
    simp [hu (fun h=>hz (hs h))]
  have hh:=integral_add_compl hM (Lp.memLp (mass Ω u)).integrable_sq
  rw [he,add_zero] at hh
  exact hh

theorem enclosed_mass_compact {Ω : Set Point} (hΩ:MeasurableSet Ω) {x y a b : ℝ}
    (ha:0<a) (hb:0<b) (hsub:Ω⊆openRect x y a b) :
    EndoSequentialCompactLinear (mass Ω) := by
  intro u hbounded
  obtain ⟨M,hM⟩:=hbounded
  let T:=enclosedRectMap ha hb hsub
  have hTb : ∃ N : ℝ,∀ n,‖T (u n)‖≤N := ⟨‖T‖*M,fun n=>(T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))⟩
  obtain ⟨v,φ,hφ,hv⟩:=endo_rect_mass_subsequence ha hb (fun n=>T (u n)) hTb
  have he (n : ℕ) : endoRectMassMap a b (T (u (φ n))).val=
      endoAffinePullback (show (0:ℝ)<1 by norm_num) x y a b (mass Ω (u (φ n))) := by
    exact rectLift_mass x y a b _
  simp_rw [he] at hv
  have hC : CauchySeq (fun n=>mass Ω (u (φ n))) := by
    have hc := hv.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=hc ε hε
    refine ⟨N,fun n hn m hm=>?_⟩
    have H:=hN n hn m hm
    rw [dist_eq_norm,←map_sub,←map_sub,enclosed_mass_norm hΩ hsub] at H
    simpa only [dist_eq_norm,map_sub] using H
  obtain ⟨v',hv'⟩:=cauchySeq_tendsto_of_complete hC
  exact ⟨v',φ,hφ,hv'⟩

#print axioms enclosed_mass_norm
#print axioms enclosed_mass_compact
end SemidiskPhysical
