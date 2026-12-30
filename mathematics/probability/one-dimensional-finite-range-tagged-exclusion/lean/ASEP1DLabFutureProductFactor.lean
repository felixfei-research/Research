import ASEP1DLabConditionalFutureWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
abbrev LabTimedTest:=NNReal×((ℤ→Bool)→ℝ)
def labProductTest (l:List LabTimedTest) (a:LabTrajectory):ℝ:=(l.map fun x=>x.2 (a x.1)).prod

theorem labMixture_futureProductFactor (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (l:List LabTimedTest) (hsort:l.Pairwise (fun x y=>x.1≤y.1))
    (hm:∀x∈l,Measurable x.2) (hb:∀x∈l,∀η,|x.2 η|≤1)
    (s:NNReal) (hs:∀x∈l,s≤x.1):
    ∃ P:(ℤ→Bool)→ℝ,Measurable P∧(∀η,|P η|≤1)∧
      ∀g:LabTrajectory→ℝ,@Measurable _ _ (labPast s) _ g→∀C:ℝ,(∀a,|g a|≤C)→
      (∫a,g a*labProductTest l a ∂labMixtureLaw S ρ hρ hρ1 p hp)=
        labMixtureWeightedMean S ρ hρ hρ1 p hp g P s:=by
  induction l generalizing s with
  | nil=>
    refine ⟨fun _=>1,measurable_const,by simp,?_⟩
    intro g hg C hC
    simp [labProductTest,labMixtureWeightedMean]
  | cons x l ih=>
    have hx:=List.pairwise_cons.mp hsort
    have hxl:∀y∈l,x.1≤y.1:=hx.1
    have hMl:∀y∈l,Measurable y.2:=fun y hy=>hm y (List.mem_cons_of_mem _ hy)
    have hbl:∀y∈l,∀η,|y.2 η|≤1:=fun y hy=>hb y (List.mem_cons_of_mem _ hy)
    obtain ⟨Q,hQ,hQb,hQeq⟩:=ih hx.2 hMl hbl x.1 hxl
    have hX:Measurable x.2:=hm x (List.mem_cons_self)
    have hXb:∀η,|x.2 η|≤1:=hb x (List.mem_cons_self)
    let F:=fun η=>x.2 η*Q η
    have hF:Measurable F:=hX.mul hQ
    have hFb:∀η,|F η|≤1:=by intro η;unfold F;rw [abs_mul];nlinarith [hXb η,hQb η,abs_nonneg (x.2 η),abs_nonneg (Q η)]
    have hsx:s≤x.1:=hs x List.mem_cons_self
    obtain ⟨P,hP,hPb,hPeq⟩:=labMixture_conditionalFuture_weight S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s x.1 hsx F hF 1 (by norm_num) hFb
    refine ⟨P,hP,hPb,?_⟩
    intro g hg C hC
    let u:=fun a:LabTrajectory=>g a*x.2 (a x.1)
    have hu:@Measurable _ _ (labPast x.1) _ u:=(hg.mono (labPast_mono hsx) le_rfl).mul (hX.comp (labPast_eval x.1 x.1 le_rfl))
    have hC0:0≤C:=(abs_nonneg (g default)).trans (hC default)
    have hub:∀a,|u a|≤C:=by intro a;unfold u;rw [abs_mul];calc
      _≤C*1:=mul_le_mul (hC a) (hXb _) (abs_nonneg _) hC0
      _=C:=mul_one _
    have H:=hQeq u hu C hub
    change (∫a,u a*labProductTest l a ∂labMixtureLaw S ρ hρ hρ1 p hp)=∫a,u a*Q (a x.1) ∂labMixtureLaw S ρ hρ hρ1 p hp at H
    calc
      _ = ∫a,u a*labProductTest l a ∂labMixtureLaw S ρ hρ hρ1 p hp :=by
        apply integral_congr_ae
        exact Eventually.of_forall fun a=>by simp only [labProductTest,List.map_cons,List.prod_cons,u,mul_assoc]
      _ = ∫a,u a*Q (a x.1) ∂labMixtureLaw S ρ hρ hρ1 p hp := H
      _ = labMixtureWeightedMean S ρ hρ hρ1 p hp g F x.1 :=by
        unfold labMixtureWeightedMean F u
        simp only [mul_assoc]
      _ = _ :=hPeq g hg C hC
#print axioms labMixture_futureProductFactor
end
end ASEP1D
