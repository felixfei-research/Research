import IwaniecActualHodgeL2Degree
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)

def ActualHodgeAgreement (T:L→L[ℂ]L) : Prop :=
  ∀ f:S,T (f.toLp p volume)=ᵐ[volume] actualHodgeL2 (f.toLp 2 volume)

theorem actual_Lp_projected_Schwartz_degree (k:ℕ) (f:S) :
    ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k ((actualSchwartzLinearImage (actualDegreeProjection k) f).toLp p volume x) := by
  filter_upwards [(actualSchwartzLinearImage (actualDegreeProjection k) f).coeFn_toLp p volume] with x hx
  rw [hx,actual_schwartz_linear_image_apply]
  exact actual_degree_projection_range k _

theorem actual_Hodge_Lp_preserves_degree_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L)
    (hT:ActualHodgeAgreement p T) (k:ℕ) (f:L)
    (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x)) :
    ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (T f x) := by
  let P:= (actualDegreeProjection (n:=n) k).compLpL p (volume:Measure V)
  have hD:DenseRange (fun s:S=>s.toLp p (volume:Measure V)):=actual_schwartz_dense_Lp p hpt
  have hPF:P f=f:=(actual_Lp_degree_projection_fixed_iff p k f).mpr hf
  have hAP: P (T (P f))=T (P f) := by
    apply hD.induction_on (p:=fun x=>P (T (P x))=T (P x)) f
      (isClosed_eq (P.continuous.comp (T.continuous.comp P.continuous)) (T.continuous.comp P.continuous))
    intro s
    change (actualDegreeProjection k).compLp (T ((actualDegreeProjection k).compLp (s.toLp p volume)))=
      T ((actualDegreeProjection k).compLp (s.toLp p volume))
    rw [actual_Lp_comp_Schwartz_linear_image]
    apply (actual_Lp_degree_projection_fixed_iff p k _).mpr
    have hA:=actual_Hodge_L2_preserves_degree k _ (actual_Lp_projected_Schwartz_degree 2 k s)
    filter_upwards [hT (actualSchwartzLinearImage (actualDegreeProjection k) s),hA] with x h1 h2
    rw [h1]
    exact h2
  rw [hPF] at hAP
  exact (actual_Lp_degree_projection_fixed_iff p k _).mp hAP

theorem actual_Hodge_Lp_degree_zero_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L)
    (hT:ActualHodgeAgreement p T) (f:L)
    (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree 0 (f x)) :
    T f= -f := by
  let P:= (actualDegreeProjection (n:=n) 0).compLpL p (volume:Measure V)
  have hD:DenseRange (fun s:S=>s.toLp p (volume:Measure V)):=actual_schwartz_dense_Lp p hpt
  have hPF:P f=f:=(actual_Lp_degree_projection_fixed_iff p 0 f).mpr hf
  have hA:T (P f)= -(P f) := by
    apply hD.induction_on (p:=fun x=>T (P x)= -(P x)) f
      (isClosed_eq (T.continuous.comp P.continuous) P.continuous.neg)
    intro s
    change T ((actualDegreeProjection 0).compLp (s.toLp p volume))= -((actualDegreeProjection 0).compLp (s.toLp p volume))
    rw [actual_Lp_comp_Schwartz_linear_image]
    let g:=actualSchwartzLinearImage (actualDegreeProjection 0) s
    have hZ:=actual_Hodge_L2_degree_zero (g.toLp 2 volume) (actual_Lp_projected_Schwartz_degree 2 0 s)
    have h:=hT g
    rw [hZ] at h
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_neg (g.toLp 2 volume),Lp.coeFn_neg (g.toLp p volume),g.coeFn_toLp p volume,
      g.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5
    rw [h1,h2,h3]
    simp only [Pi.neg_apply,h4,h5]
  rwa [hPF] at hA

theorem actual_Hodge_Lp_degree_top_of_agreement (hpt:p≠⊤) (T:L→L[ℂ]L)
    (hT:ActualHodgeAgreement p T) (f:L)
    (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree (n+1) (f x)) :
    T f=f := by
  let P:= (actualDegreeProjection (n:=n) (n+1)).compLpL p (volume:Measure V)
  have hD:DenseRange (fun s:S=>s.toLp p (volume:Measure V)):=actual_schwartz_dense_Lp p hpt
  have hPF:P f=f:=(actual_Lp_degree_projection_fixed_iff p (n+1) f).mpr hf
  have hA:T (P f)=P f := by
    apply hD.induction_on (p:=fun x=>T (P x)=P x) f
      (isClosed_eq (T.continuous.comp P.continuous) P.continuous)
    intro s
    change T ((actualDegreeProjection (n+1)).compLp (s.toLp p volume))=(actualDegreeProjection (n+1)).compLp (s.toLp p volume)
    rw [actual_Lp_comp_Schwartz_linear_image]
    let g:=actualSchwartzLinearImage (actualDegreeProjection (n+1)) s
    have hZ:=actual_Hodge_L2_degree_top (g.toLp 2 volume) (actual_Lp_projected_Schwartz_degree 2 (n+1) s)
    have h:=hT g
    rw [hZ] at h
    exact Lp.ext (h.trans ((g.coeFn_toLp 2 volume).trans (g.coeFn_toLp p volume).symm))
  rwa [hPF] at hA

#print axioms IwaniecMartin.ActualHodgeAgreement
#print axioms IwaniecMartin.actual_Lp_projected_Schwartz_degree
#print axioms IwaniecMartin.actual_Hodge_Lp_preserves_degree_of_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_degree_zero_of_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_degree_top_of_agreement
end IwaniecMartin
