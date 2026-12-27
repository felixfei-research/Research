import LondonFormSpectralBottom
namespace LondonOperator
noncomputable section
open Set Filter
open scoped LinearPMap InnerProductSpace Topology
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def londonShiftedOperator (A:H→ₗ.[ℂ]H)(r:ℝ):H→ₗ.[ℂ]H:=
  ⟨A.domain,spectralShift A r⟩

lemma londonShiftedOperator_graph (A:H→ₗ.[ℂ]H)(r:ℝ)(x y:H):
    (x,y)∈(londonShiftedOperator A r).graph↔(x,y+(r:ℂ)•x)∈A.graph:=by
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hu,hv⟩
    change A u-(r:ℂ)•(u:H)=y at hv
    refine ⟨u,hu,?_⟩
    change (u:H)=x at hu
    change A u=y+(r:ℂ)•x
    rw [←hu]
    exact sub_eq_iff_eq_add.mp hv
  · rintro ⟨u,hu,hv⟩
    refine ⟨u,hu,?_⟩
    change A u-(r:ℂ)•(u:H)=y
    change (u:H)=x at hu
    change A u=y+(r:ℂ)•x at hv
    rw [hv,hu,add_sub_cancel_right]

/-- Subtracting any real constant preserves the genuine self-adjoint
unbounded operator, including its graph and dense operator domain. -/
theorem londonShiftedOperator_selfadjoint (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)(r:ℝ):
    IsSelfAdjoint (londonShiftedOperator A r):=by
  let B:=londonShiftedOperator A r
  have hDense:Dense (B.domain:Set H):=hA.dense_domain
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  ext p
  rcases p with ⟨x,y⟩
  change (x,y)∈B†.graph↔(x,y)∈B.graph
  constructor
  · intro h
    obtain ⟨w,hw,hy⟩:=B†.mem_graph_iff.mp h
    have H (v:A.domain):⟪y+(r:ℂ)•x,(v:H)⟫_ℂ=⟪x,A v⟫_ℂ:=by
      have hv:=LinearPMap.adjoint_isFormalAdjoint hDense w (show B.domain from v)
      change ⟪B† w,(v:H)⟫_ℂ=⟪(w:H),A v-(r:ℂ)•(v:H)⟫_ℂ at hv
      rw [hw,hy,inner_sub_right,inner_smul_right] at hv
      rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,hv,sub_add_cancel]
    have hx:x∈A†.domain:=LinearPMap.mem_adjoint_domain_of_exists x ⟨_,H⟩
    let z:A†.domain:=⟨x,hx⟩
    have hg:(x,y+(r:ℂ)•x)∈A†.graph:=
      A†.mem_graph_iff.mpr ⟨z,rfl,LinearPMap.adjoint_apply_eq hA.dense_domain z H⟩
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at hg
    exact (londonShiftedOperator_graph A r x y).2 hg
  · intro h
    obtain ⟨w,hw,hy⟩:=B.mem_graph_iff.mp h
    have H (v:B.domain):⟪y,(v:H)⟫_ℂ=⟪x,B v⟫_ℂ:=by
      have hS:=spectralShift_symmetric A hA r (show A.domain from w) (show A.domain from v)
      change ⟪B w,(v:H)⟫_ℂ=⟪(w:H),B v⟫_ℂ at hS
      rwa [hw,hy] at hS
    have hx:x∈B†.domain:=LinearPMap.mem_adjoint_domain_of_exists x ⟨y,H⟩
    let z:B†.domain:=⟨x,hx⟩
    exact B†.mem_graph_iff.mpr ⟨z,rfl,LinearPMap.adjoint_apply_eq hDense z H⟩

lemma londonShiftedOperator_resolvent (A:H→ₗ.[ℂ]H)(r t:ℝ):
    londonRealResolvent (londonShiftedOperator A r) t ↔ londonRealResolvent A (t+r):=by
  unfold londonRealResolvent
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun x y=>?_⟩
    have H:=hB x y
    rw [londonShiftedOperator_graph] at H
    simpa only [Complex.ofReal_add,add_smul,add_assoc] using H
  · rintro ⟨B,hB⟩
    refine ⟨B,fun x y=>?_⟩
    rw [londonShiftedOperator_graph]
    simpa only [Complex.ofReal_add,add_smul,add_assoc] using hB x y

lemma londonShiftedOperator_spectrum (A:H→ₗ.[ℂ]H)(r t:ℝ):
    t∈londonRealSpectrum (londonShiftedOperator A r)↔t+r∈londonRealSpectrum A:=by
  change ¬londonRealResolvent (londonShiftedOperator A r) t↔¬londonRealResolvent A (t+r)
  rw [londonShiftedOperator_resolvent]

theorem londonShiftedOperator_spectral_bottom (A:H→ₗ.[ℂ]H)(r m:ℝ)
    (hM:IsGLB (londonRealSpectrum A) m):
    IsGLB (londonRealSpectrum (londonShiftedOperator A r)) (m-r):=by
  constructor
  · intro t ht
    have h:=hM.1 ((londonShiftedOperator_spectrum A r t).1 ht)
    linarith only [h]
  · intro n hn
    have H:n+r∈lowerBounds (londonRealSpectrum A):=by
      intro t ht
      have ht':t-r∈londonRealSpectrum (londonShiftedOperator A r):=by
        apply (londonShiftedOperator_spectrum A r (t-r)).2
        simpa only [sub_add_cancel] using ht
      have hh:=hn ht'
      linarith only [hh]
    have hh:=hM.2 H
    linarith only [hh]

#print axioms londonShiftedOperator_selfadjoint
#print axioms londonShiftedOperator_spectral_bottom
end
end LondonOperator
