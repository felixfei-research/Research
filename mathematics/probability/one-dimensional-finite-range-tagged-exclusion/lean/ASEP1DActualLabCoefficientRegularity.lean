import ASEP1DActualLabAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def labPhysicalSupport (R:ℤ) (F:(ℤ→Bool)→ℝ):Prop:=
  ∀η ξ,(∀x:ℤ,|x|≤R→η x=ξ x)→F η=F ξ
theorem labJumpIncrement_support (R:ℤ) (u w:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    labPhysicalSupport R (fun η=>F (ordinaryJump η u (u+w))-F η):=by
  intro η ξ h
  dsimp only
  rw [hF η ξ h]
  congr 1
  apply hF
  intro x hx
  unfold ordinaryJump
  split_ifs <;> simp [h x hx]
theorem labJumpIncrement_far (R L:ℤ) (u w:ℤ) (hw:|w|≤L) (hu:R+L < |u|) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool):
    F (ordinaryJump η u (u+w))=F η:=by
  apply hF
  intro x hx
  have hL : 0 ≤ L := (abs_nonneg w).trans hw
  have h1:x≠u:=by intro he;subst x;omega
  have h2:x≠u+w:=by
    intro he
    have hle:|u| ≤ |x| + |w|:=by
      have h':u=x-w:=by omega
      rw [h']
      exact abs_sub x w
    omega
  simp [ordinaryJump,h1,h2]
def labArrowCoefficientBefore (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  F (ordinaryJump (labLeft S a t) (tagLeft S a t+b) (tagLeft S a t+b+w))-F (labLeft S a t)
theorem labArrowCoefficient_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (b w R:ℤ) (hR:0≤R) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→leftConstantAt (labArrowCoefficient S b w F a) t (labArrowCoefficientBefore S b w F a t))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labArrowCoefficient S b w F a v=labArrowCoefficient S b w F a t):=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a h
  let W:=Finset.Icc (-R) R
  constructor
  · intro t ht
    obtain ⟨l,hl,X,hX⟩:=h.1 t ht
    have hXL:tagLeft S a t=X:=localLeftValue_eq _ _ ⟨l,hl,hX⟩
    have hL:∀x:ℤ,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualLabOccupation S a v x=labLeft S a t x:=by
      intro x
      obtain ⟨r,hr,c,hc⟩:=h.2.2.1 x t ht
      have he:labLeft S a t x=c:=localLeftValue_eq _ _ ⟨r,hr,hc⟩
      exact ⟨r,hr,fun v hv hvt=>(hc v hv hvt).trans he.symm⟩
    obtain ⟨r,hr,hW⟩:=finiteIntLeftWindow (actualLabOccupation S a) (labLeft S a t) t ht hL W
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    unfold labArrowCoefficient labArrowCoefficientBefore
    rw [hX v ((le_max_left _ _).trans_lt hv) hvt,hXL]
    exact labJumpIncrement_support R (X+b) w F hF _ _
      (fun x hx=>hW v ((le_max_right _ _).trans_lt hv) hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
  · intro t
    obtain ⟨l,hl,hX⟩:=h.2.1 t
    obtain ⟨r,hr,hW⟩:=finiteIntRightWindow (actualLabOccupation S a) t (fun x=>h.2.2.2 x t) W
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    unfold labArrowCoefficient
    rw [hX v hv (hvt.trans_le (min_le_left _ _))]
    exact labJumpIncrement_support R (tagPosition S a t+b) w F hF _ _
      (fun x hx=>hW v hv (hvt.trans_le (min_le_right _ _)) x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
#print axioms labJumpIncrement_support
#print axioms labJumpIncrement_far
#print axioms labArrowCoefficient_locallyRegAE
end
end ASEP1D
