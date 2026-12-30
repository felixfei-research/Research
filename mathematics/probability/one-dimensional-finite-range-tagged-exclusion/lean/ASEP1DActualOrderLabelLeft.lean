import ASEP1DGapShiftPalmPreserving
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labTwoSided (ζ:ℤ→Bool):Prop:=(∀k:ℤ,∃x≥k,ζ x=true)∧(∀k:ℤ,∃x≤k,ζ x=true)
theorem palmOccupation_twoSided (η:ℤ→Bool) (h:labTwoSided η):labTwoSided (palmOccupation η):=by
  constructor
  · intro k;obtain ⟨x,hx,he⟩:=h.1 (max k 0)
    refine ⟨unsqueeze x,?_,?_⟩
    · have hx0:0≤x:=(le_max_right _ _).trans hx
      unfold unsqueeze;rw [if_pos hx0];omega
    · simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using he
  · intro k;obtain ⟨x,hx,he⟩:=h.2 (min k (-1))
    refine ⟨unsqueeze x,?_,?_⟩
    · have hx0:x<0:=by omega
      unfold unsqueeze;rw [if_neg (by omega)];omega
    · simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using he
theorem labTwoSided_translate (ζ:ℤ→Bool) (h:labTwoSided ζ) (X:ℤ):labTwoSided (fun x=>ζ (x-X)):=by
  constructor
  · intro k;obtain ⟨x,hx,he⟩:=h.1 (k-X);exact ⟨x+X,by omega,by simpa using he⟩
  · intro k;obtain ⟨x,hx,he⟩:=h.2 (k-X);exact ⟨x+X,by omega,by simpa using he⟩
theorem labTwoSided_twoSiteReverse (ζ ξ:ℤ→Bool) (u v:ℤ) (h:labTwoSided ξ)
    (hEq:∀x:ℤ,x≠u→x≠v→ζ x=ξ x):labTwoSided ζ:=by
  constructor
  · intro k
    obtain ⟨x,hx,he⟩:=h.1 (max k (max u v+1))
    refine ⟨x,by omega,?_⟩
    rw [hEq x (by omega) (by omega),he]
  · intro k
    obtain ⟨x,hx,he⟩:=h.2 (min k (min u v-1))
    refine ⟨x,by omega,?_⟩
    rw [hEq x (by omega) (by omega),he]
theorem actualLabLeftInfiniteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→labTwoSided (labLeft S a t):=by
  filter_upwards [actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp,actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp] with a ha henv
  intro t ht
  have H:labTwoSided (actualLabOccupation S a t):=labTwoSided_translate _ (palmOccupation_twoSided _ (henv t)) _
  rcases ha t ht with he|⟨z,hz,u,hn,h1,h2,h3,h4⟩
  · rw [←he.2];exact H
  · apply labTwoSided_twoSiteReverse (labLeft S a t) (actualLabOccupation S a t) u (u+z) H
    intro x hx hx';rw [h3];simp [ordinaryJump,hx,hx']
theorem leftTagOccupiedAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→labLeft S a t (tagLeft S a t)=true:=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a ha
  intro t ht
  obtain ⟨l,hl,X,hX⟩:=ha.1 t ht
  have h1:tagLeft S a t=X:=localLeftValue_eq _ _ ⟨l,hl,hX⟩
  obtain ⟨r,hr,b,hb⟩:=ha.2.2.1 (tagLeft S a t) t ht
  have h2:labLeft S a t (tagLeft S a t)=b:=localLeftValue_eq _ _ ⟨r,hr,hb⟩
  obtain ⟨s,hs,hst⟩:=exists_between (max_lt hl hr)
  have H:=positionAt_present S a s
  rw [hX s ((le_max_left _ _).trans_lt hs) hst,←h1,hb s ((le_max_right _ _).trans_lt hs) hst] at H
  exact h2.trans H
def leftEnv (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ→Bool:=
  fun x=>labLeft S a t (tagLeft S a t+unsqueeze x)
theorem leftEnv_palm (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (h:labLeft S a t (tagLeft S a t)=true) (x:ℤ):
    palmOccupation (leftEnv S a t) x=labLeft S a t (tagLeft S a t+x):=by
  unfold palmOccupation leftEnv
  by_cases hx:x=0
  · subst x;simp [h]
  · rw [if_neg hx,unsqueeze_squeeze x hx]
theorem leftEnv_twoSided (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (h:labTwoSided (labLeft S a t)):labTwoSided (leftEnv S a t):=by
  let X:=tagLeft S a t
  constructor
  · intro k
    obtain ⟨x,hx,he⟩:=h.1 (X+max k 0+1)
    have hn:x-X≠0:=by omega
    refine ⟨squeeze (x-X),?_,?_⟩
    · unfold squeeze;rw [if_pos (by omega)];omega
    · unfold leftEnv;change labLeft S a t (X+unsqueeze (squeeze (x-X)))=true
      rw [unsqueeze_squeeze _ hn,show X+(x-X)=x by omega,he]
  · intro k
    obtain ⟨x,hx,he⟩:=h.2 (X+min k (-1))
    have hn:x-X≠0:=by omega
    refine ⟨squeeze (x-X),?_,?_⟩
    · unfold squeeze;rw [if_neg (by omega)];omega
    · unfold leftEnv;change labLeft S a t (X+unsqueeze (squeeze (x-X)))=true
      rw [unsqueeze_squeeze _ hn,show X+(x-X)=x by omega,he]
#print axioms palmOccupation_twoSided
#print axioms labTwoSided_translate
#print axioms labTwoSided_twoSiteReverse
#print axioms actualLabLeftInfiniteAE
#print axioms leftTagOccupiedAE
#print axioms leftEnv_palm
#print axioms leftEnv_twoSided
end
end ASEP1D
