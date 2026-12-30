import ASEP1DActualLabFiniteJumps
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def leftConstantAt {β:Type*} (f:NNReal→β) (t:NNReal) (b:β):Prop:=
  ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→f v=b
def localLeftValue {β:Type*} (f:NNReal→β) (t:NNReal):β:=
  if h:∃b,leftConstantAt f t b then Classical.choose h else f t
theorem leftConstant_unique {β:Type*} (f:NNReal→β) (t:NNReal) {b c:β} (hb:leftConstantAt f t b) (hc:leftConstantAt f t c):b=c:=by
  obtain ⟨l,hl,hb'⟩:=hb
  obtain ⟨r,hr,hc'⟩:=hc
  obtain ⟨v,hv,hvt⟩:=exists_between (max_lt hl hr)
  exact (hb' v ((le_max_left _ _).trans_lt hv) hvt).symm.trans (hc' v ((le_max_right _ _).trans_lt hv) hvt)
theorem localLeftValue_eq {β:Type*} (f:NNReal→β) (t:NNReal) {b:β} (h:leftConstantAt f t b):
    localLeftValue f t=b:=by
  have he:∃b,leftConstantAt f t b:=⟨b,h⟩
  unfold localLeftValue;rw [dif_pos he]
  exact leftConstant_unique f t (Classical.choose_spec he) h
theorem localLeftValue_constant {β:Type*} (f:NNReal→β) (t:NNReal) (h:∃b,leftConstantAt f t b):
    leftConstantAt f t (localLeftValue f t):=by unfold localLeftValue;rw [dif_pos h];exact Classical.choose_spec h
theorem localHasJump_iff_leftValue {β:Type*} (f:NNReal→β) (t:NNReal) (h:∃b,leftConstantAt f t b):
    localHasJump f t↔f t≠localLeftValue f t:=by
  constructor
  · rintro ⟨l,hl,b,hb,hn⟩
    rw [localLeftValue_eq f t ⟨l,hl,hb⟩];exact hn
  · intro hn
    obtain ⟨l,hl,hb⟩:=localLeftValue_constant f t h
    exact ⟨l,hl,localLeftValue f t,hb,hn⟩
def labLeft (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ→Bool:=
  fun x=>localLeftValue (fun s=>actualLabOccupation S a s x) t
def tagLeft (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  localLeftValue (tagPosition S a) t
theorem actualLabJump_leftValueAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      ((tagPosition S a t=tagLeft S a t∧actualLabOccupation S a t=labLeft S a t)∨
       ∃z∈S,∃x:ℤ,z≠0∧labLeft S a t x=true∧labLeft S a t (x+z)=false∧
         actualLabOccupation S a t=ordinaryJump (labLeft S a t) x (x+z)∧
         tagPosition S a t=(if tagLeft S a t=x then x+z else tagLeft S a t)):=by
  filter_upwards [actualLabAllJumpPhysical S hS ρ hρ hρ1 p hp] with a ha
  intro t ht
  obtain ⟨X,ζ,hX,hζ,hj⟩:=ha t ht
  have hX':tagLeft S a t=X:=localLeftValue_eq _ _ hX
  have hζ':labLeft S a t=ζ:=by
    funext x
    exact localLeftValue_eq _ _ (hζ x)
  rwa [hX',hζ']
#print axioms leftConstant_unique
#print axioms localLeftValue_eq
#print axioms localLeftValue_constant
#print axioms localHasJump_iff_leftValue
#print axioms actualLabJump_leftValueAE
end
end ASEP1D
