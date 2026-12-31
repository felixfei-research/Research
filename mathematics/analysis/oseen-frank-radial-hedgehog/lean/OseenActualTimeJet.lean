import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
namespace OseenStability

structure JetAtZero (f:ℝ→ℝ) (a b c:ℝ) : Prop where
  value : f 0=a
  derivative : ∃ d:ℝ→ℝ,(∀ t,HasDerivAt f (d t) t) ∧ d 0=b ∧ HasDerivAt d c 0

theorem JetAtZero.first {f:ℝ→ℝ} {a b c:ℝ} (h:JetAtZero f a b c) : HasDerivAt f b 0 := by
  obtain ⟨d,hd,h0,h2⟩:=h.derivative
  rw [←h0];exact hd 0
theorem JetAtZero.second {f:ℝ→ℝ} {a b c:ℝ} (h:JetAtZero f a b c) : HasDerivAt (deriv f) c 0 := by
  obtain ⟨d,hd,h0,h2⟩:=h.derivative
  have he:deriv f=d:=funext (fun t=>(hd t).deriv)
  rwa [he]
theorem jet_const (a:ℝ) : JetAtZero (fun _=>a) a 0 0 := by
  exact ⟨rfl,⟨fun _=>0,fun t=>hasDerivAt_const t a,rfl,hasDerivAt_const 0 0⟩⟩
theorem jet_id : JetAtZero (fun t=>t) 0 1 0 := by
  exact ⟨rfl,⟨fun _=>1,fun t=>hasDerivAt_id t,rfl,hasDerivAt_const 0 1⟩⟩

theorem JetAtZero.add {f g:ℝ→ℝ} {a b c d e z:ℝ}
    (hf:JetAtZero f a b c) (hg:JetAtZero g d e z) :
    JetAtZero (fun t=>f t+g t) (a+d) (b+e) (c+z) := by
  obtain ⟨F,hF,hF0,hF2⟩:=hf.derivative
  obtain ⟨G,hG,hG0,hG2⟩:=hg.derivative
  exact ⟨by rw [hf.value,hg.value],⟨fun t=>F t+G t,fun t=>(hF t).add (hG t),by simp only [hF0,hG0],hF2.add hG2⟩⟩

theorem JetAtZero.neg {f:ℝ→ℝ} {a b c:ℝ} (hf:JetAtZero f a b c) :
    JetAtZero (fun t=>-f t) (-a) (-b) (-c) := by
  obtain ⟨F,hF,hF0,hF2⟩:=hf.derivative
  exact ⟨by rw [hf.value],⟨fun t=>-F t,fun t=>(hF t).neg,by simp only [hF0],hF2.neg⟩⟩

theorem JetAtZero.sub {f g:ℝ→ℝ} {a b c d e z:ℝ}
    (hf:JetAtZero f a b c) (hg:JetAtZero g d e z) :
    JetAtZero (fun t=>f t-g t) (a-d) (b-e) (c-z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem JetAtZero.mul {f g:ℝ→ℝ} {a b c d e z:ℝ}
    (hf:JetAtZero f a b c) (hg:JetAtZero g d e z) :
    JetAtZero (fun t=>f t*g t) (a*d) (b*d+a*e) (c*d+2*b*e+a*z) := by
  obtain ⟨F,hF,hF0,hF2⟩:=hf.derivative
  obtain ⟨G,hG,hG0,hG2⟩:=hg.derivative
  refine ⟨by rw [hf.value,hg.value],⟨fun t=>F t*g t+f t*G t,fun t=>(hF t).mul (hG t),by simp only [hF0,hG0,hf.value,hg.value],?_⟩⟩
  convert ((hF2.mul (hG 0)).add ((hF 0).mul hG2)) using 1
  rw [hF0,hG0,hf.value,hg.value];ring

theorem JetAtZero.sq {f:ℝ→ℝ} {a b c:ℝ} (hf:JetAtZero f a b c) :
    JetAtZero (fun t=>(f t)^2) (a^2) (2*a*b) (2*b^2+2*a*c) := by
  convert hf.mul hf using 1 <;> try ring

def normalizer (s t:ℝ) : ℝ := (Real.sqrt (1+s*t^2))⁻¹
theorem normDenom_pos (s t:ℝ) (hs:0≤s) : 0<1+s*t^2 := by positivity
theorem normalizer_derivative (s:ℝ) (hs:0≤s) (t:ℝ) :
    HasDerivAt (normalizer s) (-s*t*(normalizer s t)^3) t := by
  have hd := (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2 |>.const_mul s)
  have hp:=normDenom_pos s t hs
  have hr:=hd.sqrt hp.ne'
  have hi:=hr.inv (Real.sqrt_pos.2 hp).ne'
  unfold normalizer
  convert hi using 1
  simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  have hroot: (Real.sqrt (1+s*t^2))^2=1+s*t^2:=Real.sq_sqrt hp.le
  field_simp [(Real.sqrt_pos.2 hp).ne']
  <;> ring

theorem jet_normalizer (s:ℝ) (hs:0≤s) : JetAtZero (normalizer s) 1 0 (-s) := by
  have h0:normalizer s 0=1:=by simp [normalizer]
  refine ⟨h0,⟨fun t=>-s*t*(normalizer s t)^3,normalizer_derivative s hs,by simp [h0],?_⟩⟩
  have h1:=normalizer_derivative s hs 0
  convert ((hasDerivAt_id 0).const_mul (-s)).mul (h1.pow 3) using 1
  simp [h0]

#print axioms jet_normalizer
#print axioms JetAtZero.mul
end OseenStability
