import ScottTFKineticVariation

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

def tfNuclearEnergy {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ)(f:X→ℝ):ℝ :=
  ∑ j, α j*Z*tfScreen f (R j)

theorem tf_nuclear_mix {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ){f g:X→ℝ}
    (hf:TFDensity f)(hg:TFDensity g)(t:ℝ):
    tfNuclearEnergy R α Z (tfMix f g t)=(1-t)*tfNuclearEnergy R α Z f+t*tfNuclearEnergy R α Z g:=by
  unfold tfNuclearEnergy
  rw [tf_mix_eq,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [tf_screen_affine hf hg]
  ring

/-- Actual directional derivative of the full physical energy, with the true
Coulomb cross interaction, not an assumed variational derivative. The
variation is admissible on [0,1], while the literal expressions extend to ℝ. -/
theorem tf_actual_energy_mix_derivative {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ)
    {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g):
    HasDerivAt (fun t:ℝ=>tfPhysicalEnergy R α Z k (tfMix f g t))
      (k*(∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x))+tfCross f g-tfCross f f-
        (tfNuclearEnergy R α Z g-tfNuclearEnergy R α Z f)) 0:=by
  have K:= (tf_kinetic_mix_derivative hf hg).2.const_mul k
  let hF:=tfHartreeEnergy f
  let hG:=tfHartreeEnergy g
  let hFG:=tfCross f g
  let hNf:=tfNuclearEnergy R α Z f
  let hNg:=tfNuclearEnergy R α Z g
  let s:=fun t:ℝ=>1-t
  have hs:HasDerivAt s (-1) 0:=by
    simpa [s] using (hasDerivAt_id (0:ℝ)).const_sub 1
  have ht:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id _
  have H1:=((hs.pow 2).mul_const hF)
  have H2:HasDerivAt (fun t=>s t*t*hFG) hFG 0:=by
    convert ((hs.mul ht).mul_const hFG) using 1 <;> simp [s,Pi.mul_apply]
  have H3:=((ht.pow 2).mul_const hG)
  have H4:=((hs.mul_const hNf).add (ht.mul_const hNg))
  have H:HasDerivAt (fun t=>k*(∫ x,(tfMix f g t x)^((5:ℝ)/3))+
        ((s t)^2*hF+s t*t*hFG+t^2*hG)-(s t*hNf+t*hNg))
      (k*(∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x))+(-2*hF+hFG)-(-hNf+hNg)) 0:=by
    convert (K.add ((H1.add H2).add H3)).sub H4 using 1 <;> simp [s,Pi.add_apply,Pi.sub_apply,Pi.pow_apply] <;> ring
  have HE:∀ t:ℝ, tfPhysicalEnergy R α Z k (tfMix f g t)=k*(∫ x,(tfMix f g t x)^((5:ℝ)/3))+
        ((s t)^2*hF+s t*t*hFG+t^2*hG)-(s t*hNf+t*hNg) := by
    intro t
    change k*(∫ x,(tfMix f g t x)^((5:ℝ)/3))+tfHartreeEnergy (tfMix f g t)-tfNuclearEnergy R α Z (tfMix f g t)=_
    rw [tf_nuclear_mix R α Z hf hg t,tf_mix_eq,tf_hartree_affine hf hg]
  have hC:tfCross f f=2*hF:=by unfold tfCross;dsimp [hF,tfHartreeEnergy];ring
  rw [hC]
  convert H.congr_of_eventuallyEq (Eventually.of_forall HE) using 1
  dsimp [hFG,hNg,hNf]
  ring

end
end ScottKinetic

#print axioms ScottKinetic.tf_nuclear_mix
#print axioms ScottKinetic.tf_actual_energy_mix_derivative
