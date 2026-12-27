import LondonActualCompactSpinLinearCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]

lemma londonZeroWeakDirection (F:(S→LondonSpace)→ℝ):
    londonWeakDirectional (londonManyMeasure μ S) 0 F (fun _=>0):=by
  intro φ hφ hc
  simp only [zero_mul,integral_zero,smul_zero,add_zero,deriv_const,mul_zero,neg_zero]

/-- Compact physical fermion/spin smooth waves are L²-dense in the
entire literal a.e. constrained space, without assuming H¹ regularity
of the target. Use a zero weak direction in the simultaneous smoothing
theorem, so only mass convergence is requested. -/
theorem actual_london_spin_sector_L2_dense
    (F:LondonRawSpinWave (S:=S))(hF:∀σ,Measurable (fun q=>F q σ))
    (hLp:∀σ,MemLp (fun q=>F q σ) 2 (londonManyMeasure μ S))
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hA:londonWeakFermionic μ F)(hE:londonWeakSpinEigen μ A c F)
    {ε:ℝ}(he:0<ε):
    ∃f:LondonCompactSpinCore A c,∀σ,(∫q,‖f.val q σ-F q σ‖^2 ∂londonManyMeasure μ S)<ε:=by
  let b:Unit→LondonSpace:=fun _=>0
  let U:LondonPhysicalWeakSpinData (S:=S) μ b:={
    wave:=F
    slopes:=fun _ _ _ _=>0
    wave_measurable:=hF
    slopes_measurable:=fun _ _ _=>measurable_const
    wave_memLp:=hLp
    slopes_memLp:=fun _ _ _=>MemLp.zero
    weak_re:=fun σ i j=>by
      change londonWeakDirectional (londonManyMeasure μ S) (Pi.single i (b j)) (fun q=>(F q σ).re) (fun _=>0)
      rw [show (Pi.single i (b j):S→LondonSpace)=0 by unfold b;simp]
      exact londonZeroWeakDirection μ _
    weak_im:=fun σ i j=>by
      change londonWeakDirectional (londonManyMeasure μ S) (Pi.single i (b j)) (fun q=>(F q σ).im) (fun _=>0)
      rw [show (Pi.single i (b j):S→LondonSpace)=0 by unfold b;simp]
      exact londonZeroWeakDirection μ _}
  obtain ⟨f,hf,hfa,hfe,hnear,_⟩:=actual_london_global_spin_sector_H1_dense μ b U A c hA hE he
  exact ⟨⟨f,⟨hf,hfa,hfe⟩⟩,hnear⟩

#print axioms actual_london_spin_sector_L2_dense
end
end LondonLower
