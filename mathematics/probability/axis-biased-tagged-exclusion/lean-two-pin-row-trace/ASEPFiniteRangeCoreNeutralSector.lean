import ASEPFiniteRangeCoreDirectionalPair
import ASEPFiniteRangeTwoTriangleCycles
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCoreNeutralSector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:ASEPFiniteRangePositiveRate S)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p.rate z}:Set Site)=⊤)
    (D:Finset Site) (q:Site→ℝ)
    (hx:∑a∈D,q a*(a.1:ℝ)=0) (hy:∑a∈D,q a*(a.2:ℝ)=0):
    ∃C:ℝ,0≤C∧∀u v:asepFiniteRangeCommonCylinderCore,
      ‖∑a∈D,(q a:ℂ)*asepFiniteRangeCoreDirectionalPair ρ hρ hρ1 a u v‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p v‖:=by
  let N:=fun u=>‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p u‖
  let B:=asepFiniteRangeSectorBoundedSubmodule N (fun _=>norm_nonneg _)
  let L:=asepFiniteRangeCoreDirectionalPair ρ hρ hρ1
  have h0:L 0=0:=asepFiniteRangeCoreDirectionalPairZero ρ hρ hρ1
  have hPair(a:Site):L a+L (-a)∈B:=by
    by_cases ha:a=0
    · subst a;rw [neg_zero,h0,zero_add];exact B.zero_mem
    let v:=asepFiniteRangeTwoCycleVertices a ha
    let e:=asepFiniteRangeTwoCycleSuccessor
    have hdir:=asepFiniteRangeTwoCycleDirections a ha
    change v (e 0)-v 0=a∧v (e 1)-v 1= -a at hdir
    have hn(i:Fin 2):v i≠v (e i):=by
      intro H
      have H0:v (e i)-v i=0:=sub_eq_zero.mpr H.symm
      fin_cases i
      · exact ha (hdir.1.symm.trans H0)
      · exact ha (neg_eq_zero.mp (hdir.2.symm.trans H0))
    obtain ⟨C,hC,H⟩:=asepFiniteRangeCoreCycleSector v e hn ρ hρ hρ1 S hS p hgen
    refine ⟨C,hC,fun u w=>?_⟩
    have H1:=H u w
    rw [Fin.sum_univ_two,hdir.1,hdir.2] at H1
    exact H1
  have hTri(a b:Site):L a+L b+L (-(a+b))∈B:=by
    by_cases ha:a=0
    · subst a;simpa [h0] using hPair b
    by_cases hb:b=0
    · subst b;simpa [h0] using hPair a
    by_cases hab:a+b=0
    · have H:b= -a:=eq_neg_of_add_eq_zero_right hab
      rw [hab,neg_zero,h0,add_zero,H]
      exact hPair a
    let v:=asepFiniteRangeTriangleCycleVertices a b ha hb hab
    let e:=asepFiniteRangeTriangleCycleSuccessor
    have hdir:=asepFiniteRangeTriangleCycleDirections a b ha hb hab
    change v (e 0)-v 0=a∧v (e 1)-v 1=b∧v (e 2)-v 2= -(a+b) at hdir
    have hn(i:Fin 3):v i≠v (e i):=by
      intro H
      have H0:v (e i)-v i=0:=sub_eq_zero.mpr H.symm
      fin_cases i
      · exact ha (hdir.1.symm.trans H0)
      · exact hb (hdir.2.1.symm.trans H0)
      · exact hab (neg_eq_zero.mp (hdir.2.2.symm.trans H0))
    obtain ⟨C,hC,H⟩:=asepFiniteRangeCoreCycleSector v e hn ρ hρ hρ1 S hS p hgen
    refine ⟨C,hC,fun u w=>?_⟩
    have H1:=H u w
    rw [Fin.sum_univ_three,hdir.1,hdir.2.1,hdir.2.2] at H1
    simpa [add_assoc] using H1
  have H:=asepFiniteRangeNeutralCycleSpan B L h0 hPair hTri D q hx hy
  obtain ⟨C,hC,HC⟩:=H
  refine ⟨C,hC,fun u v=>?_⟩
  have H0:=HC u v
  simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul] at H0
  exact H0

#print axioms asepFiniteRangeCoreNeutralSector
end
end ASEPTwoPin
