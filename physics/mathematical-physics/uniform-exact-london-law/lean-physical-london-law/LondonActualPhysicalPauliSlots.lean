import LondonActualCoordinateAntisymOrthogonal
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

lemma london_pauli_real_l2_pairing {Y:Type*} [MeasurableSpace Y](ν:Measure Y)
    (f g:Y→ℝ)(hf:MemLp f 2 ν)(hg:MemLp g 2 ν):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫x:Y,f x*g x ∂ν:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [mul_comm]

lemma london_pauli_real_l2_norm_sq {Y:Type*} [MeasurableSpace Y](ν:Measure Y)
    (f:Y→ℝ)(hf:MemLp f 2 ν):‖hf.toLp f‖^2=∫x:Y,(f x)^2 ∂ν:=by
  rw [←real_inner_self_eq_norm_sq,london_pauli_real_l2_pairing ν f f hf hf]
  simp_rw [pow_two]

/-- A genuine Bessel estimate for the overlap projections, with
orthogonality only required for the specific wave under examination.
No global mutual orthogonality of different spatial projection
operators is incorrectly assumed. -/
theorem london_specific_wave_bessel {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f:H)(s:Finset S)(p:S→H)
    (hP:∀i∈s,⟪f,p i⟫_ℝ=‖p i‖^2)
    (hOrth:∀i∈s,∀j∈s,i≠j→⟪p i,p j⟫_ℝ=0):
    (∑i∈s,‖p i‖^2)≤‖f‖^2:=by
  let z:=∑i∈s,p i
  have hF:⟪f,z⟫_ℝ=∑i∈s,‖p i‖^2:=by
    unfold z
    rw [inner_sum]
    exact Finset.sum_congr rfl hP
  have hZ:‖z‖^2=∑i∈s,‖p i‖^2:=by
    rw [←real_inner_self_eq_norm_sq]
    unfold z
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum,Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j hj hji
      exact hOrth i hi j hj (Ne.symm hji)
    · intro H
      exact (H hi).elim
  have hh:=real_inner_le_norm f z
  rw [hF,←hZ] at hh
  have H:‖z‖≤‖f‖:=by
    by_contra hn
    have hn':‖f‖<‖z‖:=lt_of_not_ge hn
    have hN:0<‖z‖:=lt_of_le_of_lt (norm_nonneg _) hn'
    nlinarith only [hh,mul_pos (sub_pos.mpr hn') hN]
  rw [←hZ]
  exact pow_le_pow_left₀ (norm_nonneg _) H 2

/-- For every fixed spin configuration with genuine same-spin exchange
antisymmetry, the actual normalized orbital can carry at most two
electrons in expectation. This is the literal two spin slots used
by the ionic energy comparison. -/
theorem actual_london_two_spin_pauli_occupation (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:(S→X)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))
    (σ:S→Fin 2)(hAnti:∀i j:S,i≠j→σ i=σ j→∀x:S→X,F (fun k:S=>x (Equiv.swap i j k))= -F x):
    (∑i:S,∫x:S→X,(londonCoordinateGroundProj μ g F i x)^2 ∂Measure.pi (fun _:S=>μ))≤
      2*(∫x:S→X,(F x)^2 ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let P:=londonCoordinateGroundProj μ g F
  have hPM(i:S):MemLp (P i) 2 ν:=(actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF i).2.1
  let p:=fun i:S=>(hPM i).toLp (P i)
  let f:=hF.toLp F
  have hN(i:S):‖p i‖^2=∫x:S→X,(P i x)^2 ∂ν:=london_pauli_real_l2_norm_sq ν _ _
  have hF2:‖f‖^2=∫x:S→X,(F x)^2 ∂ν:=london_pauli_real_l2_norm_sq ν _ _
  have hOv(i:S):⟪f,p i⟫_ℝ=‖p i‖^2:=by
    rw [hN,london_pauli_real_l2_pairing ν F (P i) hF (hPM i)]
    exact (actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF i).2.2.1
  let A:=Finset.univ.filter (fun i:S=>σ i=0)
  let B:=Finset.univ.filter (fun i:S=>σ i=1)
  have hBess(t:Fin 2): (∑i∈Finset.univ.filter (fun i:S=>σ i=t),‖p i‖^2)≤‖f‖^2:=by
    apply london_specific_wave_bessel f _ p (fun i _=>hOv i)
    intro i hi j hj hij
    have hi':σ i=t:=(Finset.mem_filter.mp hi).2
    have hj':σ j=t:=(Finset.mem_filter.mp hj).2
    rw [london_pauli_real_l2_pairing ν (P i) (P j) (hPM i) (hPM j)]
    exact actual_london_coordinate_ground_antisym_orthogonal μ g hgM hg hNorm F hFM hF i j hij (hAnti i j hij (hi'.trans hj'.symm))
  have hDis:Disjoint A B:=by
    apply Finset.disjoint_left.2
    intro i h1 h2
    have h0:σ i=0:=(Finset.mem_filter.mp h1).2
    have h1':σ i=1:=(Finset.mem_filter.mp h2).2
    omega
  have hAll:A∪B=Finset.univ:=by
    ext i
    unfold A B
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    have H:∀t:Fin 2,t=0∨t=1:=by intro t;fin_cases t <;> simp
    exact H (σ i)
  have hSum:(∑i:S,‖p i‖^2)=(∑i∈A,‖p i‖^2)+(∑i∈B,‖p i‖^2):=by
    rw [←Finset.sum_union hDis,hAll]
  have H:(∑i:S,‖p i‖^2)≤2*‖f‖^2:=by rw [hSum];linarith only [hBess 0,hBess 1]
  simp_rw [hN,hF2] at H
  exact H

#print axioms actual_london_two_spin_pauli_occupation
end
end LondonLower
