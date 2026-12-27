import ChasmanCellMean

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_grid_sum_integral {d n:ℕ}(hn:0<n){f:(Fin d→ℝ)→ℝ}
    (hf:IntegrableOn f (actualOriginBall d) volume):
    (∑z:Fin d→Fin (2*n),∫x in plateGridCell z,f x)=∫x in actualOriginBall d,f x:=by
  rw [←plate_gridCell_union (d:=d) hn]
  exact (integral_iUnion_fintype plate_gridCell_measurable plate_gridCell_disjoint
    (fun z=>hf.mono_set inter_subset_left)).symm

lemma plate_cell_pair_sq {d:ℕ}{S:Set (Fin d→ℝ)}(hb:Bornology.IsBounded S)
    {F f:(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict S))(hf:MemLp f 2 (volume.restrict S)):
    (∫x in S,(F x-f x)^2)≤3*((∫x in S,(F x-plateCellMean S F)^2)+
      (∫x in S,(f x-plateCellMean S f)^2)+volume.real S*(plateCellMean S F-plateCellMean S f)^2):=by
  let μ:=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  let m:=plateCellMean S F
  let k:=plateCellMean S f
  have hA:Integrable (fun x=>(F x-m)^2) μ:=(hF.sub (memLp_const m)).integrable_sq
  have hB:Integrable (fun x=>(f x-k)^2) μ:=(hf.sub (memLp_const k)).integrable_sq
  have hC:Integrable (fun _:Fin d→ℝ=>(m-k)^2) μ:=integrable_const _
  have H:=integral_mono (hF.sub hf).integrable_sq
    (((hA.add hB).add hC).const_mul 3)
    (fun x=>show (F x-f x)^2≤3*((F x-m)^2+(f x-k)^2+(m-k)^2) by
      nlinarith only [sq_nonneg ((F x-m)+(f x-k)),sq_nonneg ((F x-m)-(m-k)),
        sq_nonneg ((f x-k)+(m-k))])
  rw [integral_const_mul] at H
  change _≤3*(∫x,((fun x:Fin d→ℝ=>(F x-m)^2)+(fun x=>(f x-k)^2)) x+(fun _:Fin d→ℝ=>(m-k)^2) x ∂μ) at H
  rw [integral_add (hA.add hB) hC] at H
  simp only [Pi.add_apply] at H
  rw [integral_add hA hB,integral_const,smul_eq_mul] at H
  rw [show μ.real univ=volume.real S from measureReal_restrict_apply_univ S] at H
  exact H

/-- The actual grid means determine L² up to a uniform diameter error
controlled by the two genuine weak-gradient norms. -/
theorem plate_grid_pair_bound {d n:ℕ}(hd:2≤d)(hn:0<n)
    (F f:(Fin d→ℝ)→ℝ)(G g:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hf:MemLp f 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hg:∀j,MemLp (g j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (hw:∀j,PlateWeakPartialOn (actualOriginBall d) j f (g j))
    {η:ℝ}(hη:0≤η)
    (hClose:∀z:Fin d→Fin (2*n),|plateCellMean (plateGridCell z) F-plateCellMean (plateGridCell z) f|≤η):
    (∫x in actualOriginBall d,(F x-f x)^2)≤
      6*((d:ℝ)/(n:ℝ))^2*(2:ℝ)^d*
        ((∑j,∫x in actualOriginBall d,(G j x)^2)+(∑j,∫x in actualOriginBall d,(g j x)^2))+
      3*volume.real (actualOriginBall d)*η^2:=by
  let μ:=volume.restrict (actualOriginBall d)
  let C:ℝ:=2*((d:ℝ)/(n:ℝ))^2*(2:ℝ)^d
  have hC:0≤C:=by unfold C;positivity
  have hB(z:Fin d→Fin (2*n)):Bornology.IsBounded (plateGridCell z):=
    (actual_radiusBall_bounded d 1).subset (by
      rw [←actual_originBall_eq_radiusBall];exact inter_subset_left)
  have hμ(z:Fin d→Fin (2*n)):volume.restrict (plateGridCell z)≤μ:=
    Measure.restrict_mono inter_subset_left le_rfl
  have HH(z:Fin d→Fin (2*n)):(∫x in plateGridCell z,(F x-f x)^2)≤
      3*(C*(∑j,∫x in plateGridCell z,(G j x)^2)+
        C*(∑j,∫x in plateGridCell z,(g j x)^2)+volume.real (plateGridCell z)*η^2):=by
    have H:=plate_cell_pair_sq (hB z) (hF.mono_measure (hμ z)) (hf.mono_measure (hμ z))
    have HA:=plate_cell_mean_error_bound hd (plate_gridCell_measurable z) (plate_gridCell_convex z)
      inter_subset_left (show 0≤(d:ℝ)/(n:ℝ) by positivity)
      (fun _ hx _ hy=>plate_gridCell_diameter (by omega) hn z hx hy) F G hF hG hW
    have HB:=plate_cell_mean_error_bound hd (plate_gridCell_measurable z) (plate_gridCell_convex z)
      inter_subset_left (show 0≤(d:ℝ)/(n:ℝ) by positivity)
      (fun _ hx _ hy=>plate_gridCell_diameter (by omega) hn z hx hy) f g hf hg hw
    have HC:=mul_le_mul_of_nonneg_left (show (plateCellMean (plateGridCell z) F-
      plateCellMean (plateGridCell z) f)^2≤η^2 by
        rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hClose z) 2)
      (show 0≤volume.real (plateGridCell z) from measureReal_nonneg)
    change _≤C*∑j,∫x in plateGridCell z,(G j x)^2 at HA
    change _≤C*∑j,∫x in plateGridCell z,(g j x)^2 at HB
    linarith only [H,HA,HB,HC]
  have HS_G:(∑z:Fin d→Fin (2*n),∑j,∫x in plateGridCell z,(G j x)^2)=
      ∑j,∫x in actualOriginBall d,(G j x)^2:=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>plate_grid_sum_integral hn (hG j).integrable_sq)
  have HS_g:(∑z:Fin d→Fin (2*n),∑j,∫x in plateGridCell z,(g j x)^2)=
      ∑j,∫x in actualOriginBall d,(g j x)^2:=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>plate_grid_sum_integral hn (hg j).integrable_sq)
  have HV:(∑z:Fin d→Fin (2*n),volume.real (plateGridCell z))=volume.real (actualOriginBall d):=by
    letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
    have hv:=plate_grid_sum_integral hn (show IntegrableOn (fun _:Fin d→ℝ=>(1:ℝ)) (actualOriginBall d) volume from integrable_const _)
    simpa only [setIntegral_one_eq_measureReal] using hv
  have H0:=plate_grid_sum_integral hn (hF.sub hf).integrable_sq
  change (∑z:Fin d→Fin (2*n),∫x in plateGridCell z,(F x-f x)^2)=(∫x in actualOriginBall d,(F x-f x)^2) at H0
  -- rewrite RHS explicitly via additive sum distribution
  calc
    _≤∑z:Fin d→Fin (2*n),3*(C*(∑j,∫x in plateGridCell z,(G j x)^2)+
        C*(∑j,∫x in plateGridCell z,(g j x)^2)+volume.real (plateGridCell z)*η^2):=by
      rw [←H0];exact Finset.sum_le_sum (fun z _=>HH z)
    _=_:=by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul,HS_G,HS_g,HV]
      unfold C;ring

#print axioms plate_grid_pair_bound
end
end ChasmanFreePlate
