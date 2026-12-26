import LondonActualLogcellLocalCutoffs
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

def londonGlobalIMS (y:S→E)(ℓ:S→ℝ):Option S→E→ℝ:=
  fun k x=>k.elim (1+∑i:S,(londonIMSComplement (ℓ i) (x-y i)-1)) (fun i=>londonIMSAtom (ℓ i) (x-y i))

lemma london_global_ims_other_outside (y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j))(x:E)(i j:S)(hij:j≠i)(hi:‖x-y i‖<3*ℓ i/4):
    3*ℓ j/4≤‖x-y j‖:=by
  have H:=dist_triangle (y i) x (y j)
  rw [dist_comm (y i) x] at H
  simp only [dist_eq_norm] at H
  have H':=hsep i j hij.symm
  rw [dist_eq_norm] at H'
  linarith only [H,H',hi,hℓ i,hℓ j]

/-- Actual separated radial IMS partition: all single-particle
squared cutoff weights sum to one, and nonzero exterior support is
outside every inner half-radius. No arbitrary cutoffs are assumed. -/
theorem actual_london_global_logcell_cutoffs (y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j)):
    (∀k,ContDiff ℝ 1 (londonGlobalIMS y ℓ k))∧
    (∀x:E,∑k:Option S,(londonGlobalIMS y ℓ k x)^2=1)∧
    (∀i:S,∀x:E,3*ℓ i/4≤‖x-y i‖→londonGlobalIMS y ℓ (some i) x=0)∧
    (∀i:S,∀x:E,‖x-y i‖≤ℓ i/2→londonGlobalIMS y ℓ none x=0):=by
  have hCore(i:S):=actual_london_logcell_cutoff_core (E:=E) (hℓ i)
  have hSome(i:S)(x:E):londonGlobalIMS y ℓ (some i) x=londonIMSAtom (ℓ i) (x-y i):=rfl
  have hNone(x:E):londonGlobalIMS y ℓ none x=1+∑i:S,(londonIMSComplement (ℓ i) (x-y i)-1):=rfl
  have hC(i:S):ContDiff ℝ 1 (fun x:E=>londonIMSComplement (ℓ i) (x-y i)):=(hCore i).2.2.1.comp (contDiff_id.sub contDiff_const)
  have hA(i:S):ContDiff ℝ 1 (fun x:E=>londonIMSAtom (ℓ i) (x-y i)):=(hCore i).2.1.comp (contDiff_id.sub contDiff_const)
  have hOutside(i:S)(x:E)(h:3*ℓ i/4≤‖x-y i‖):londonIMSAtom (ℓ i) (x-y i)=0∧londonIMSComplement (ℓ i) (x-y i)=1:=
    (hCore i).2.2.2.2.2 _ h
  have hNoneLocal(i:S)(x:E)(hi:‖x-y i‖<3*ℓ i/4):londonGlobalIMS y ℓ none x=londonIMSComplement (ℓ i) (x-y i):=by
    rw [hNone,Finset.sum_eq_single i]
    · ring
    · intro j _ hj
      rw [(hOutside j x (london_global_ims_other_outside y ℓ hℓ hsep x i j hj hi)).2];norm_num
    · simp
  refine ⟨?_,?_,fun i x h=>(hOutside i x h).1,?_⟩
  · intro k;cases k with
    | none=>exact contDiff_const.add (ContDiff.sum (fun i _=>(hC i).sub contDiff_const))
    | some i=>exact hA i
  · intro x
    rw [Fintype.sum_option]
    simp_rw [hSome]
    by_cases hx:∃i:S,‖x-y i‖<3*ℓ i/4
    · obtain ⟨i,hi⟩:=hx
      rw [hNoneLocal i x hi,Finset.sum_eq_single i]
      · rw [add_comm];exact (hCore i).2.2.2.1 _
      · intro j _ hj;rw [(hOutside j x (london_global_ims_other_outside y ℓ hℓ hsep x i j hj hi)).1];simp
      · simp
    · have hAll(i:S):3*ℓ i/4≤‖x-y i‖:=le_of_not_gt (fun h=>hx ⟨i,h⟩)
      have h1:∀i:S,londonIMSAtom (ℓ i) (x-y i)=0:=fun i=>(hOutside i x (hAll i)).1
      have h2:∀i:S,londonIMSComplement (ℓ i) (x-y i)=1:=fun i=>(hOutside i x (hAll i)).2
      simp [hNone,h1,h2]
  · intro i x hx
    rw [hNoneLocal i x (by linarith only [hx,hℓ i])]
    exact ((hCore i).2.2.2.2.1 (x-y i) hx).2

lemma london_ims_local_slope_outside {ℓ:ℝ}(hℓ:0<ℓ)(x v:E)(hx:3*ℓ/4≤‖x‖):
    londonIMSAngleSlope ℓ x v=0:=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  have H:1/10≤‖x‖^2/(5*ℓ^2):=(le_div_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ (show 0≤3*ℓ/4 by positivity) hx 2,sq_nonneg ℓ])
  unfold londonIMSAngleSlope;rw [hdout _ H];simp

/-- Exact global IMS correction equals sum of the radial local shells;
only one separated site can have a nonzero derivative at any point. -/
theorem actual_london_global_logcell_shell (b:OrthonormalBasis I ℝ E)(y:S→E)(ℓ:S→ℝ)(hℓ:∀i,0<ℓ i)
    (hsep:∀i j,i≠j→ℓ i+ℓ j≤dist (y i) (y j))(x:E):
    londonLiteralShell b (londonGlobalIMS y ℓ) x=∑i:S,londonIMSLocalShell (ℓ i) (x-y i):=by
  let A: S→I→ℝ:=fun i j=>Real.cos (londonIMSAngle (ℓ i) (x-y i))*londonIMSAngleSlope (ℓ i) (x-y i) (b j)
  let C: S→I→ℝ:=fun i j=>-Real.sin (londonIMSAngle (ℓ i) (x-y i))*londonIMSAngleSlope (ℓ i) (x-y i) (b j)
  have hLine(i:S)(j:I)(t:ℝ):(x+t•b j)-y i=x-y i+t•b j:=by abel
  have hA(i:S)(j:I):HasDerivAt (fun t:ℝ=>londonGlobalIMS y ℓ (some i) (x+t•b j)) (A i j) 0:=by
    change HasDerivAt (fun t:ℝ=>londonIMSAtom (ℓ i) (x+t•b j-y i)) (A i j) 0
    simp_rw [hLine]
    exact london_ims_atom_slope (hℓ i) (x-y i) (b j)
  have hC(i:S)(j:I):HasDerivAt (fun t:ℝ=>londonIMSComplement (ℓ i) (x+t•b j-y i)-1) (C i j) 0:=by
    simp_rw [hLine]
    exact (london_ims_complement_slope (hℓ i) (x-y i) (b j)).sub_const 1
  have hExt(j:I):HasDerivAt (fun t:ℝ=>londonGlobalIMS y ℓ none (x+t•b j)) (∑i:S,C i j) 0:=by
    exact (HasDerivAt.fun_sum (fun i _=>hC i j)).const_add 1
  have hSq(j:I):(∑i:S,C i j)^2=∑i:S,(C i j)^2:=by
    by_cases hx:∃i:S,‖x-y i‖<3*ℓ i/4
    · obtain ⟨i,hi⟩:=hx
      have hZero(k:S)(hk:k≠i):C k j=0:=by unfold C;rw [london_ims_local_slope_outside (hℓ k) _ _ (london_global_ims_other_outside y ℓ hℓ hsep x i k hk hi),mul_zero]
      rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
      · intro k _ hk;simp [hZero k hk]
      · simp
      · intro k _ hk;exact hZero k hk
      · simp
    · have hZero(i:S):C i j=0:=by
        unfold C;rw [london_ims_local_slope_outside (hℓ i) _ _ (le_of_not_gt (fun h=>hx ⟨i,h⟩)),mul_zero]
      simp [hZero]
  have hLocal(i:S):londonIMSLocalShell (ℓ i) (x-y i)=(1/2:ℝ)*∑j:I,((A i j)^2+(C i j)^2):=by
    rw [(actual_london_local_shell_properties b (hℓ i)).1]
    simp_rw [(london_ims_atom_slope (hℓ i) (x-y i) _).deriv,(london_ims_complement_slope (hℓ i) (x-y i) _).deriv]
    rfl
  unfold londonLiteralShell
  rw [Fintype.sum_option]
  simp_rw [(hExt _).deriv,hSq,(hA _ _).deriv,hLocal,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j i=>(C i j)^2)]
  rw [←Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib];ring

#print axioms actual_london_global_logcell_cutoffs
#print axioms actual_london_global_logcell_shell
end
end LondonLower
