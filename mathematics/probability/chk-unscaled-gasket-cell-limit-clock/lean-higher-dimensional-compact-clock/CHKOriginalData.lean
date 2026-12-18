import CHKHighClock
import CHKSimplexMetric
open Finset Set Topology Filter
open scoped ENNReal
namespace CHKClock

noncomputable def corner (d l : ℕ) (j : Option (Fin d)) : CellVertex d l :=
  ⟨j.elim 0 (fun i k => if k=i then l else 0), by
    cases j with
    | none => simp [cellNode,height]
    | some i => simp [cellNode,height]⟩

noncomputable def physicalWeight (d l : ℕ) (ρ : ℝ) (v w : CellVertex d l) : ℝ :=
  (2*ρ/((d:ℝ)+1))*unitCellWeight v w

noncomputable def cornerWeight (d : ℕ) (_ _ : Option (Fin d)) : ℝ := 2/((d:ℝ)+1)
noncomputable def cornerDelta (d : ℕ) (i : Option (Fin d)) : ℝ := if i=none then 1 else 0

theorem corner_delta_energy (d : ℕ) :
    greenEnergy (cornerWeight d) (cornerDelta d) (cornerDelta d)=2*(d:ℝ)/((d:ℝ)+1) := by
  rw [green_eq_charge _ (fun _ _=>rfl)]
  simp only [Fintype.sum_option,cornerDelta,if_pos rfl,Option.some_ne_none,if_false,
    one_mul,zero_mul,sum_const_zero,add_zero]
  unfold charge cornerWeight
  simp [Fintype.sum_option,cornerDelta, mul_comm, mul_div_assoc]

def shell {d l : ℕ} (R : ℝ) : Set (CellVertex d l) :=
  {v | radial v.val ∈ Icc R (R+1)}

theorem corner_radial (d l : ℕ) (i : Fin d) : radial (corner d l (some i)).val=l := by
  have H := radius_sq (corner d l (some i)).val
  rw [radial_formula] at H
  have hh : height (corner d l (some i)).val=l := by simp [height,corner]
  have he : (∑ j : Fin d, ((corner d l (some i)).val j:ℝ)^2)=(l:ℝ)^2 := by
    simp [corner,apply_ite (fun x : ℕ => (x:ℝ)),apply_ite (fun x : ℝ => x^2)]
  rw [hh,he] at H
  have H' : radial (corner d l (some i)).val ^2 = (l:ℝ)^2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp H'

/-- First-level network inputs in the printed normalization. Only CHK's compact
trace and off-port equilibration, and the actual finite harmonic data, are supplied.
The charge, radius restriction, weighted capacity, and limiting clock are derived. -/
structure PhysicalCellInput (d l : ℕ) (R ρ ε : ℝ) where
  u : ConeNode d→ℝ
  H : CellVertex d l→ℝ
  ground : grounded R u
  nonnegative : ∀ v,0≤u v
  capHarmonic : ∀ v : CellVertex d l, v.val≠0 → radialSq v.val<R^2 →
    charge unitCellWeight (u ∘ Subtype.val) v=0
  cornerValue : ∀ j, H (corner d l j)=cornerDelta d j
  Hharmonic : ∀ v∉range (corner d l), charge (physicalWeight d l ρ) H v=0
  Htrace : greenEnergy (physicalWeight d l ρ) H H =
    greenEnergy (cornerWeight d) (H ∘ corner d l) (H ∘ corner d l)
  equilibration : ∀ v∈shell R,|H v-1/((d:ℝ)+1)|≤ε

theorem physical_element {d l : ℕ} {R ρ ε : ℝ}
    (I : PhysicalCellInput d l R ρ ε) (hR : 0≤R) (hRl : R≤l) (hρ : 0<ρ)
    (hScale : Real.sqrt 2*R+1≤l) :
    let q:=greenEnergy (physicalWeight d l ρ) (I.u ∘ Subtype.val) (I.u ∘ Subtype.val)
    0≤q ∧ |2*(d:ℝ)/((d:ℝ)+1)-q*(1-1/((d:ℝ)+1))|≤ε*q ∧
      coneCapacity d R=ENNReal.ofReal (q/(2*ρ/((d:ℝ)+1))) := by
  classical
  let W := physicalWeight d l ρ
  let u : CellVertex d l → ℝ := I.u ∘ Subtype.val
  have hw : ∀ i j,0≤W i j := by
    intro i j
    unfold W physicalWeight unitCellWeight
    split <;> positivity
  have hSym : ∀ i j,W i j=W j i := fun i j=>by
    unfold W physicalWeight
    rw [unitCellWeight_symm]
  have huo : u (corner d l none)=1 := I.ground.1
  have hagree : ∀ v∈range (corner d l),u v=I.H v := by
    rintro v ⟨j,rfl⟩
    rw [I.cornerValue]
    cases j with
    | none => exact huo
    | some i =>
      have hr : R^2≤radialSq (corner d l (some i)).val := by
        rw [←radius_sq,corner_radial]
        exact pow_le_pow_left₀ hR hRl _
      simpa only [u,Function.comp_apply,cornerDelta,Option.some_ne_none,if_false] using I.ground.2 _ hr
  have hground : ∀ v∈shell (d:=d) (l:=l) R,u v=0 := by
    intro v hv
    change R≤radial v.val ∧ radial v.val≤R+1 at hv
    apply I.ground.2
    rw [←radius_sq]
    exact pow_le_pow_left₀ hR hv.1 _
  have hfree : ∀ v≠corner d l none,v∉shell R → charge W u v=0 := by
    intro v hv ho
    have hz : v.val≠0 := fun hh=>hv (Subtype.ext hh)
    by_cases hv' : radial v.val<R
    · have hh : radialSq v.val<R^2 := by
        rw [←radius_sq]
        exact pow_lt_pow_left₀ hv' (norm_nonneg _) (by decide)
      have hcap := I.capHarmonic v hz hh
      change (∑ j,(2*ρ/((d:ℝ)+1)*unitCellWeight v j)*(u v-u j))=0
      simp_rw [mul_assoc,←mul_sum]
      change (2*ρ/((d:ℝ)+1))*charge unitCellWeight u v=0
      rw [hcap,mul_zero]
    · have hFar : R+1<radial v.val := by
        by_contra hFar
        exact ho ⟨le_of_not_gt hv',le_of_not_gt hFar⟩
      have hv0 : u v=0 := I.ground.2 _ (by rw [←radius_sq]; exact pow_le_pow_left₀ hR (by linarith) _)
      unfold charge
      apply sum_eq_zero
      intro w _
      by_cases hNear : displacementSq v.val w.val=1
      · have hwFar := unit_near_radius v.val w.val hNear
        have hw0 : u w=0 := I.ground.2 _ (by rw [←radius_sq]; exact pow_le_pow_left₀ hR (by linarith) _)
        simp [hv0,hw0]
      · simp [W,physicalWeight,unitCellWeight,hNear]
  have hH : greenEnergy W I.H I.H=2*(d:ℝ)/((d:ℝ)+1) := by
    change greenEnergy (physicalWeight d l ρ) I.H I.H=_
    rw [I.Htrace,show I.H ∘ corner d l=cornerDelta d by funext j; exact I.cornerValue j,
      corner_delta_energy]
  refine ⟨(port_charge_error W hSym hw u I.H (corner d l none) (range (corner d l))
    (shell R) (mem_range_self _) huo hagree hground (fun i=>I.nonnegative i.val) hfree I.Hharmonic hH I.equilibration).1,
    (port_charge_error W hSym hw u I.H (corner d l none) (range (corner d l))
    (shell R) (mem_range_self _) huo hagree hground (fun i=>I.nonnegative i.val) hfree I.Hharmonic hH I.equilibration).2,?_⟩
  rw [←actual_cap_restriction d l hR hScale,capacity_attained_at_equilibrium I.ground I.capHarmonic]
  change ENNReal.ofReal (greenEnergy unitCellWeight u u)=
    ENNReal.ofReal (greenEnergy W u u/(2*ρ/((d:ℝ)+1)))
  rw [show greenEnergy W u u=(2*ρ/((d:ℝ)+1))*greenEnergy unitCellWeight u u from weighted_energy _ _]
  congr 1
  field_simp

end CHKClock

namespace CHKClock

theorem compact_cell_clock_high_dimension (d : ℕ) (hd : 3≤d) {r M : ℝ} (hr : 0<r)
    (hrSmall : r<1/8) (hM : 0<M) (ρ e : ℕ→ℝ)
    (hρ : ∀ᶠ l in atTop,0<ρ l ∧ ρ l≤M)
    (he : Tendsto e atTop (𝓝 0))
    (I : ∀ l≥1, PhysicalCellInput d l (r*l) (ρ l) (e l)) :
    0<(coneLimit d).toReal ∧ coneLimit d≠⊤ ∧
      Tendsto ρ atTop (𝓝 (((d:ℝ)+1)/(coneLimit d).toReal)) ∧
      Tendsto (fun l => actualClock d ρ l/(l:ℝ)^(2-(d:ℝ)))
        atTop (𝓝 ((d.factorial:ℝ)*(coneLimit d).toReal/(2*((d:ℝ)+1)))) := by
  let q (l : ℕ) := if hl : 1≤l then
    let u : CellVertex d l → ℝ := (I l hl).u ∘ Subtype.val
    greenEnergy (physicalWeight d l (ρ l)) u u
    else 0
  have hsq : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)), Real.sqrt_nonneg (2:ℝ)]
  have hcoef : 0<1-Real.sqrt 2*r := by
    have h := mul_lt_mul_of_pos_right hsq hr
    linarith
  obtain ⟨N,hN⟩ := exists_nat_ge (1/(1-Real.sqrt 2*r))
  have hBoth : ∀ᶠ l in atTop,0≤q l ∧
    |2*(d:ℝ)/((d:ℝ)+1)-q l*(1-1/((d:ℝ)+1))|≤e l*q l ∧
      coneCapacity d (r*l)=ENNReal.ofReal (q l/(2*ρ l/((d:ℝ)+1))) := by
    filter_upwards [hρ,eventually_ge_atTop (1:ℕ),eventually_ge_atTop N] with l hl h1 hNL
    have hLL : (1:ℝ)/(1-Real.sqrt 2*r)≤l := hN.trans (by exact_mod_cast hNL)
    have hB := (div_le_iff₀ hcoef).mp hLL
    have hS : Real.sqrt 2*(r*l)+1≤(l:ℝ) := by linarith only [hB]
    have hR : r*l≤(l:ℝ) := by nlinarith [mul_nonneg (show 0≤1-r by linarith) (show (0:ℝ)≤(l:ℝ) by positivity)]
    simpa only [q,dif_pos h1] using physical_element (I l h1) (by positivity) hR hl.1 hS
  exact original_clock_limit d hd hr hM ρ q hρ
    (all_port_limit (by omega) he (hBoth.mono (fun _ h=>⟨h.1,h.2.1⟩)))
    (hBoth.mono (fun _ h=>h.2.2))

end CHKClock
