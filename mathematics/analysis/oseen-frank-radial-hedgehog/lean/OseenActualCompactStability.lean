import OseenActualAngularIntegral
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability
def Q (k:V) (v:V→V) : ℝ :=
    k 0*(∫ x,(D v x)^2)+k 1*(∫ x,(C v x)^2)+k 2*(∫ x,B v x)-
      2*k 0*(∫ x,dot (Z v x) (Z v x))
def margin (k:V):ℝ := k 2/4-2*(k 0-min (k 0) (k 1))

theorem Q_lower (k:V) (hk:∀ i,0≤k i) (v:V→V) (h:tangentCore v) :
    margin k*(∫ x,dot (Z v x) (Z v x)) ≤ Q k v := by
  have ha:=actual_angular_integral v h
  have hb:=actual_bend_integral v h
  have hh:=actual_vector_radial_hardy v h.1
  have hd:0≤∫ x,(D v x)^2 := integral_nonneg (fun _=>sq_nonneg _)
  have hc:0≤∫ x,(C v x)^2 := integral_nonneg (fun _=>sq_nonneg _)
  have hm:0≤min (k 0) (k 1):=le_min (hk 0) (hk 1)
  have h1:=mul_le_mul_of_nonneg_left ha hm
  have h2:=mul_le_mul_of_nonneg_right (min_le_left (k 0) (k 1)) hd
  have h3:=mul_le_mul_of_nonneg_right (min_le_right (k 0) (k 1)) hc
  have h4:=mul_le_mul_of_nonneg_left hh (hk 2)
  unfold margin Q
  rw [hb]
  nlinarith only [h1,h2,h3,h4]

theorem margin_pos (k:V) (hk:∀ i,0<k i) (hm:0<8*(k 1-k 0)+k 2) : 0<margin k := by
  unfold margin
  rcases le_total (k 0) (k 1) with h|h
  · rw [min_eq_left h];linarith only [hk 2]
  · rw [min_eq_right h];linarith only [hm]

theorem dot_self_nonneg (v:V) : 0≤dot v v := by
  unfold dot
  nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem actual_Z_integral_pos (v:V→V) (h:compactCore v) (hv:v≠0) :
    0<∫ x,dot (Z v x) (Z v x) := by
  obtain ⟨x,i,hi⟩ : ∃ x:V,∃ i:Fin 3,v x i≠0 := by
    by_contra! hh
    apply hv;funext x i;exact hh x i
  have hx:x≠0 := by intro he;subst x;apply hi;rw [v_zero v h];rfl
  have hzi:Z v x i≠0:=div_ne_zero hi (radius_pos x hx).ne'
  have hp:dot (Z v x) (Z v x)≠0 := by
    intro hz
    unfold dot at hz
    have h0:Z v x 0=0 := by nlinarith only [hz,sq_nonneg (Z v x 0),sq_nonneg (Z v x 1),sq_nonneg (Z v x 2)]
    have h1:Z v x 1=0 := by nlinarith only [hz,sq_nonneg (Z v x 0),sq_nonneg (Z v x 1),sq_nonneg (Z v x 2)]
    have h2:Z v x 2=0 := by nlinarith only [hz,sq_nonneg (Z v x 0),sq_nonneg (Z v x 1),sq_nonneg (Z v x 2)]
    apply hzi
    fin_cases i <;> assumption
  have hc (i:Fin 3):Continuous (fun x=>Z v x i*Z v x i):=(Z_cont v h i).mul (Z_cont v h i)
  have hs (i:Fin 3):HasCompactSupport (fun x=>Z v x i*Z v x i) :=
    HasCompactSupport.mul_right (f':=fun x=>Z v x i) (Z_support v h i)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume)
    (((hc 0).add (hc 1)).add (hc 2)) (((hs 0).add (hs 1)).add (hs 2))
    (fun x=>dot_self_nonneg (Z v x)) hp

theorem actual_compact_tangent_Q_positive (k:V) (hk:∀ i,0<k i)
    (hm:0<8*(k 1-k 0)+k 2) (v:V→V) (h:tangentCore v) (hv:v≠0) :
    0<Q k v :=
  (mul_pos (margin_pos k hk hm) (actual_Z_integral_pos v h.1 hv)).trans_le
    (Q_lower k (fun i=>(hk i).le) v h)

#print axioms Q_lower
#print axioms actual_compact_tangent_Q_positive
end OseenStability
