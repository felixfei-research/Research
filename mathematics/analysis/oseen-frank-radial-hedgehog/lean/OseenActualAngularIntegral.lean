import OseenActualAngularPointwise
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability

theorem jet_cont (v:V→V) (h:compactCore v) (i j:Fin 3) :
    Continuous (fun x=>jet v x i j) := pd_cont _ ((h.1 i).of_le (by norm_num)) j
theorem jet_support (v:V→V) (h:compactCore v) (i j:Fin 3) :
    HasCompactSupport (fun x=>jet v x i j) := pd_support _ (h.2.1 i) j
theorem jet_nearZero (v:V→V) (h:compactCore v) (i j:Fin 3) :
    nearZero (fun x=>jet v x i j) := nearZero_pd _ (h.2.2 i) j
theorem jet_zero (v:V→V) (h:compactCore v) : jet v 0=0 := by
  funext i j
  exact (jet_nearZero v h i j).eq_of_nhds
theorem v_zero (v:V→V) (h:compactCore v) : v 0=0 := by
  funext i
  exact (h.2.2 i).eq_of_nhds

theorem D_cont (v:V→V) (h:compactCore v) : Continuous (D v) :=
  ((jet_cont v h 0 0).add (jet_cont v h 1 1)).add (jet_cont v h 2 2)
theorem D_support (v:V→V) (h:compactCore v) : HasCompactSupport (D v) :=
  ((jet_support v h 0 0).add (jet_support v h 1 1)).add (jet_support v h 2 2)
theorem curl_cont (v:V→V) (h:compactCore v) (i:Fin 3) :
    Continuous (fun x=>curl (jet v x) i) := by
  fin_cases i
  · exact (jet_cont v h 2 1).sub (jet_cont v h 1 2)
  · exact (jet_cont v h 0 2).sub (jet_cont v h 2 0)
  · exact (jet_cont v h 1 0).sub (jet_cont v h 0 1)
theorem curl_support (v:V→V) (h:compactCore v) (i:Fin 3) :
    HasCompactSupport (fun x=>curl (jet v x) i) := by
  fin_cases i
  · exact (jet_support v h 2 1).sub (jet_support v h 1 2)
  · exact (jet_support v h 0 2).sub (jet_support v h 2 0)
  · exact (jet_support v h 1 0).sub (jet_support v h 0 1)
theorem curl_nearZero (v:V→V) (h:compactCore v) (i:Fin 3) :
    nearZero (fun x=>curl (jet v x) i) := by
  fin_cases i
  · filter_upwards [jet_nearZero v h 2 1,jet_nearZero v h 1 2] with x h1 h2
    change jet v x 2 1=0 at h1;change jet v x 1 2=0 at h2;simp [curl,h1,h2]
  · filter_upwards [jet_nearZero v h 0 2,jet_nearZero v h 2 0] with x h1 h2
    change jet v x 0 2=0 at h1;change jet v x 2 0=0 at h2;simp [curl,h1,h2]
  · filter_upwards [jet_nearZero v h 1 0,jet_nearZero v h 0 1] with x h1 h2
    change jet v x 1 0=0 at h1;change jet v x 0 1=0 at h2;simp [curl,h1,h2]
theorem C_cont (v:V→V) (h:compactCore v) : Continuous (C v) := by
  have hh (i:Fin 3): Continuous (fun x=>radial x i*curl (jet v x) i) := by
    have h':=awayProduct_cont (fun x=>curl (jet v x) i) (fun x=>radial x i) (curl_cont v h i) (curl_nearZero v h i) (radial_cont_at i)
    simpa only [mul_comm] using h'
  exact ((hh 0).add (hh 1)).add (hh 2)
theorem C_support (v:V→V) (h:compactCore v) : HasCompactSupport (C v) := by
  have hh (i:Fin 3): HasCompactSupport (fun x=>radial x i*curl (jet v x) i) :=
    HasCompactSupport.mul_left (f:=fun x=>radial x i) (curl_support v h i)
  exact ((hh 0).add (hh 1)).add (hh 2)

theorem D_sq_integrable (v:V→V) (h:compactCore v) : Integrable (fun x=>(D v x)^2) := by
  exact ((D_cont v h).pow 2).integrable_of_hasCompactSupport
    (by simpa only [pow_two] using HasCompactSupport.mul_right (f':=D v) (D_support v h))
theorem C_sq_integrable (v:V→V) (h:compactCore v) : Integrable (fun x=>(C v x)^2) := by
  exact ((C_cont v h).pow 2).integrable_of_hasCompactSupport
    (by simpa only [pow_two] using HasCompactSupport.mul_right (f':=C v) (C_support v h))
theorem T_integrable (v:V→V) (h:compactCore v) : Integrable (T v) := by
  unfold T
  simp_rw [ct_sum,trans]
  exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>jet_pair_integrable v h.2.1 h.1 i j j i))
theorem dotWZ_integrable (v:V→V) (h:compactCore v) :
    Integrable (fun x=>dot (W v x) (Z v x)) :=
  dot_integrable _ _ (W_cont v h) (Z_cont v h) (W_support v h)
theorem dotZZ_integrable (v:V→V) (h:compactCore v) :
    Integrable (fun x=>dot (Z v x) (Z v x)) :=
  dot_integrable _ _ (Z_cont v h) (Z_cont v h) (Z_support v h)

theorem actual_angular_integral (v:V→V) (h:tangentCore v) :
    2*(∫ x,dot (Z v x) (Z v x)) ≤ (∫ x,(D v x)^2)+(∫ x,(C v x)^2) := by
  have hD:=D_sq_integrable v h.1
  have hC:=C_sq_integrable v h.1
  have hT:=T_integrable v h.1
  have hWZ:=dotWZ_integrable v h.1
  have hZZ:=dotZZ_integrable v h.1
  have hmono : (∫ x,2*((D v x)^2-T v x-2*dot (W v x) (Z v x))) ≤
      ∫ x,(D v x)^2+(C v x)^2 := by
    apply integral_mono (((hD.sub hT).sub (hWZ.const_mul 2)).const_mul 2) (hD.add hC)
    intro x
    by_cases hx:x=0
    · subst x
      simp [D,T,W,Z,C,radialQuotient,jet_zero v h.1,v_zero v h.1,tr,dot,ct,trans,matVec,curl]
    · exact actual_angular_pointwise v h x hx
  have hh: (∫ x,2*((D v x)^2-T v x-2*dot (W v x) (Z v x))) =
      2*((∫ x,(D v x)^2)-(∫ x,T v x)-2*(∫ x,dot (W v x) (Z v x))) := by
    calc
      _ = 2*(∫ x,(D v x)^2-T v x-2*dot (W v x) (Z v x)) := integral_const_mul _ _
      _ = _ := by
        congr 1
        calc
          _ = (∫ x,(D v x)^2-T v x)-(∫ x,2*dot (W v x) (Z v x)) :=
            integral_sub (hD.sub hT) (hWZ.const_mul 2)
          _ = _ := by rw [integral_sub hD hT,integral_const_mul]
  rw [hh,integral_add hD hC] at hmono
  have he:=actual_cartesian_double_ibp v h.1.2.1 h.1.1
  change (∫ x,(D v x)^2)=∫ x,T v x at he
  have hk:=actual_vector_hardy_cross v h.1
  linarith
theorem actual_bend_integral (v:V→V) (h:tangentCore v) :
    (∫ x,B v x)=∫ x,dot (W v x) (W v x) := by
  have hh : (fun x=>B v x)=fun x=>dot (fun i=>W v x i+Z v x i) (fun i=>W v x i+Z v x i) := by
    funext x
    by_cases hx:x=0
    · subst x;simp [B,W,Z,radialQuotient,jet_zero v h.1,v_zero v h.1,dot,matVec,curl,cross]
    · exact actual_bend_pointwise v h x hx
  rw [hh]
  exact actual_bend_square v h.1
#print axioms actual_angular_integral
#print axioms actual_bend_integral
end OseenStability
