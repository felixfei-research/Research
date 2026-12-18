import Init.Data.Rat
namespace RK4Certificate
def integers : List (List Int) := [[0,0,0,0,0,0,0,0,0,0],[75,0,0,0,0,0,0,0,0,0],[-150,300,0,0,0,0,0,0,0,0],[-75,300,0,0,0,0,0,0,0,0],[-300,600,0,0,0,0,0,0,0,0],[1465,-1472,-634,-176,817,0,0,0,0,0],[-377,730,-148,-86,-44,0,0,0,0,0],[-203,-524,1490,-296,-317,0,0,0,0,0],[19,-494,-262,730,-368,150,300,150,0,0],[1273,76,-406,-1508,1465,-300,-300,-300,300,0]]
def weights : List Int := [1,4,2,4,1,1,4,2,4,1]
def stages := List.range 10
def A (i j : Nat) : Rat := (((integers[i]?.getD [])[j]?.getD 0 : Int) : Rat) / 300
def b (i : Nat) : Rat := ((weights[i]?.getD 0 : Int) : Rat) / 24
def dot (u v : Nat → Rat) : Rat := ((stages.map fun i => u i * v i).foldl (· + ·) 0)
def mv (v : Nat → Rat) (i : Nat) : Rat := dot (A i) v
def c : Nat → Rat := mv (fun _ => 1)
def ac : Nat → Rat := mv c
def sq (x : Rat) := x*x
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem actualAbscissae : stages.map c = [0,1/4,1/2,3/4,1,0,1/4,1/2,3/4,1] := by decide +kernel
theorem actualAc : stages.map ac = [0,0,1/4,1/4,1/2,0,0,1/4,1/4,1/2] := by decide +kernel
theorem actualOrderFour :
    [dot b (fun _ => 1), dot b c, dot b (fun i => sq (c i)),
      dot b (fun i => sq (c i) * c i), dot b ac,
      dot b (fun i => c i * ac i), dot b (mv (fun i => sq (c i))), dot b (mv ac)]
    = [1,1/2,1/3,1/4,1/6,1/8,1/12,1/24] := by decide +kernel
theorem actualFailsFifth :
    dot b (fun i => sq (sq (c i))) = 77/384 ∧
    dot b (fun i => sq (sq (c i))) ≠ 1/5 := by decide +kernel
#print axioms actualAbscissae
#print axioms actualAc
#print axioms actualOrderFour
#print axioms actualFailsFifth
end RK4Certificate
