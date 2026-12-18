import AABMain
import AABUniqueness
#check OnlineTreeControl.actual_control_solution_exists
#check OnlineTreeControl.actual_control_solution_unique
#check OnlineTreeControl.finite_enclosure_at_mesh
#check OnlineTreeControl.continuous_value_rational_mesh_enclosure
#print axioms OnlineTreeControl.actual_control_solution_exists
#print axioms OnlineTreeControl.actual_control_solution_unique
#print axioms OnlineTreeControl.finite_enclosure_at_mesh
#print axioms OnlineTreeControl.continuous_value_rational_mesh_enclosure

-- A small reproducible illustration; it does not assert its closeness to the continuous value.
#eval OnlineTreeControl.finiteGridValue 1 1 1 (1/2) 1 1
