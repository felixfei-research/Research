# Finite annular replay

Companion to “Failure of the heavy-traffic process limit for a fixed symmetric queue,” section “One fixed positional table.”

The theorem compares finite ordered residual-list replays from the same initial list and marks. Boolean policies select a supplied within-interval service operation and an arrival insertion operation; insertion is assumed to increase size by one, and departure marks delete a specified index. A fixed band is contained in one indexed annulus. The mixed and pure traces agree up to but excluding first exit, and their first-exit indices agree, including exit at index zero and no exit within the replay. Any observable vanishing on traces not wholly in the band has equal values, including if only one value is initially known to be nonzero.

This verifies the deterministic marked-replay comparison, not the generation or synchronization of queue event marks from continuous-time service, the stationary coupling, or any stochastic scaling limit.

Replay from this directory with `lean ZwartAnnular.lean`. The source prints the axiom dependencies of all three audited theorems.
