-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.Semigroup

/-! # The indicator of a plus spin at one site, as a continuous function on the configurations -/

@[expose] public section

namespace CriticalGlauber

/-- The function that is `1` if the spin at `x` is plus, and `0` otherwise. -/
def plusAt (x : Site) : Observable :=
  ⟨fun ξ => if ξ x then 1 else 0, (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp (continuous_apply x)⟩

theorem plusAt_apply (x : Site) (ξ : Site → Bool) : plusAt x ξ = if ξ x then 1 else 0 := rfl

end CriticalGlauber
