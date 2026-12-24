-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Bridge
public import CriticalGlauber.BridgeEnergy
public import CriticalGlauber.BridgeGHS
public import CriticalGlauber.Definitions
public import CriticalGlauber.Gap.Chebyshev
public import CriticalGlauber.Gap.Detect
public import CriticalGlauber.Gap.Free
public import CriticalGlauber.Gap.Pair
public import CriticalGlauber.Gap.Scales
public import CriticalGlauber.Gap.Torus
public import CriticalGlauber.Gap.TorusCompare
public import CriticalGlauber.Gap.Upper
public import CriticalGlauber.Infinite.CubeSemigroup
public import CriticalGlauber.Infinite.Exponential
public import CriticalGlauber.Infinite.Limit
public import CriticalGlauber.Infinite.Order
public import CriticalGlauber.Infinite.OrderCompare
public import CriticalGlauber.Infinite.OrderReversible
public import CriticalGlauber.Infinite.PlusAt
public import CriticalGlauber.Infinite.Rate
public import CriticalGlauber.Infinite.Semigroup
public import CriticalGlauber.Infinite.Sharp
public import CriticalGlauber.Infinite.Shift
public import CriticalGlauber.Infinite.SiteKernel
public import CriticalGlauber.Infinite.SiteOperator
public import CriticalGlauber.Ising.Definitions
public import CriticalGlauber.Ising.Field.Critical
public import CriticalGlauber.Ising.Field.Existence
public import CriticalGlauber.Ising.Field.Geometry
public import CriticalGlauber.Ising.Field.Influence
public import CriticalGlauber.Ising.Field.Uniqueness
public import CriticalGlauber.Ising.Lattice.Auxiliary
public import CriticalGlauber.Ising.Lattice.Averages
public import CriticalGlauber.Ising.Lattice.BoxPins
public import CriticalGlauber.Ising.Lattice.DingSongSun
public import CriticalGlauber.Ising.Lattice.Exponential
public import CriticalGlauber.Ising.Lattice.Exterior
public import CriticalGlauber.Ising.Lattice.Finite
public import CriticalGlauber.Ising.Lattice.GHS
public import CriticalGlauber.Ising.Lattice.Gauss
public import CriticalGlauber.Ising.Lattice.Griffiths
public import CriticalGlauber.Ising.Lattice.Interpolate
public import CriticalGlauber.Ising.Lattice.LocalLimit
public import CriticalGlauber.Ising.Lattice.Moments
public import CriticalGlauber.Ising.Lattice.Pinned
public import CriticalGlauber.Ising.Lattice.Reveal
public import CriticalGlauber.Ising.Lattice.Riemann
public import CriticalGlauber.Ising.Lattice.Scale
public import CriticalGlauber.Ising.Lattice.State
public import CriticalGlauber.Ising.Lattice.StateBounds
public import CriticalGlauber.Mix.Bounds
public import CriticalGlauber.Mix.Conditional
public import CriticalGlauber.Mix.Cut
public import CriticalGlauber.Mix.Cylinder
public import CriticalGlauber.Mix.Energy
public import CriticalGlauber.Mix.Recursion
public import CriticalGlauber.Mix.Region
public import CriticalGlauber.Ordered.Limits
public import CriticalGlauber.Ordered.Scale
public import CriticalGlauber.Paper.Corollary62
public import CriticalGlauber.Paper.Lemmas
public import CriticalGlauber.Paper.Main
public import CriticalGlauber.Paper.Theorem11
public import CriticalGlauber.Paper.Theorem51
public import CriticalGlauber.Proofs.BlockComparison
public import CriticalGlauber.Proofs.Closure
public import CriticalGlauber.Proofs.Discrete
public import CriticalGlauber.Proofs.Doeblin
public import CriticalGlauber.Proofs.Entropy
public import CriticalGlauber.Proofs.EntropyLoss
public import CriticalGlauber.Proofs.EntropySplit
public import CriticalGlauber.Proofs.Geometry
public import CriticalGlauber.Proofs.Mixing
public import CriticalGlauber.Proofs.Poincare
public import CriticalGlauber.Proofs.Poisson
public import CriticalGlauber.Proofs.ProductTilt
public import CriticalGlauber.Proofs.Rare
public import CriticalGlauber.Proofs.Separated
public import CriticalGlauber.Proofs.SmallVolume
public import CriticalGlauber.Proofs.TwoBlock
public import CriticalGlauber.Proofs.Volume
public import CriticalGlauber.Proofs.WarmStart
public import CriticalGlauber.Torus.Chart
public import CriticalGlauber.Torus.Law
public import CriticalGlauber.Torus.Patch

/-!
# Glauber dynamics for the critical Ising model on `ℤ³`

* `CriticalGlauber.Definitions`: all definitions of the compared theorems.
* `CriticalGlauber.Paper.Main`: the compared theorems.  `CriticalGlauber.Paper.Lemmas`: Lemmas 3.1 to 3.4 of the paper.
* `CriticalGlauber.Mix`, `CriticalGlauber.Torus`: the recursion over scales for regions and for the periodic box.
* `CriticalGlauber.Gap`: the upper bounds for the spectral gap.
* `CriticalGlauber.Ordered`: the scale of Theorem 5.1 and the limit in the definition of the correlation length.
* `CriticalGlauber.Infinite`: the dynamics on `ℤ³`.
* `CriticalGlauber.Proofs`: spectral gap, entropy and mixing time in finite volume.
* `CriticalGlauber.Ising`: correlations, plus means and Gibbs measures of the Ising model on `ℤ³`.  `CriticalGlauber.Bridge`: the link to it.
-/
