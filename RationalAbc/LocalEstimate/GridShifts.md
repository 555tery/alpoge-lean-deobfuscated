# Why a polynomial with constant coefficient one acts invertibly

Project 11 uses a grid indexed by tuples of natural numbers. Only finitely
many projections π(t) are nonzero. Their sum is one and projections with
different indices annihilate each other. Thus the blocks π(u) f π(t)
determine an operator f. To multiply two operators, insert the sum of
the projections between them and sum over the intermediate index.

## Two measurements of a shift

[GridAction](GridAction.lean) records the generator laws from P.M31216,
lines 67–78. A variable at level j in slot i acts by a single step and
a sum of corrections at higher levels of the same slot. Each correction
has weight 1/pʲ for the constant weight vector. Since all its indices lie
in slot i, changing to an arbitrary weight vector ω multiplies this by
ω(i). The step and every correction therefore have the same weight.
A correction also has nonempty support, even when ω(i) is zero.

For a monomial of exponent a, the proof tracks both facts on each
nonzero block from t to u.

- For every ω, the change in weighted grid index equals the dual weight of a. It can be negative.
- The sum of the coordinates increases by at least the total degree of a.

The first measurement gives the desired identity. The second makes
nilpotence visible even for weights that can vanish or take negative values.

## Where finiteness enters

[GridShifts](GridShifts.lean) proves the two assertions by composing
blocks, first for variables, then for powers and monomials. If ψ has zero
constant coefficient, every monomial in its support has degree at least
one. The m-th power of its action therefore raises the sum of coordinates
by at least m. Let B be the maximum sum of coordinates on the support of
the grid, using zero for the empty support. Every block of the (B + 1)st power
vanishes. Since the projections sum to one, that power is zero.

For a polynomial φ with constant coefficient one, take ψ = φ − 1.
Adding one to its nilpotent action gives a unit. This is the second part
of P.M76083, lines 213–218. The [original input](../../Integration/GridShifts.lean)
instantiates the argument at the grid from P.M57609, lines 27–30.
The later construction of coefficient projections also uses commutation
laws that are unnecessary for this step.
