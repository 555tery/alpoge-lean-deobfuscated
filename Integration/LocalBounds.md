# Lifting constraints and measuring the surviving box

A lattice expression starts from two kinds of constraints, weights and
translated thresholds. The local estimate needs to know where each one
lands on the grid and how much length can be lost. [LiftWordBounds](LiftWordBounds.lean)
then combines these estimates over joins and meets.

## Weights

In [LiftWeightBounds](LiftWeightBounds.lean), project 11 P.M83101, a sample
has a pair of coordinates at each index β. Write the pair as (x, u) and
put y = A + Δ − x. Inside the truncated strip we have

```text
A ≤ x + u < A + Δ,     hence     y − Δ ≤ u < y.
```

The lift puts the normalized grid coordinate q within 3 of y. In
particular q − (3 + Δ) ≤ u and u − 3 ≤ q. These two inequalities
explain the different losses in the two directions.

Let b be the number of grid coordinates. The scale ensures that
b(3 + Δ) ≤ eN. The tail in the outer region consists of points where
some pair sum reaches A + Δ or the sum of second coordinates reaches N.
Inside the strip only the second alternative is possible.

- If the total grid weight is at least (1 + e)N, every nearby sample
  in the strip has total second coordinate at least N. This grid block
  lies in the lifted tail.
- If a grid block comes from the tail, its total weight is at least
  N − 3b, hence at least (1 − e)N.
- For weights between zero and one, multiplying u − 3 ≤ q by a weight
  costs at most 3 per coordinate. A half-space at γN therefore gives
  a grid weight at least (γ − e)N, with the lifted tail as a second
  possibility.

These are the inclusions used in P.M57609, lines 51–55.

## Translated thresholds

In [LiftThresholdBounds](LiftThresholdBounds.lean), P.M16142, take the
nonempty set U of coordinates over the selected slots. Write
c = |U| A − θN. The symmetry translating the half-space preserves length,
the outer region and the part discarded outside the strip. Subtracting
the discarded length reduces the comparison to Gaussian mass in the strip,
with the length tolerance retained.

Compare the half-spaces cut at c and at c + 9|U|. The deeper one maps
inside the required grid region. Indeed, the grid constraint uses
q − Δ + 6. The lift gives q ≤ y + 3, so

```text
q − Δ + 6 ≤ A + 9 − x.
```

Summing over U proves the inclusion. The polynomial representing the
translation has constant coefficient one. [GridShifts](GridShifts.lean)
makes its action a unit, so the image of this region has the same length.

The uncovered part is contained in a slab of width 9|U|. Its mass is
at most (2/5)·9|U|/σ. One length comparison costs η = 1/(4σ) and a join
costs 2η. Since |U| ≤ b, the total error is bounded by

```text
(2/5)·9|U|/σ + 3η ≤ ((18/5)b + 3/4)/σ.
```

This is the threshold input in P.M57609, lines 56–58. The
[declaration map](../data/local-bounds.tsv) pairs the original statements
with the corresponding proofs, including the private lemmas.

## The box outside the kernel

The lower bound needs a part of the box that survives the product of all
the coordinate shifts. There are b coordinates. Put h = ⌈N⌉. For a set I
of already shifted coordinates, let H be the grid box with weight intervals
[Δ + 3, 2Δ + 3), translated by h in the coordinates of I. Take β outside I.

The [assembly](LocalEstimate.lean) supplies the scale and lift-length
bounds for the one-coordinate argument. The product estimate uses the
scale and Gaussian box bounds together with the one-coordinate result.

### One fresh coordinate

[CoordinateKernel](CoordinateKernel.lean) follows P.M28370. Write g for
the β-shift raised to the power p to the level of β. One application of g
increases the normalized weight at β by 1. Let V be the part of H killed
by gʰ. The grid supplies a polynomial f with f(0) = 1.

Why is projecting f(g)V back onto H enough to estimate the length of V?
Extend H upwards in the β direction and call the overflow U. Both U and
H ∪ U are stable under g. If the projection kills f(g)v for v in V, then
f(g)v lies in U. Bézout gives polynomials r and s with

```text
r(X) f(X) + s(X) Xʰ = 1.
```

Apply this identity at g. The second term kills v, so v belongs to U as
well as H. Their disjointness forces v = 0. This is the length equality
in `length_project_aeval_eq`.

Now split W = f(g)V at the lifted cut. Projection preserves the cut because
the lift is graded. The two contributions are bounded separately.

* In `hTailLoss`, the length of W lost at the cut is at most the mass of
  the event that some second coordinate is at least R, plus 1/(4σ).
  Here [R = σ²](../RationalAbc/LocalEstimate/Parameters.lean#L24-L36).
* In `hGaussian`, the length of the cut inside H is at most the mass of
  the wider box with intervals [Δ, 2Δ + 6], times exp(−(a − 1)²/4),
  plus 1/(4σ). The wider intervals account for the error of 3 in the lift.

Comparing the kernels of the projection on W and on its intersection
with the cut adds these estimates, giving P.M57609 lines 63–68.

### All coordinates

[BoxKernel](BoxKernel.lean) follows P.M43350. The inner box with intervals
[Δ + 6, 2Δ) lifts into the starting grid box, giving length at least v.
The [Gaussian box bounds](../RationalAbc/LocalEstimate/Gaussian.md) give
mass at most 3v for each wider box and at most 1/σ for the tail.

The induction in `kernel_and_image_of_product` keeps track of the image as
well as the kernel. For a list with no repetitions, the tail acts first.
The image of that product lies in the box with the tail coordinates
already shifted. The head is therefore a fresh coordinate, where the
same estimate applies. Adding the b losses gives

```text
b · (3v · exp(−(a − 1)²/4) + 1/σ + 1/(2σ)) ≤ v/2 + 3b/(2σ).
```

The size hypothesis `S.sizes.tail.2` gives 6b ≤ exp((a − 1)²/4), and v is at least
twice the required main term. Subtracting the loss gives
`massLowerBound dep n a e − 3b/(2σ)` as a lower bound on the length
outside the product kernel, as required in P.M57609 lines 69–70.

## Bounds on relative length

For two subspaces A and B, put

```text
rel(A, B) = length(A) − length(A ⊓ B).
```

This measures how much of A is missing from B. The order matters. The
two estimates below concern different hypotheses and different choices
of B. They become inputs to the same local comparison.

### Upper bound from a translated span

[RelativeUpperBound](RelativeUpperBound.lean), P.M76110, takes A to be
a threshold at z on T′ with parameter x′. The comparison B is the join
of the thresholds at the points in a nonempty list, on T ⊆ T′ with
parameter x + x′ + e. Common vanishing at the listed points implies
vanishing at z on the specified polynomial space.

[TranslatedSpan](TranslatedSpan.lean) turns this implication into a
decomposition. For a translated term, the multiplier has indicator
weight at most xN. A grid shift adds precisely this monomial weight.
Restricting the sum to T and allowing eN for the offsets places its
image in the corresponding relaxed threshold. The remainder has weight
at least (1 + e)N, so its image lies in the lifted tail. Every threshold
in the join contains that tail.

Thus the lifted grid atom at z is below the grid join. On the right only
an inclusion into the lift of B is used. There is no error per point.
The threshold error on the left and the lift comparison give the following
bound. The last inequality uses b ≥ 1.

```text
rel(A, B) ≤ ((18/5)b + 3/4)/σ + 1/(4σ) ≤ 5b/σ.
```

### Lower bound from the surviving box

[RelativeLowerBound](RelativeLowerBound.lean), P.M68730, compares the
threshold at z on T, with parameter x ≥ e, to the evaluation of an
admissible word K. Let H denote the grid box, f the operator for the
translation at z, C the grid evaluation of K, and U = H ⊓ f⁻¹(C).

The [low-weight projection argument](LowWeightProjection.lean) uses
the polynomial hypothesis for the relaxed word. All the requisite
coefficients vanish on U. The shortness property of the
[coefficient projections](CoefficientProjections.md) then bounds the
length of U by the length inside the product kernel.

The maps on H and U have the same kernel. Subtracting their image and
kernel formulas gives

```text
length(H) − length(U) ≤ rel(f(H), C).
```

For the shifted box f(H), each summand in the threshold test is at most
Δ + 9. The scale conditions give b(Δ + 9) ≤ eN ≤ xN, so the box lies
in the lifted threshold. The relative triangle inequality allows C to be
replaced by the lift of the original word, at cost 5b/σ per leaf.
The box loss 3b/(2σ) and one lift tolerance 1/(4σ) together cost at
most another 5b/σ. This leaves the lower bound

```text
massLowerBound dep n a e − (leafCount K + 1) · 5b/σ.
```

The exact hypotheses and conclusions are P.M57609 lines 82–90.

## Tracing cells to the grid

[CellTrace](CellTrace.lean) follows P.M55470. Let M be the cell of the
outer region and K the cell of its discarded part. To trace a subspace S,
intersect it with M, add K and pass to the quotient M/K.

The [trace theorem](CellTrace.lean#L121) starts with a grading G on M/K.
For each set H of grid indices, the span of its blocks is assumed to equal
the trace of the cell labelled by H. The task is to show that the trace
of S splits according to this grading.

A measurable set E gives a projection e(E). It preserves M and K because
both split over E and its complement. Its induced operator on M/K has
image equal to the trace of the cell of E intersected with the outer
region. The proof now has to identify this operator with a grid projection.

For a sample with first coordinates x, the integer label at β is

```text
⌊(A + Δ) pᴰ⌋ − ⌊x(β) pᴰ⌋.
```

On the truncated strip, x(β) ≤ A + Δ, so all labels are natural numbers.
Fix a grid index i. Take E to be the samples labelled i and F the samples
with another natural label. A sample in the outer region outside E may
have a negative label. In that case it belongs to the discarded region.
Consequently the image for E lies in the i block, and the image for Eᶜ
lies in the complementary blocks after passing to M/K.

Write q for the induced projection of E and π for the grid projection
at i. The complementary projections are 1 − q and 1 − π. The two image
inclusions give π(1 − q) = 0 and (1 − π)q = 0. Hence π = πq = q.
A subspace that splits over every measurable cell has trace stable
under every π, which is the grading required by P.M57609 lines 17–20.
