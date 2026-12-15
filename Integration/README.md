# Using the original lemmas

[The standalone draft](../RationalAbc.lean) assumes elimination and uniform prime selection. It proves [both membership stages](../RationalAbc/Membership.lean) for the original certificate and vanishing test. This optional integration draft connects the argument to project 11. The default Lake target builds only the standalone draft. The full integration has not been compiled.

Start with [Witt coordinates](WittCoordinates.lean) for the polynomial variables, [vanishing](Vanishing.lean) for the submodule filtration and [the predicates](Predicates.lean) for the two-stage argument. These companion files give the definitions separately. The proofs below still refer to the corresponding upstream definitions.

1. [AuxiliaryPolynomial](AuxiliaryPolynomial.lean) supplies all twelve inputs to the original assembly in P.M29792 from the [standalone proofs](../RationalAbc/Certificates.lean). The first projection gives the auxiliary polynomial. The second uses P.M55483 to obtain a separate family of certificates conditional on elimination. [Construction](Construction.lean) applies the [translation of P.M58921](../RationalAbc/Certificates/Construction.lean) at its original type. The rational abc argument uses the auxiliary polynomial and [elimination](Elimination.lean). [Follow the two inputs and the weight bounds in detail](CertificateFromBalance.md).
2. [Contradiction](Contradiction.lean) checks the recursion and the prime-selection predicate against P.M56484. The [standalone translation of P.M03901](../RationalAbc/WeightedPoint.lean) uses the lifted polynomial to contradict vanishing at a prime avoiding $bc$. [Follow the terminal contradiction in detail](PrimeAvoidingBC.md).
3. [PointWeights](PointWeights.lean) and [PolynomialBounds](PolynomialBounds.lean) check the [weighted point](../RationalAbc/WeightedPoint/PointWeights.lean) and [polynomial bounds](../RationalAbc/WeightedPoint/PolynomialBounds.lean) at the original types. Together with [Factorization](../RationalAbc/Factorization.lean) they supply the two arithmetic inputs to the contradiction.
4. [FirstStage](FirstStage.lean) and [SecondStage](SecondStage.lean) check the two [standalone reductions](../RationalAbc/Membership.lean) at their original types. The first uses [coordinate substitution](CoordinateSubstitution.lean), [bounds for substitution](SubstitutionWeights.lean) and [Taylor expansion](FactorMembership.lean). The second uses [two decompositions](../RationalAbc/Membership/BinaryForms.lean) of the same binary form. Both use [weight transfer](WeightTransfer.lean).
5. [UniformSelection](UniformSelection.lean) combines [the local estimate](LocalEstimate.lean) with [the lifting argument](Lifts.lean). [LocalParameters](LocalParameters.lean) supplies the [height and scale inequalities](../RationalAbc/LocalEstimate.md) to the original assembly. [LocalGeometry](LocalGeometry.lean) supplies the [Gaussian slab and box estimates](../RationalAbc/LocalEstimate/Gaussian.md). [LocalArithmetic](LocalArithmetic.lean) supplies [local division and congruence transfer](../RationalAbc/LocalEstimate/Division.md). [TranslatedSpan](TranslatedSpan.lean) applies [finite-dimensional duality](../RationalAbc/LocalEstimate/TranslatedSpan.md) to common vanishing. [LowWeightProjection](LowWeightProjection.lean) supplies [the lift length and coefficient bounds](../RationalAbc/LocalEstimate/Projection.md). [GridShifts](GridShifts.lean) supplies the [monomial shift and unit laws](../RationalAbc/LocalEstimate/GridShifts.md).
6. [RationalAbc](RationalAbc.lean) restores the original vanishing predicate, uses the upstream prime-selection estimate, and applies the readable cutoff proof. The last theorem targets the public statement and requests an axiom report.

The integration still imports 2,461 project 11 modules transitively. The original final proof P.M51623 and its proof wrapper are absent from this dependency graph. Importing the untranslated lemmas lets us test the surrounding argument while we continue to explain them.

## Checking the integration

With [archive parts 10 and 11](../CONTRIBUTING.md#report-what-you-checked), `python3 scripts/check_abc.py ARCHIVE_DIR --all-weights` checks fifteen files against the replayed declarations. These are `AuxiliaryPolynomial`, `Construction`, `PolynomialBounds`, `PointWeights`, `Contradiction`, `LocalParameters`, `LocalGeometry`, `LocalArithmetic`, `TranslatedSpan` and the six membership files in step 4. It also checks the assembly of the membership argument from P.M51623, line 29. The replay omits the imports of the fifteen files. The full build below also checks those imports and the other integration files.

A separate check, `python3 scripts/check_local_lifts.py ARCHIVE_DIR`, replays P.M45432, P.M76083 and P.M79791. It includes the original lattice, action, valuation, projection and lift definitions. It compares three public inputs with the proofs in [GridShifts](GridShifts.lean) and [LowWeightProjection](LowWeightProjection.lean) after replaying [LocalArithmetic](LocalArithmetic.lean). This comparison covers the assembly inputs. The generalized helper statements in the reading edition are documented separately.

Build the original project 11 with the pinned dependencies in a separate environment. Keep its source unchanged. Set `PROJECT11_LEAN_PATH` to the absolute search path from that build, including the original project libraries. From the root of this repository, run

```sh
set -eu
lake build RationalAbc
out=$(mktemp -d)
mkdir -p "$out/Integration"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:${PROJECT11_LEAN_PATH:?set the original project search path}"
for unit in AuxiliaryPolynomial Elimination WittCoordinates Vanishing Predicates CoordinateSubstitution FactorMembership \
            Construction Contradiction FirstStage SecondStage PointWeights PolynomialBounds \
            LocalParameters LocalGeometry LocalArithmetic TranslatedSpan LowWeightProjection GridShifts LocalEstimate Lifts UniformSelection WeightTransfer SubstitutionWeights RationalAbc; do
  lean -o "$out/Integration/$unit.olean" "Integration/$unit.lean"
done
```

Check the public theorem type and the axiom list. Record the two source revisions and any diagnostics. Even a successful integration still uses untranslated upstream mathematics.
