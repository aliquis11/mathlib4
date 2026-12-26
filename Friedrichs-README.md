# Friedrichs extension in Lean

This project formalises the Friedrichs extension of a densely defined, semibounded symmetric operator on a real or complex Hilbert space, using Lean 4 and mathlib.

The development is in [Friedrichs.lean](Friedrichs.lean). It is work in progress, with the aim of contributing reusable definitions and results to mathlib.

## Current progress

The existence argument for the strictly positive case has been formalised through:

- Equipping the original operator domain with the form inner product.
- Completing this space and constructing a continuous, injective embedding into the original Hilbert space.
- Using Riesz representation to define the associated operator and transferring it to the original Hilbert space.
- Proving that this operator is self-adjoint, extends the original operator, and preserves the given positive lower bound.

The uniqueness characterisation of the Friedrichs extension in the strictly positive case has been formalised through:

- Establishing that any self-adjoint extension with domain contained in the completed form domain satisfies the inner product identity that defines the Friedrichs extension.
- Proving that any two self-adjoint extensions with domains contained in the completed form domain must coincide.

The existence argument for the semibounded case has been formalised through:

- Establishing elementary results for operators shifted by a real number.
- Shifting the original operator by `1 - c`, where `c` is a lower bond, to obtain a strictly positive operator.
- Applying the result in the positive case.
- Shifting the resulting extension back, preserving self-adjointness and recovering the original lower bound.

The uniqueness characterisation of the Friedrichs extension in the semibounded case has been formalised through:

- Establishing that any self-adjoint extension with domain contained in the completed form domain (using a shift of `1 - c`) satisfies the inner product identity that defines the Friedrichs extension.
- Proving that any two self-adjoint extensions with domains contained in the completed form (using a shift of `1 - c`) domain must coincide.
- Proving that any two self-adjoint extensions with domains contained in completed form domains, possibly defined using different shifts, must coincide.

The Friedrichs extension is now available as a named definition, with theorems establishing:

- Extension of the original operator.
- Self-adjointness.
- Preservation of the given lower bound.
- Domain containment in the image of the completed form domain.
- Uniqueness among self-adjoint extensions satisfying this domain condition, independently of the admissible shift.

## Integration into mathlib

Supporting results are being prepared as separate contributions:

- Characterise membership in the adjoint domain through an inner-product representation in `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`: [PR #45828](https://github.com/leanprover-community/mathlib4/pull/45828) merged.
- Define the inlcusion map between two nested subspaces as a bundled continuous map in `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Restrict.lean`: [PR #45828](https://github.com/leanprover-community/mathlib4/pull/45828) merged.
- Define `LinearPMap.IsSymmetric` and prove basic lemmas in
`Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`: [PR #46998](https://github.com/leanprover-community/mathlib4/pull/46998) on maintainer queque
- Include the result that a symmetric, surjective operator is densely defined in `LinearPMap.IsSymmetric`: [PR #47685](https://github.com/leanprover-community/mathlib4/pull/47685)/
- Include the result that a symmetric, surjective operator is self-adjoint in `LinearPMap.IsSymmetric`: [PR #47685](https://github.com/leanprover-community/mathlib4/pull/47685)
- Prove that self-adjoint operators are maximally symmetric and establish uniqueness of self-adjoint extensions under domain inclusion in `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`: formalised locally; PR in preparation.
- Establish closability of densely defined symmetric operators and symmetry of their closures in `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`: work in progress locally.
- Possibly define essential self-adjointness and prove basic lemmas.
- Develop lemmas for real scalar shifts, including preservation of symmetry and self-adjointness, the adjoint-shift identity, and lower bounds:
- Possibly extract the representation theorem for densely defined, closed, semibounded Hermitian form in a separate file.
- Integrate the Friedrichs extension itself, including its construction, characterising properties and uniqueness.
