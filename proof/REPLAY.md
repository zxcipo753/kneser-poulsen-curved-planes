# Checking the two plane theorems

The formalization targets Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All project modules are supplied as Lean source. The two entry points are

- `CurvedKP.Planes.sphere_two_kneser_poulsen` in `SphereTwoKP.lean`.
- `CurvedKP.Planes.Hyperbolic.hyperbolic_two_kneser_poulsen` in `HyperbolicTwoKP.lean`.

Use a checkout of the pinned mathlib with its dependencies and build cache installed. With the matching `lake` on the executable path, run

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 LAKE_BIN=lake python3 replay.py --fresh
```

The runner checks the mathlib revision and Lean version, recompiles every local module and audits the reported theorem axioms. It builds missing mathlib objects from the pinned checkout. Generated objects are placed under `.lean-build/`. In the authors' development workspace the default paths select the pinned checkout and toolchain directly.

The sphere is the metric unit sphere in three-dimensional Euclidean space. Its geodesic distance is the arccosine of the ambient inner product and its area is mathlib's `volume.toSphere`. `SphereTwoHeight.lean` proves the complete pushforward law of the height coordinate. `SphereTwoPolynomial.lean` proves the polynomial identity by differentiation under a compact integral. `SphereTwoKP.lean` takes the Bernstein limit for closed intersections, exhausts open intersections by closed ones, and uses antipodal complements for unions.

The hyperbolic endpoint is stated on mathlib's Poincaré upper half-plane with its metric closed balls. `upperArea` is Lebesgue measure in real and imaginary coordinates weighted by the inverse square of the imaginary part. `HyperbolicChart.lean` proves the area-preserving change of variables to the hyperboloid and the identity between the Lorentz pairing and the hyperbolic cosine of the metric distance. `HyperbolicArea.lean` proves the transform for every future timelike covector. `HyperbolicPolynomial.lean` compares polynomials whose constant coefficient vanishes. `HyperbolicLimits.lean` integrates the union polynomial as a single function and proves finiteness of both hard-threshold areas for nonempty families.

Each endpoint accepts an arbitrary finite label type. The hyperbolic theorem compares extended nonnegative real areas, so it includes the infinite-area intersection of the empty family.

The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
