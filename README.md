# The Kneser–Poulsen inequalities on the sphere and the hyperbolic plane

Peiwei Wu and Qian Peng.

**Cite this paper**

Wu, P., & Peng, Q. (2026). *The Kneser–Poulsen inequalities on the sphere and the hyperbolic plane* (Version 2.0.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.24789090](https://doi.org/10.5281/zenodo.24789090)

[First archived version](https://doi.org/10.5281/zenodo.24766250)

[Manuscript (PDF)](paper.pdf) · [TeX source](paper.tex) · [Proof replay instructions](proof/REPLAY.md)

For any finite family of closed geodesic disks on the unit two-sphere or in the hyperbolic plane, a pairwise expansion of the centers weakly increases the area of the union and weakly decreases the area of the common intersection. Each disk keeps its own nonnegative radius. The spherical result allows disconnected intersections and caps on either side of a hemisphere in size. The hyperbolic union may have holes. The hyperbolic intersection inequality was proved by Csikós and Horváth. Together with the Euclidean theorem of Bezdek and Connelly, these results cover all complete simply connected surfaces of constant curvature by rescaling. The proof compares the exponential area transforms at the two endpoint configurations. In each geometry a divided-difference identity gives a positive kernel for the off-diagonal mixed derivatives of a polynomial test. Binomial threshold polynomials recover disk areas. Both geometric endpoint theorems are formalized in Lean 4.

## Formal verification

The [spherical theorem](proof/SphereTwoKP.lean) and [hyperbolic theorem](proof/HyperbolicTwoKP.lean) are stated for arbitrary finite families. The project targets Lean 4.19.0. The [kernel replay](proof/final-replay.log) covers 48 public theorems in 18 modules.

## Author contributions and use of AI

Peiwei Wu and Qian Peng selected the unrestricted two-dimensional endpoint problem, discussed the scope of the results and reviewed parts of the mathematical argument and exposition. Codex assisted with deriving the comparison identities, checking the literature, writing and replaying the Lean proofs, and drafting the manuscript. Google Gemini assisted with revision, figures and typesetting.
