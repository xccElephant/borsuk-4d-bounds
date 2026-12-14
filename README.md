# Five-part Borsuk partitions in four dimensions at small and large circumradius

**Chucheng Xiang** · [ORCID 0009-0000-3310-5528](https://orcid.org/0009-0000-3310-5528) · [xcc2020@mail.ustc.edu.cn](mailto:xcc2020@mail.ustc.edu.cn)

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification workflow](.github/workflows/verify.yml)

Let $K$ be any bounded subset of Euclidean four-space of positive diameter $D$, and let $R$ be its minimum enclosing radius. Write $r=R^2/D^2$. The preprint gives computer-assisted proofs of the following sufficient conditions for a partition into at most five parts.

| Condition | Diameter of every part |
| --- | --- |
| $r \le 15461/50000 = 0.30922$ | Strictly less than $D$ |
| $r \ge 7327/20000 = 0.36635$ | At most $0.999983828D$ |
| Four points of the closed convex hull have their own squared circumradius at least $0.3641D^2$ | At most $0.999912490D$ |

**The unrestricted four-dimensional Borsuk problem remains open.** The first two results do not settle the whole interval $0.30922 < r < 0.36635$. The four-point condition is an additional sufficient condition, not a radius-only improvement to 0.3641. These are mathematical arguments with exact finite certificates, not a formal proof in a theorem prover.

## Verify offline

Use Linux, Python 3.10 or later, and Clang or GCC with `__int128` support. No Python packages, network access, numerical optimizer, or GPU are needed. From the repository root:

```sh
CC=clang python3 -I -B verify.py
```

This runs every check sequentially and prints `PASS: all` on success. For separate runs (the three parallel CI jobs):

```sh
python3 -I -B verify.py large
python3 -I -B verify.py small-python
CC=clang python3 -I -B verify.py small-c
```

The first two commands alone check both mathematical bounds using arbitrary-precision Python. The third gives two additional implementations of the small-radius check. It compiles in a temporary directory with signed-overflow trapping. Do not disable assertions. The driver checks the input digests and the small-radius parameters; any failed check or unexpected verdict stops the run. The Python tree check uses four worker processes.

## What the programs establish

- **Large radius, Sections 2–4.** [The checker](verification/large.py) bounds the polar expansion through degree six and verifies the [149 rational score rows](certificates/large.json). The 330 elementary rectangles consist of 91 covered by the four-anchor argument, 9 impossible by the height inequality, and 230 covered directly. Both central and peripheral vertex comparisons are checked. The final ceiling is `999983828` in billionths of the input diameter.
- **Small radius, Sections 5–6.** The [new tree](certificates/small.tree) contains 178,617 nodes, including 2,574 quadratic leaves. All three checkers verify 29,925,981 three-dimensional interval leaves. The Python implementation checks exact leading principal minors instead of trusting stored triangular factors. The geometric and measure arguments relating these tests to the partition are in the paper.
- **Appendix.** [The lens check](verification/lens.py) rules out one ordered-gap rule on a specified contact lens. [The asymmetric check](verification/asymmetric.py) certifies a five-part partition even after enlarging that lens. Neither is a counterexample to Borsuk's conjecture.

## Scope and attribution

The small-radius argument extends [Aditya Reddy Pullagurla, version 1](https://doi.org/10.5281/zenodo.24829824), whose endpoint was 0.3092. The new tree is adapted from that release's `data/cert_r3092.txt`. It has not merely been relabeled: interval bounds were recomputed and failed leaves were subdivided or replaced. The three programs in [verification/pullagurla](verification/pullagurla/) are unmodified copies from the same archive. Its SHA-256 is `82efe5b2ff69768977a5c30a2e5bf7584f028c8030f200293cdd20e9b5df9357`.

The large-radius proof uses the polar frame and ordered coordinate gaps of [Qian Peng and Peiwei Wu, version 3.1.0](https://github.com/zxcipo753/borsuk4d-five-partition/blob/4e60b7ee86e494c807419ed710fb0e77a53510b9/paper/main.tex#L68-L85), who give a five-part condition from 0.373. The present argument chooses a lightest contact and retains an inequality from its ball. The four-anchor branch uses the width of the original set. The conclusion is for the set, not necessarily for its full contact lens.

## Build the paper

The bibliography is included in the source. With TeX Live, Latin Modern and `latexmk`:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex
```

## License

The original material is released under the [MIT License](LICENSE). The [original copyright and MIT notice](verification/pullagurla/LICENSE) also apply to the three redistributed verifiers and the portions of the small-radius certificate derived from Pullagurla's data. Please cite the paper and the earlier work relevant to the part you use.
