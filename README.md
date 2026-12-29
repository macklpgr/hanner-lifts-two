# Two-dimensional lifts of Hanner polytopes with segments over the vertices

[Hexagon 2612.10436](https://hexagonmath.org/2612.10436) · [interactive page](https://onlytheorems.com/paper/hanner-lifts-two)

In 1989 Gil Kalai conjectured that a centrally symmetric convex polytope of dimension d has at least 3^d nonempty faces, counting the polytope itself. It is open from dimension six on. This paper proves it for some polytopes that have a Hanner polytope as a shadow two dimensions lower. Cubes and cross-polytopes are examples of Hanner polytopes.

Let P be centrally symmetric of dimension b + 2, and let a linear projection map it onto a Hanner polytope K of dimension b.

> **Theorem 1.** Suppose that over every face S of K of codimension at least three, the part of P above S has dimension dim S + 1. Then P has at least **3^(b+2)** nonempty faces.

So the fibers over the corners of K are segments. Polygons may first appear over facets or over ridges, in any pattern.

> **Theorem 2.** The same bound holds if the fibers over the corners of K are parallel segments, their images along the common direction lie on the graph of an affine function, and one of two further conditions holds. Either the image has points on both sides of that graph over at most one pair of opposite facets of K, or polygons occur only over faces of codimension at most two.

**The general case is still open.** We don't know the bound for all projections with a two-dimensional kernel onto a Hanner polytope.

This continues [One-dimensional lifts of Hanner polytopes](https://github.com/macklpgr/hanner-lifts), which has the case of a one-dimensional kernel without conditions.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex)
- The certificates used for b = 4: [certificates.json](check/certificates.json)

## Check it yourself

One step of the proof of Theorem 1, for b = 4, uses four lists of integers. Two programs that share no code check them. You need only Python 3, and each takes a few seconds.

```sh
python3 check/certificates.py
python3 check/certificates2.py
```

The other programs are tests in exact arithmetic. They are not part of the proof.

```sh
python3 check/words.py      # the case distinction of Lemma 8, for three pairs of letters
python3 check/lifts2.py     # random polytopes of dimension 4 to 6 for Theorem 2
python3 check/heights.py    # random lifts for the case b = 4 of Theorem 1
```

All of them ran on this version, with the output in the `.txt` files next to them. There is no Lean proof.

## Who did what

The mathematics was found and written by AI systems run by Mack Grenfell. GPT-6.3 Astra, working in Codex, found the theorems, the proofs and the certificates. Claude Opus 5.6 checked every step again, shortened part of the proof, wrote the second checker and the tests, and wrote the paper.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
