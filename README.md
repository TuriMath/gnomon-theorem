# Theorem of the gnomon

In a parallelogram ABCD (vertices in that order, non-degenerate) in the Euclidean plane, let P lie on the diagonal AC. The parallel to AD through P meets side CD in G and side AB in H; the parallel to AB through P meets side AD in I and side BC in F. Then the parallelograms HBFP and IPGD have equal area.

**Source:** Wikipedia, "Theorem of the gnomon" (section *Theorem*); Halbeisen, Hungerbühler & Läuchli, *Mit harmonischen Verhältnissen zu Kegelschnitten* (2016), pp. 190–191; Euclid, *Elements* I.43.
**Status:** verified, Tier 3; proof in TuriMath/gnomon-theorem#3.

## What is checked

`Theorems/Gnomon/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof goes through the equivalence with statement B, which is pure algebra. Writing P = A + s·AC, the hypotheses force H = A + s·AB, F = B + s·AD, I = A + s·AD and G = C − s·AB. Both shoelace sums for the two parallelograms then equal 2s(1−s)·det(AB, AD). The geometric input, that the area of a parallelogram's convex hull is |det|, sits in `Equiv.lean` (using `addHaar_parallelepiped` and `parallelepiped_eq_convexHull`). No Mathlib theorem of the gnomon is used.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
