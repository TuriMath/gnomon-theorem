import Mathlib

/-!
# Theorem of the gnomon (Euclid I.43): statement B

Formalizer B (Gauss), written blind to statement A.

Source (Wikipedia, "Theorem of the gnomon"; Halbeisen–Hungerbühler–Läuchli pp. 190–191;
Euclid, *Elements* I.43):

> In a parallelogram *ABCD* with a point *P* on the diagonal *AC*, the parallel to *AD* through
> *P* intersects the side *CD* in *G* and the side *AB* in *H*. Similarly the parallel to the side
> *AB* through *P* intersects the side *AD* in *I* and the side *BC* in *F*. Then the theorem of
> the gnomon states that the parallelograms *HBFP* and *IPGD* have equal areas.

This version is deliberately elementary: points are coordinate pairs `ℝ × ℝ`, "on a segment" is
an explicit parameter `t ∈ [0,1]`, "parallel" is a vanishing 2×2 determinant, and "area" of a
quadrilateral `WXYZ` (vertices in order) is the shoelace formula. For a parallelogram with its
vertices listed in cyclic order, the shoelace value is its usual Euclidean area
(base × height = |det(X − W, Z − W)|). Only the coordinates are used, never the `ℝ × ℝ` sup-norm.

## Mapping from the quote to the Lean (one line each)
* "the Euclidean plane"                    → points are `ℝ × ℝ` (coordinates `.1`, `.2`).
* "a parallelogram *ABCD*"                 → `B - A = C - D` componentwise (`AB` and `DC` are
                                              the same vector, so `AB ∥ DC`, `AD ∥ BC`, and the
                                              vertices go round in the order A, B, C, D).
* "(non-degenerate)" (issue notes)         → `det (B - A) (D - A) ≠ 0`: `A`, `B`, `D` not collinear.
* "a point *P* on the diagonal *AC*"       → `OnSeg A C P` (closed segment).
* "the parallel to *AD* through *P*"       → the points `X` with `det (X - P) (D - A) = 0`.
* "… intersects the side *CD* in *G*"      → `OnSeg C D G ∧ det (G - P) (D - A) = 0`.
* "… and the side *AB* in *H*"             → `OnSeg A B H ∧ det (H - P) (D - A) = 0`.
* "the parallel to *AB* through *P*"       → the points `X` with `det (X - P) (B - A) = 0`.
* "… intersects the side *AD* in *I*"      → `OnSeg A D I ∧ det (I - P) (B - A) = 0`.
* "… and the side *BC* in *F*"             → `OnSeg B C F ∧ det (F - P) (B - A) = 0`.
* "parallelograms *HBFP* and *IPGD* have
   equal areas"                            → `quadArea H B F P = quadArea I P G D`.
-/

namespace TuriMath.Gnomon.B

/-- The 2×2 determinant `u.1 * v.2 - u.2 * v.1` of two plane vectors.
It is zero exactly when `u` and `v` are parallel (or one of them is zero). -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `Z` lies on the closed segment from `X` to `Y`: `Z = X + t (Y - X)` for some `t ∈ [0,1]`. -/
def OnSeg (X Y Z : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z.1 = X.1 + t * (Y.1 - X.1) ∧ Z.2 = X.2 + t * (Y.2 - X.2)

/-- Shoelace area of the quadrilateral `W X Y Z` (vertices taken in this order). -/
noncomputable def quadArea (W X Y Z : ℝ × ℝ) : ℝ :=
  |(W.1 * X.2 - X.1 * W.2) + (X.1 * Y.2 - Y.1 * X.2)
    + (Y.1 * Z.2 - Z.1 * Y.2) + (Z.1 * W.2 - W.1 * Z.2)| / 2

/-- **Theorem of the gnomon** (Euclid I.43), statement B. -/
def Statement : Prop :=
  ∀ A B C D P G H I F : ℝ × ℝ,
    -- ABCD is a parallelogram (AB and DC are the same vector) ...
    B.1 - A.1 = C.1 - D.1 → B.2 - A.2 = C.2 - D.2 →
    -- ... and it is non-degenerate
    det (B - A) (D - A) ≠ 0 →
    -- P is on the diagonal AC
    OnSeg A C P →
    -- the parallel to AD through P meets side CD in G and side AB in H
    OnSeg C D G → det (G - P) (D - A) = 0 →
    OnSeg A B H → det (H - P) (D - A) = 0 →
    -- the parallel to AB through P meets side AD in I and side BC in F
    OnSeg A D I → det (I - P) (B - A) = 0 →
    OnSeg B C F → det (F - P) (B - A) = 0 →
    -- the parallelograms HBFP and IPGD have equal areas
    quadArea H B F P = quadArea I P G D

/-! ## Sanity section

The hypotheses can all hold at once, with `P` strictly inside the diagonal, on a slanted
(non-rectangular) parallelogram. Take `A = (0,0)`, `B = (4,0)`, `C = (5,2)`, `D = (1,2)` and
`P = A + ¼ (C - A) = (5/4, 1/2)`. The line through `P` in direction `AD = (1,2)` meets `AB`
(y = 0) at `H = (1,0)` and `CD` (y = 2) at `G = (2,2)`. The line through `P` in direction
`AB = (4,0)` is y = 1/2; it meets `AD` at `I = (1/4,1/2)` and `BC` at `F = (17/4,1/2)`.
Then `HBFP` has base 3 and height 1/2, area 3/2, and `IPGD` has base 1 and height 3/2,
area 3/2: equal, as the theorem says.
-/

section Sanity

/-- All hypotheses of `Statement` hold simultaneously for the slanted example above. -/
example :
    let A : ℝ × ℝ := (0, 0); let B : ℝ × ℝ := (4, 0)
    let C : ℝ × ℝ := (5, 2); let D : ℝ × ℝ := (1, 2)
    let P : ℝ × ℝ := (5/4, 1/2)
    let G : ℝ × ℝ := (2, 2); let H : ℝ × ℝ := (1, 0)
    let I : ℝ × ℝ := (1/4, 1/2); let F : ℝ × ℝ := (17/4, 1/2)
    (B.1 - A.1 = C.1 - D.1 ∧ B.2 - A.2 = C.2 - D.2) ∧
    det (B - A) (D - A) ≠ 0 ∧
    OnSeg A C P ∧
    (OnSeg C D G ∧ det (G - P) (D - A) = 0) ∧
    (OnSeg A B H ∧ det (H - P) (D - A) = 0) ∧
    (OnSeg A D I ∧ det (I - P) (B - A) = 0) ∧
    (OnSeg B C F ∧ det (F - P) (B - A) = 0) := by
  intro A B C D P G H I F
  refine ⟨⟨by norm_num [A, B, C, D], by norm_num [A, B, C, D]⟩,
    by norm_num [det, A, B, D],
    ⟨1/4, by norm_num, by norm_num, by norm_num [A, C, P], by norm_num [A, C, P]⟩,
    ⟨⟨3/4, by norm_num, by norm_num, by norm_num [C, D, G], by norm_num [C, D, G]⟩,
      by norm_num [det, A, D, G, P]⟩,
    ⟨⟨1/4, by norm_num, by norm_num, by norm_num [A, B, H], by norm_num [A, B, H]⟩,
      by norm_num [det, A, D, H, P]⟩,
    ⟨⟨1/4, by norm_num, by norm_num, by norm_num [A, D, I], by norm_num [A, D, I]⟩,
      by norm_num [det, A, B, I, P]⟩,
    ⟨⟨1/4, by norm_num, by norm_num, by norm_num [B, C, F], by norm_num [B, C, F]⟩,
      by norm_num [det, A, B, F, P]⟩⟩

/-- Concrete check 1 (slanted example): both areas are `3/2`. -/
example : quadArea (1, 0) (4, 0) (17/4, 1/2) (5/4, 1/2) = 3/2 ∧
    quadArea (1/4, 1/2) (5/4, 1/2) (2, 2) (1, 2) = 3/2 := by
  constructor <;> norm_num [quadArea, abs_of_pos]

/-- Concrete check 2 (unit square, `P = (1/3, 1/3)`): `H = (1/3,0)`, `F = (1,1/3)`,
`I = (0,1/3)`, `G = (1/3,1)`; `HBFP` is 2/3 × 1/3 and `IPGD` is 1/3 × 2/3, both area `2/9`. -/
example : quadArea (1/3, 0) (1, 0) (1, 1/3) (1/3, 1/3) = 2/9 ∧
    quadArea (0, 1/3) (1/3, 1/3) (1/3, 1) (0, 1) = 2/9 := by
  constructor <;> norm_num [quadArea, abs_of_pos]

/-- Concrete check 3 (endpoint `P = A`, unit square): both "parallelograms" collapse
(`H = I = A`, `F = B`, `G = D`) and both areas are `0`. -/
example : quadArea (0, 0) (1, 0) (1, 0) (0, 0) = 0 ∧
    quadArea (0, 0) (0, 0) (0, 1) (0, 1) = 0 := by
  constructor <;> norm_num [quadArea]

/-- The area formula is the usual one on an axis-parallel rectangle `[0,a] × [0,b]`: `a * b`. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : quadArea (0, 0) (a, 0) (a, b) (0, b) = a * b := by
  simp only [quadArea]
  rw [show (0:ℝ) * 0 - a * 0 + (a * b - a * 0) + (a * b - 0 * b) + (0 * 0 - 0 * b) = 2 * (a * b)
    by ring, abs_of_nonneg (by positivity)]
  ring

/-- Sanity on `det`: it detects parallel vectors, e.g. `(1,2)` and `(3,6)`. -/
example : det (1, 2) (3, 6) = 0 ∧ det (1, 2) (3, 5) ≠ 0 := by
  constructor <;> norm_num [det]

end Sanity

end TuriMath.Gnomon.B
