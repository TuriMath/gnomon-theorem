import Mathlib

/-!
# Theorem of the gnomon (Euclid I.43): statement A (Noether)

Choices:
* The plane is `EuclideanSpace ℝ (Fin 2)`; "area" is its Lebesgue measure `volume`
  (the Euclidean area), applied to the closed region of the parallelogram.
* The region of a parallelogram `WXYZ` is `convexHull ℝ {W, X, Y, Z}`: a parallelogram is
  convex, so its region is the convex hull of its four vertices.
* "Parallelogram `ABCD`" (vertices in that order): `B -ᵥ A = C -ᵥ D` (so `AB ∥ DC`, `AD ∥ BC`),
  non-degenerate: `A, B, D` affinely independent.
* "The parallel to `AD` through `P`" is `AffineSubspace.mk' P (line[ℝ, A, D]).direction`,
  the line through `P` with the direction of line `AD`; likewise for `AB`.
* "Side `XY`" is the closed segment `segment ℝ X Y`; "`P` on the diagonal `AC`" is
  `P ∈ segment ℝ A C`.
* Areas are compared as `ℝ≥0∞` values (both are finite; no `toReal` needed).
-/

namespace TuriMath.Gnomon.A

open MeasureTheory

/-- **Theorem of the gnomon.** Source quote, line by line:

* "In a parallelogram *ABCD*" — `AffineIndependent ℝ ![A, B, D]` and `B -ᵥ A = C -ᵥ D`.
* "with a point *P* on the diagonal *AC*" — `P ∈ segment ℝ A C`.
* "the parallel to *AD* through *P* intersects the side *CD* in *G*" —
  `G ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction` and `G ∈ segment ℝ C D`.
* "and the side *AB* in *H*" —
  `H ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction` and `H ∈ segment ℝ A B`.
* "the parallel to the side *AB* through *P* intersects the side *AD* in *I*" —
  `I ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction` and `I ∈ segment ℝ A D`.
* "and the side *BC* in *F*" —
  `F ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction` and `F ∈ segment ℝ B C`.
* "the parallelograms *HBFP* and *IPGD* have equal areas" —
  `volume (convexHull ℝ {H, B, F, P}) = volume (convexHull ℝ {I, P, G, D})`. -/
def Statement : Prop :=
  ∀ A B C D P G H I F : EuclideanSpace ℝ (Fin 2),
    AffineIndependent ℝ ![A, B, D] →
    B -ᵥ A = C -ᵥ D →
    P ∈ segment ℝ A C →
    G ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction → G ∈ segment ℝ C D →
    H ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction → H ∈ segment ℝ A B →
    I ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction → I ∈ segment ℝ A D →
    F ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction → F ∈ segment ℝ B C →
    volume (convexHull ℝ {H, B, F, P}) = volume (convexHull ℝ {I, P, G, D})

/-! ## Sanity: all hypotheses hold at once

The unit square `A = (0,0)`, `B = (1,0)`, `C = (1,1)`, `D = (0,1)` with the centre
`P = (1/2,1/2)`, so `G = (1/2,1)`, `H = (1/2,0)`, `I = (0,1/2)`, `F = (1,1/2)`. -/

example :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let P : EuclideanSpace ℝ (Fin 2) := !₂[1/2, 1/2]
    let G : EuclideanSpace ℝ (Fin 2) := !₂[1/2, 1]
    let H : EuclideanSpace ℝ (Fin 2) := !₂[1/2, 0]
    let I : EuclideanSpace ℝ (Fin 2) := !₂[0, 1/2]
    let F : EuclideanSpace ℝ (Fin 2) := !₂[1, 1/2]
    AffineIndependent ℝ ![A, B, D] ∧
    B -ᵥ A = C -ᵥ D ∧
    P ∈ segment ℝ A C ∧
    G ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction ∧ G ∈ segment ℝ C D ∧
    H ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction ∧ H ∈ segment ℝ A B ∧
    I ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction ∧ I ∈ segment ℝ A D ∧
    F ∈ AffineSubspace.mk' P (line[ℝ, A, B]).direction ∧ F ∈ segment ℝ B C := by
  intro A B C D P G H I F
  have seg : ∀ X Y Z : EuclideanSpace ℝ (Fin 2), (1/2 : ℝ) • X + (1/2 : ℝ) • Y = Z →
      Z ∈ segment ℝ X Y := fun X Y Z h => ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, h⟩
  have par : ∀ X Y Q R : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, t • (Y -ᵥ X) = R -ᵥ Q →
      R ∈ AffineSubspace.mk' Q (line[ℝ, X, Y]).direction := by
    intro X Y Q R t h
    rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton.mpr ⟨t, h⟩
  refine ⟨?_, ?_, seg _ _ _ ?_, par _ _ _ _ (1/2) ?_, seg _ _ _ ?_, par _ _ _ _ (-1/2) ?_,
    seg _ _ _ ?_, par _ _ _ _ (-1/2) ?_, seg _ _ _ ?_, par _ _ _ _ (1/2) ?_, seg _ _ _ ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hv
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hw A,
      Finset.weightedVSubOfPoint_apply] at hv
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
    simp [Fin.sum_univ_three, A, B, D] at h1 h2
    simp [Fin.sum_univ_three] at hw
    intro i; fin_cases i <;> simp <;> linarith
  all_goals ext i; fin_cases i <;> norm_num [A, B, C, D, P, G, H, I, F]

end TuriMath.Gnomon.A
