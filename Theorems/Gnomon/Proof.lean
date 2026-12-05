import Mathlib
import Theorems.Gnomon.A
import Theorems.Gnomon.B
import Theorems.Gnomon.Equiv

/-!
# Theorem of the gnomon: proof (Euler)

Statement B is proved by elementary algebra: the hypotheses force `H = A + s•AB`,
`F = B + s•AD`, `I = A + s•AD`, `G = C - s•AB` where `P = A + s•AC`; then both shoelace sums equal
`2 s (1-s) det(AB, AD)`. Statement A follows through `TuriMath.Gnomon.equiv`.
No Mathlib theorem of the gnomon is used.
-/

open TuriMath.Gnomon.B
namespace TuriMath.Gnomon

lemma core2 (A B C D P G H I F : ℝ × ℝ) (h1 : B.1 - A.1 = C.1 - D.1) (h2 : B.2 - A.2 = C.2 - D.2)
    (hd : det (B - A) (D - A) ≠ 0) (hP : OnSeg A C P)
    (hG : OnSeg C D G) (hG' : det (G - P) (D - A) = 0)
    (hH : OnSeg A B H) (hH' : det (H - P) (D - A) = 0)
    (hI : OnSeg A D I) (hI' : det (I - P) (B - A) = 0)
    (hF : OnSeg B C F) (hF' : det (F - P) (B - A) = 0) :
    quadArea H B F P = quadArea I P G D := by
  obtain ⟨s, -, -, p1, p2⟩ := hP
  obtain ⟨g, -, -, g1, g2⟩ := hG
  obtain ⟨h, -, -, k1, k2⟩ := hH
  obtain ⟨i, -, -, i1, i2⟩ := hI
  obtain ⟨f, -, -, f1, f2⟩ := hF
  simp only [det, Prod.fst_sub, Prod.snd_sub] at *
  have c1 : C.1 = B.1 - A.1 + D.1 := by linarith
  have c2 : C.2 = B.2 - A.2 + D.2 := by linarith
  rw [k1, k2, p1, p2, c1, c2] at hH'
  rw [g1, g2, p1, p2, c1, c2] at hG'
  rw [i1, i2, p1, p2, c1, c2] at hI'
  rw [f1, f2, p1, p2, c1, c2] at hF'
  have eh : h = s := by
    have : (h - s) * ((B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1)) = 0 := by
      linear_combination hH'
    have := (mul_eq_zero.mp this).resolve_right hd; linarith
  have eg : g = 1 - s := by
    have : (g - (1 - s)) * ((B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1)) = 0 := by
      linear_combination -hG'
    have := (mul_eq_zero.mp this).resolve_right hd; linarith
  have ei : i = s := by
    have : (i - s) * ((B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1)) = 0 := by
      linear_combination -hI'
    have := (mul_eq_zero.mp this).resolve_right hd; linarith
  have ef : f = s := by
    have : (f - s) * ((B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1)) = 0 := by
      linear_combination -hF'
    have := (mul_eq_zero.mp this).resolve_right hd; linarith
  subst eh eg ei ef
  unfold quadArea
  rw [k1, k2, p1, p2, f1, f2, i1, i2, g1, g2, c1, c2]
  congr 2
  ring

theorem main : A.Statement := equiv.2 (by
  intro A B C D P G H I F h1 h2 hd hP hG hG' hH hH' hI hI' hF hF'
  exact core2 A B C D P G H I F h1 h2 hd hP hG hG' hH hH' hI hI' hF hF')

end TuriMath.Gnomon
