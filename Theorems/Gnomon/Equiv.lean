import Mathlib
import Theorems.Gnomon.A
import Theorems.Gnomon.B

/-!
# Theorem of the gnomon: A ↔ B (Euler)

Statement A lives in `EuclideanSpace ℝ (Fin 2)` with `volume (convexHull …)` as area; statement B
uses `ℝ × ℝ`, determinants and the shoelace area. The bridge is coordinatewise:
* `seg_iff`, `par_iff`, `indep_iff` translate segments, parallels and non-degeneracy;
* `core` derives from B-style hypotheses that `HBFP` and `IPGD` are parallelograms
  (`B - H = F - P`, `P - I = G - D`); it is pure algebra (`H = A + s•AB`, etc.);
* `area_para` computes the Lebesgue measure of a parallelogram's convex hull as `|det|`
  (via `parallelepiped` and `addHaar_parallelepiped`), `vol_eq` relates it to the shoelace area.
Neither direction proves the theorem: each takes the other statement as `h` and applies it.
-/

open MeasureTheory Pointwise TuriMath.Gnomon.B
namespace TuriMath.Gnomon
local notation "E2" => EuclideanSpace ℝ (Fin 2)


lemma area_para (W X Y Z : E2) (h : X - W = Y - Z) :
    volume (convexHull ℝ {W, X, Y, Z}) =
      ENNReal.ofReal |(X 0 - W 0) * (Z 1 - W 1) - (X 1 - W 1) * (Z 0 - W 0)| := by
  set v : Fin 2 → E2 := ![X - W, Z - W] with hv
  have hset : ({W, X, Y, Z} : Set E2) = W +ᵥ (∑ i, ({(0 : E2), v i} : Set E2)) := by
    rw [Fin.sum_univ_two]
    have hY : Y = W + (X - W) + (Z - W) := by
      have : Y = X - W + Z := by rw [h]; abel
      rw [this]; abel
    ext p
    simp only [hv, Set.mem_vadd_set, Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, vadd_eq_add]
    constructor
    · rintro (hp | hp | hp | hp) <;> rw [hp]
      · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩, by simp⟩
      · exact ⟨X - W, ⟨X - W, Or.inr rfl, 0, Or.inl rfl, by simp⟩, by abel⟩
      · exact ⟨(X - W) + (Z - W), ⟨X - W, Or.inr rfl, Z - W, Or.inr rfl, rfl⟩, by rw [hY]; abel⟩
      · exact ⟨Z - W, ⟨0, Or.inl rfl, Z - W, Or.inr rfl, by simp⟩, by abel⟩
    · rintro ⟨q, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · left; simp
      · right; right; right; simp
      · right; left; simp
      · right; right; left; rw [hY]; abel
  rw [hset, convexHull_vadd, measure_vadd, ← parallelepiped_eq_convexHull,
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, Measure.addHaar_parallelepiped]
  congr 2
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, hv]
  ring

def toP (x : E2) : ℝ × ℝ := (x 0, x 1)
noncomputable def ofP (p : ℝ × ℝ) : E2 := !₂[p.1, p.2]
@[simp] lemma toP_ofP (p : ℝ × ℝ) : toP (ofP p) = p := by simp [toP, ofP]

lemma seg_iff (X Y Z : E2) : Z ∈ segment ℝ X Y ↔ OnSeg (toP X) (toP Y) (toP Z) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨b, hb, by linarith, ?_, ?_⟩
    · have := congrArg (fun v : E2 => v 0) h
      simp at this; simp [toP]; rw [← this]; have : a = 1 - b := by linarith
      subst this; ring
    · have := congrArg (fun v : E2 => v 1) h
      simp at this; simp [toP]; rw [← this]; have : a = 1 - b := by linarith
      subst this; ring
  · rintro ⟨t, h0, h1, e1, e2⟩
    refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
    ext i; fin_cases i
    · simp [toP] at e1; simp; rw [e1]; ring
    · simp [toP] at e2; simp; rw [e2]; ring

lemma par_iff (A D P Z : E2) (hne : D 0 - A 0 ≠ 0 ∨ D 1 - A 1 ≠ 0) :
    Z ∈ AffineSubspace.mk' P (line[ℝ, A, D]).direction ↔
      det (toP Z - toP P) (toP D - toP A) = 0 := by
  rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair_rev,
    Submodule.mem_span_singleton]
  simp only [det, toP, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun v : E2 => v 0) ht
    have h1 := congrArg (fun v : E2 => v 1) ht
    simp at h0 h1
    rw [← h0, ← h1]; ring
  · intro h
    rcases hne with h0 | h1
    · refine ⟨(Z 0 - P 0) / (D 0 - A 0), ?_⟩
      ext i; fin_cases i
      · simp; field_simp
      · simp; field_simp; linarith
    · refine ⟨(Z 1 - P 1) / (D 1 - A 1), ?_⟩
      ext i; fin_cases i
      · simp; field_simp; linarith
      · simp; field_simp

lemma indep_iff (A B D : E2) :
    AffineIndependent ℝ ![A, B, D] ↔ det (toP B - toP A) (toP D - toP A) ≠ 0 := by
  rw [affineIndependent_iff_of_fintype]
  simp only [det, toP, Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro hind hd
    have key : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * (B 0 - A 0) + b * (D 0 - A 0) = 0 ∧ a * (B 1 - A 1) + b * (D 1 - A 1) = 0 := by
      by_cases c1 : B 0 - A 0 = 0 ∧ D 0 - A 0 = 0
      · by_cases c2 : B 1 - A 1 = 0 ∧ D 1 - A 1 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [c1.1], by simp [c2.1]⟩
        · refine ⟨D 1 - A 1, -(B 1 - A 1), ?_, by rw [c1.1, c1.2]; ring, by ring⟩
          by_contra hh; push_neg at hh; exact c2 ⟨by linarith [hh.2], hh.1⟩
      · refine ⟨D 0 - A 0, -(B 0 - A 0), ?_, by ring, by linarith⟩
        by_contra hh; push_neg at hh; exact c1 ⟨by linarith [hh.2], hh.1⟩
    obtain ⟨a, b, hab, k1, k2⟩ := key
    have := hind ![-(a + b), a, b] (by simp [Fin.sum_univ_three])
      (by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _
          (by simp [Fin.sum_univ_three]) A, Finset.weightedVSubOfPoint_apply]
        ext i; fin_cases i
        · simpa [Fin.sum_univ_three] using k1
        · simpa [Fin.sum_univ_three] using k2)
    rcases hab with h | h
    · exact h (by simpa using this 1)
    · exact h (by simpa using this 2)
  · intro hd w hw hv
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hw A,
      Finset.weightedVSubOfPoint_apply] at hv
    have h1 := congrArg (fun v : E2 => v 0) hv
    have h2 := congrArg (fun v : E2 => v 1) hv
    simp [Fin.sum_univ_three] at h1 h2
    simp [Fin.sum_univ_three] at hw
    have e1 : w 1 * ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) = 0 := by
      linear_combination (D 1 - A 1) * h1 - (D 0 - A 0) * h2
    have e2 : w 2 * ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) = 0 := by
      linear_combination -(B 1 - A 1) * h1 + (B 0 - A 0) * h2
    have a1 := (mul_eq_zero.mp e1).resolve_right hd
    have a2 := (mul_eq_zero.mp e2).resolve_right hd
    intro i; fin_cases i <;> simp <;> linarith

lemma vol_eq (W X Y Z : E2) (h : X - W = Y - Z) :
    volume (convexHull ℝ {W, X, Y, Z}) = ENNReal.ofReal (TuriMath.Gnomon.B.quadArea (toP W) (toP X) (toP Y) (toP Z)) := by
  rw [area_para W X Y Z h]
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  simp at h0 h1
  have hY0 : Y 0 = X 0 + Z 0 - W 0 := by linarith
  have hY1 : Y 1 = X 1 + Z 1 - W 1 := by linarith
  congr 1
  simp only [TuriMath.Gnomon.B.quadArea, toP, hY0, hY1]
  rw [show (W 0 * X 1 - X 0 * W 1 + (X 0 * (X 1 + Z 1 - W 1) - (X 0 + Z 0 - W 0) * X 1) +
      ((X 0 + Z 0 - W 0) * Z 1 - Z 0 * (X 1 + Z 1 - W 1)) + (Z 0 * W 1 - W 0 * Z 1)) =
      2 * ((X 0 - W 0) * (Z 1 - W 1) - (X 1 - W 1) * (Z 0 - W 0)) by ring,
    abs_mul]
  norm_num

lemma core (A B C D P G H I F : ℝ × ℝ) (h1 : B.1 - A.1 = C.1 - D.1) (h2 : B.2 - A.2 = C.2 - D.2)
    (hd : det (B - A) (D - A) ≠ 0) (hP : OnSeg A C P)
    (hG : OnSeg C D G) (hG' : det (G - P) (D - A) = 0)
    (hH : OnSeg A B H) (hH' : det (H - P) (D - A) = 0)
    (hI : OnSeg A D I) (hI' : det (I - P) (B - A) = 0)
    (hF : OnSeg B C F) (hF' : det (F - P) (B - A) = 0) :
    B.1 - H.1 = F.1 - P.1 ∧ B.2 - H.2 = F.2 - P.2 ∧
      P.1 - I.1 = G.1 - D.1 ∧ P.2 - I.2 = G.2 - D.2 := by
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
  rw [k1, k2, p1, p2, f1, f2, i1, i2, g1, g2, c1, c2]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma vec_eq (X W Y Z : E2) (h0 : X 0 - W 0 = Y 0 - Z 0) (h1 : X 1 - W 1 = Y 1 - Z 1) :
    X - W = Y - Z := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma ne_of_det {u v : ℝ × ℝ} (h : det u v ≠ 0) : (u.1 ≠ 0 ∨ u.2 ≠ 0) ∧ (v.1 ≠ 0 ∨ v.2 ≠ 0) := by
  constructor <;> by_contra hh <;> push Not at hh <;> apply h <;> simp [det, hh.1, hh.2]

/-- **A ↔ B** for the theorem of the gnomon. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA Ap Bp Cp Dp Pp Gp Hp Ip Fp h1 h2 hd hP hG hG' hH hH' hI hI' hF hF'
    obtain ⟨q1, q2, q3, q4⟩ := core Ap Bp Cp Dp Pp Gp Hp Ip Fp h1 h2 hd hP hG hG' hH hH' hI hI' hF hF'
    obtain ⟨hu, hv⟩ := ne_of_det hd
    have hv' : ofP Dp 0 - ofP Ap 0 ≠ 0 ∨ ofP Dp 1 - ofP Ap 1 ≠ 0 := by
      simpa [ofP] using hv
    have hu' : ofP Bp 0 - ofP Ap 0 ≠ 0 ∨ ofP Bp 1 - ofP Ap 1 ≠ 0 := by
      simpa [ofP] using hu
    have key := hA (ofP Ap) (ofP Bp) (ofP Cp) (ofP Dp) (ofP Pp) (ofP Gp) (ofP Hp) (ofP Ip) (ofP Fp)
      ((indep_iff _ _ _).2 (by simpa using hd))
      (by
        rw [vsub_eq_sub, vsub_eq_sub]
        exact vec_eq _ _ _ _ (by simpa [ofP] using h1) (by simpa [ofP] using h2))
      ((seg_iff _ _ _).2 (by simpa using hP))
      ((par_iff _ _ _ _ hv').2 (by simpa using hG')) ((seg_iff _ _ _).2 (by simpa using hG))
      ((par_iff _ _ _ _ hv').2 (by simpa using hH')) ((seg_iff _ _ _).2 (by simpa using hH))
      ((par_iff _ _ _ _ hu').2 (by simpa using hI')) ((seg_iff _ _ _).2 (by simpa using hI))
      ((par_iff _ _ _ _ hu').2 (by simpa using hF')) ((seg_iff _ _ _).2 (by simpa using hF))
    rw [vol_eq _ _ _ _ (vec_eq _ _ _ _ (by simpa [ofP] using q1) (by simpa [ofP] using q2)),
      vol_eq _ _ _ _ (vec_eq _ _ _ _ (by simpa [ofP] using q3) (by simpa [ofP] using q4)),
      ENNReal.ofReal_eq_ofReal_iff (by unfold quadArea; positivity)
        (by unfold quadArea; positivity)] at key
    simpa using key
  · intro hB Ae Be Ce De Pe Ge He Ie Fe hind hpar hP hG hG' hH hH' hI hI' hF hF'
    have hd := (indep_iff _ _ _).1 hind
    obtain ⟨hu, hv⟩ := ne_of_det hd
    have hv' : De 0 - Ae 0 ≠ 0 ∨ De 1 - Ae 1 ≠ 0 := by simpa [toP] using hv
    have hu' : Be 0 - Ae 0 ≠ 0 ∨ Be 1 - Ae 1 ≠ 0 := by simpa [toP] using hu
    have hpar' := hpar
    rw [vsub_eq_sub, vsub_eq_sub] at hpar'
    have p0 := congrArg (fun v : E2 => v 0) hpar'
    have p1 := congrArg (fun v : E2 => v 1) hpar'
    simp at p0 p1
    have key := hB (toP Ae) (toP Be) (toP Ce) (toP De) (toP Pe) (toP Ge) (toP He) (toP Ie)
      (toP Fe) (by simpa [toP] using p0) (by simpa [toP] using p1) hd
      ((seg_iff _ _ _).1 hP)
      ((seg_iff _ _ _).1 hG') ((par_iff _ _ _ _ hv').1 hG)
      ((seg_iff _ _ _).1 hH') ((par_iff _ _ _ _ hv').1 hH)
      ((seg_iff _ _ _).1 hI') ((par_iff _ _ _ _ hu').1 hI)
      ((seg_iff _ _ _).1 hF') ((par_iff _ _ _ _ hu').1 hF)
    obtain ⟨q1, q2, q3, q4⟩ := core _ _ _ _ _ _ _ _ _ (by simpa [toP] using p0)
      (by simpa [toP] using p1) hd ((seg_iff _ _ _).1 hP)
      ((seg_iff _ _ _).1 hG') ((par_iff _ _ _ _ hv').1 hG)
      ((seg_iff _ _ _).1 hH') ((par_iff _ _ _ _ hv').1 hH)
      ((seg_iff _ _ _).1 hI') ((par_iff _ _ _ _ hu').1 hI)
      ((seg_iff _ _ _).1 hF') ((par_iff _ _ _ _ hu').1 hF)
    rw [vol_eq _ _ _ _ (vec_eq _ _ _ _ (by simpa [toP] using q1) (by simpa [toP] using q2)),
      vol_eq _ _ _ _ (vec_eq _ _ _ _ (by simpa [toP] using q3) (by simpa [toP] using q4)), key]

end TuriMath.Gnomon
