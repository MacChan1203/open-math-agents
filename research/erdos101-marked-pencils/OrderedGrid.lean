import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

namespace ThirteenPointGrid

/-- Any affine transversal of a finite ordered square grid matches the coordinate
ranks in the same or reverse order, according to the sign of its slope. -/
theorem rank_matching {k : ℕ} {x y : Fin k → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {f : Fin k → Fin k} {m b : ℝ} (hm : m ≠ 0)
    (h : ∀ i, y (f i) = m * x i + b) : f = id ∨ f = Fin.rev := by
  rcases lt_or_gt_of_ne hm with hn | hp
  · right
    have hh : StrictMono (fun i => (f i).rev) := by
      intro i j hij
      apply Fin.rev_lt_rev.mpr
      apply hy.lt_iff_lt.mp
      rw [h, h]
      exact add_lt_add_left (mul_lt_mul_of_neg_left (hx hij) hn) _
    funext i
    exact Fin.rev_injective (by simpa using hh.apply_eq (x := i))
  · left
    apply StrictMono.eq_id
    intro i j hij
    apply hy.lt_iff_lt.mp
    rw [h, h]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hx hij) hp) _

/-- If both three-point monotone diagonals exist, each coordinate triple is
an arithmetic progression. The abscissas and ordinates may have different spacings. -/
theorem midpoint_forced {a b c u v w m l h k : ℝ} (hm : 0 < m)
    (ha : a < c) (h1 : u = m*a+h) (h2 : v = m*b+h) (h3 : w = m*c+h)
    (h4 : w = l*a+k) (h5 : v = l*b+k) (h6 : u = l*c+k) :
    2*b = a+c ∧ 2*v = u+w := by
  have hn : (m+l)*(c-a) = 0 := by nlinarith
  have hm' : m+l = 0 := (mul_eq_zero.mp hn).resolve_right (sub_ne_zero.mpr (ne_of_gt ha))
  have hz : m*(2*b-a-c) = 0 := by nlinarith [mul_eq_zero_of_left hm' a, mul_eq_zero_of_left hm' b]
  have hb : 2*b-a-c=0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hm)
  constructor
  · linarith
  · nlinarith [mul_eq_zero_of_right m hb]

end ThirteenPointGrid
#print axioms ThirteenPointGrid.rank_matching
#print axioms ThirteenPointGrid.midpoint_forced
