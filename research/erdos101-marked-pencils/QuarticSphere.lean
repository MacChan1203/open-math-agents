import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace QuarticGrid

private lemma dropQuartic (a b c e x y : ℝ) (hne : y ≠ x)
    (hx : x^4 + a*x^3 + b*x^2 + c*x + e = 0)
    (hy : y^4 + a*y^3 + b*y^2 + c*y + e = 0) :
    y^3 + (a+x)*y^2 + (b+x*(a+x))*y + (c+x*(b+x*(a+x))) = 0 := by
  apply (mul_eq_zero.mp (show (y-x) *
    (y^3 + (a+x)*y^2 + (b+x*(a+x))*y + (c+x*(b+x*(a+x)))) = 0 by
      linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr hne)

private lemma dropCubic (a b c x y : ℝ) (hne : y ≠ x)
    (hx : x^3 + a*x^2 + b*x + c = 0)
    (hy : y^3 + a*y^2 + b*y + c = 0) :
    y^2 + (a+x)*y + (b+x*(a+x)) = 0 := by
  apply (mul_eq_zero.mp (show (y-x) * (y^2 + (a+x)*y + (b+x*(a+x))) = 0 by
    linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr hne)

private lemma dropQuadratic (a b x y : ℝ) (hne : y ≠ x)
    (hx : x^2 + a*x+b = 0) (hy : y^2 + a*y+b = 0) :
    y + a + x = 0 := by
  apply (mul_eq_zero.mp (show (y-x)*(y+a+x) = 0 by
    linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr hne)

/-- Every quadruple of roots lies on the same integer sphere in
Hadamard coordinates when the original abscissae are integers. The coefficient
of the linear term and the constant term may vary with the secant line. -/
theorem quarticSphere (a b c e x y z w : ℝ)
    (hyx : y ≠ x) (hzx : z ≠ x) (hwx : w ≠ x)
    (hzy : z ≠ y) (hwy : w ≠ y) (hwz : w ≠ z)
    (hx : x^4 + a*x^3 + b*x^2 + c*x + e = 0)
    (hy : y^4 + a*y^3 + b*y^2 + c*y + e = 0)
    (hz : z^4 + a*z^3 + b*z^2 + c*z + e = 0)
    (hw : w^4 + a*w^3 + b*w^2 + c*w + e = 0) :
    x+y+z+w = -a ∧
    ((x+y-z-w)^2 + (x-y+z-w)^2 + (x-y-z+w)^2 = 3*a^2-8*b) ∧
    (y-z)^2 - (y-z)*(w-z) + (w-z)^2 = a^2-3*b-a*x-2*x^2 := by
  have cy := dropQuartic a b c e x y hyx hx hy
  have cz := dropQuartic a b c e x z hzx hx hz
  have cw := dropQuartic a b c e x w hwx hx hw
  have qz := dropCubic _ _ _ y z hzy cy cz
  have qw := dropCubic _ _ _ y w hwy cy cw
  have lw := dropQuadratic _ _ z w hwz qz qw
  have ha : a = -(x+y+z+w) := by linarith only [lw]
  subst a
  have hb : b = x*y+x*z+x*w+y*z+y*w+z*w := by linear_combination qz
  subst b
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem decode (x y z w : ℤ) :
    let s := x+y+z+w
    let u := x+y-z-w
    let v := x-y+z-w
    let t := x-y-z+w
    s+u+v+t = 4*x ∧ s+u-v-t = 4*y ∧ s-u+v-t = 4*z ∧ s-u-v+t = 4*w := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The triple is determined by its sum and its two Eisenstein coordinates. -/
theorem pencilDecode (y z w : ℤ) :
    let t := y+z+w
    let u := y-z
    let v := w-z
    t+2*u-v = 3*y ∧ t-u-v = 3*z ∧ t-u+2*v = 3*w := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- For integer coordinates in [0,M], the number of ordered companion
triples of the same sum and Eisenstein norm is bounded by an explicit finite
shell. The ordered companions of distinct four-point lines are disjoint. -/
theorem pencilShell (M t k : ℤ) (T : Finset (ℤ × ℤ × ℤ))
    (hbox : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ M ∧
      0 ≤ p.2.2 ∧ p.2.2 ≤ M)
    (hsum : ∀ p ∈ T, p.1 + p.2.1 + p.2.2 = t)
    (hnorm : ∀ p ∈ T, (p.1-p.2.1)^2 - (p.1-p.2.1)*(p.2.2-p.2.1) +
      (p.2.2-p.2.1)^2 = k) :
    T.card ≤ (((Finset.Icc (-M) M).product (Finset.Icc (-M) M)).filter
      (fun q : ℤ × ℤ => q.1^2-q.1*q.2+q.2^2=k)).card := by
  apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => (p.1-p.2.1,p.2.2-p.2.1))
  · intro p hp
    have ⟨h1,h2,h3,h4,h5,h6⟩ := hbox p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,
       Finset.mem_Icc.mpr ⟨?_,?_⟩⟩, hnorm p hp⟩ <;> dsimp <;> omega
  · rintro ⟨y,z,w⟩ hp ⟨j,l,m⟩ hq h
    have hs := hsum (y,z,w) hp
    have ht := hsum (j,l,m) hq
    obtain ⟨hu,hv⟩ := Prod.mk.inj h
    dsimp at hs ht hu hv
    have hy : y = j := by omega
    have hz : z = l := by omega
    have hw : w = m := by omega
    simp [hy,hz,hw]

/-- Rational lines through the origin with three other rational points on
the quartic graph X^4-X^2. For t >= 3 one has z < 0 < w < y. -/
theorem rationalPencilFamily (t X : ℚ) :
    let D := t^2+t+1
    let y := (t^2-1)/D
    let z := -t*(t+2)/D
    let w := (2*t+1)/D
    X^4-X^2-y*z*w*X = X*(X-y)*(X-z)*(X-w) := by
  dsimp
  generalize hD : t^2+t+1 = D
  have hDpos : D ≠ 0 := by rw [← hD]; nlinarith [sq_nonneg (2*t+1)]
  field_simp [hDpos]
  rw [← hD]
  ring

/-- The smaller positive companion decreases with t on [3,infinity).
Consequently distinct parameters there give distinct unordered triples. -/
theorem rationalPencilOrder (s t : ℚ) (hs : 3 ≤ s) (ht : s < t) :
    (2*t+1)/(t^2+t+1) < (2*s+1)/(s^2+s+1) := by
  have hd (v : ℚ) : 0 < v^2+v+1 := by nlinarith [sq_nonneg (2*v+1)]
  apply (div_lt_div_iff₀ (hd _) (hd _)).mpr
  have hpos : 0 < 2*s*t+s+t-1 := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ t by linarith)]
  nlinarith [mul_pos (sub_pos.mpr ht) hpos]

end QuarticGrid

#print axioms QuarticGrid.quarticSphere
#print axioms QuarticGrid.decode
#print axioms QuarticGrid.pencilDecode
#print axioms QuarticGrid.pencilShell
#print axioms QuarticGrid.rationalPencilFamily
#print axioms QuarticGrid.rationalPencilOrder
