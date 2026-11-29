import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MarkedPencilDesign

variable {K : Type*} [Field K] [CharP K 2]

private theorem cube_sum_identity (i j : K) :
    (i+j)^3 = i^3+j^3+i*j*(i+j) := by
  have hthree : (3 : K) = 1 := by
    calc
      (3:K) = 2+1 := by ring
      _ = 1 := by rw [CharTwo.two_eq_zero, zero_add]
  calc
    (i+j)^3 = i^3+j^3+3*(i*j*(i+j)) := by ring
    _ = _ := by rw [hthree, one_mul]

/-- The labels of a block recover its two marked indices up to swapping. -/
theorem recover_pair {i j k l : K} (hij : i ≠ j) (hs : i+j = k+l)
    (ht : i^3+j^3 = k^3+l^3) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hne : i+j ≠ 0 := fun h => hij (CharTwo.add_eq_zero.mp h)
  have hp : i*j = k*l := by
    apply mul_right_cancel₀ hne
    have h := congrArg (fun z : K => z^3) hs
    change (i+j)^3 = (k+l)^3 at h
    rw [cube_sum_identity, cube_sum_identity, ← ht, ← hs] at h
    exact add_left_cancel h
  have hzero : (i-k)*(i-l) = 0 := by
    calc
      (i-k)*(i-l) = i^2 - i*(k+l) + k*l := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp hzero with hk | hl
  · have hik := sub_eq_zero.mp hk
    subst k
    exact Or.inl ⟨rfl, add_left_cancel hs⟩
  · have hil := sub_eq_zero.mp hl
    subst l
    rw [add_comm k i] at hs
    exact Or.inr ⟨rfl, add_left_cancel hs⟩

inductive Point (K : Type*) where
  | marked : K → Point K
  | sumLabel : K → Point K
  | cubeLabel : K → Point K

def onBlock (i j : K) : Point K → Prop
  | .marked a => a = i ∨ a = j
  | .sumLabel a => a = i+j
  | .cubeLabel a => a = i^3+j^3

omit [CharP K 2] in
private theorem marked_sum {i j k l m : K} (hm : m=i ∨ m=j)
    (hm' : m=k ∨ m=l) (h : i+j=k+l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  rcases hm with hi | hj <;> rcases hm' with hk | hl
  · left; exact ⟨hi.symm.trans hk, by linear_combination h - hk + hi⟩
  · right; exact ⟨hi.symm.trans hl, by linear_combination h - hl + hi⟩
  · right; exact ⟨by linear_combination h - hk + hj, hj.symm.trans hk⟩
  · left; exact ⟨by linear_combination h - hl + hj, hj.symm.trans hl⟩

omit [CharP K 2] in
private theorem marked_cube {i j k l m : K} (hc : Function.Injective (fun a : K => a^3))
    (hm : m=i ∨ m=j) (hm' : m=k ∨ m=l) (h : i^3+j^3=k^3+l^3) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have hpow (a b : K) (hab : a=b) : a^3 = b^3 := congrArg (fun z : K => z^3) hab
  rcases marked_sum (hm.imp (hpow _ _) (hpow _ _)) (hm'.imp (hpow _ _) (hpow _ _)) h
    with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Or.inl ⟨hc hi, hc hj⟩
  · exact Or.inr ⟨hc hi, hc hj⟩

/-- Two different points cannot be shared by different four-point blocks. -/
theorem common_pair {i j k l : K} (hij : i ≠ j)
    (hc : Function.Injective (fun a : K => a^3))
    {a b : Point K} (hab : a ≠ b)
    (ha : onBlock i j a) (ha' : onBlock k l a)
    (hb : onBlock i j b) (hb' : onBlock k l b) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  cases a <;> cases b <;> simp only [onBlock] at *
  case marked.marked m n =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases ha' with h | h <;> rcases hb' with g | g <;> first
      | exact Or.inl ⟨h,g⟩
      | exact Or.inl ⟨g,h⟩
      | exact Or.inr ⟨h,g⟩
      | exact Or.inr ⟨g,h⟩
      | exact False.elim (hab rfl)
      | exact False.elim (hab (congrArg Point.marked (h.trans g.symm)))
  case marked.sumLabel => exact marked_sum ha ha' (hb.symm.trans hb')
  case marked.cubeLabel => exact marked_cube hc ha ha' (hb.symm.trans hb')
  case sumLabel.marked => exact marked_sum hb hb' (ha.symm.trans ha')
  case sumLabel.sumLabel => exact False.elim (hab (congrArg Point.sumLabel (ha.trans hb.symm)))
  case sumLabel.cubeLabel => exact recover_pair hij (ha.symm.trans ha') (hb.symm.trans hb')
  case cubeLabel.marked => exact marked_cube hc hb hb' (ha.symm.trans ha')
  case cubeLabel.sumLabel => exact recover_pair hij (hb.symm.trans hb') (ha.symm.trans ha')
  case cubeLabel.cubeLabel => exact False.elim (hab (congrArg Point.cubeLabel (ha.trans hb.symm)))

end MarkedPencilDesign
