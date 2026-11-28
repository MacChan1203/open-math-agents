import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3

namespace OMA.CycleBound

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Fits (s t : Row) : Prop := s.a ≤ t.a ∧ s.b ≤ t.b ∧ s.c ≤ t.c ∧ s.d ≤ t.d ∧ s.e ≤ t.e

def guard (a lo hi : Row) : Bool :=
  decide (a.a * a.b + min (hi.a + hi.b + hi.d) (hi.c + hi.e) ≤ 25 + lo.a * lo.b) || (decide (a.b * a.c + min (hi.b + hi.c + hi.e) (hi.d + hi.a) ≤ 25 + lo.b * lo.c) || (decide (a.c * a.d + min (hi.c + hi.d + hi.a) (hi.e + hi.b) ≤ 25 + lo.c * lo.d) || (decide (a.d * a.e + min (hi.d + hi.e + hi.b) (hi.a + hi.c) ≤ 25 + lo.d * lo.e) || (decide (a.e * a.a + min (hi.e + hi.a + hi.c) (hi.b + hi.d) ≤ 25 + lo.e * lo.a)))))

theorem within {a b c d e f g h i j k l : Nat}
    (hc : c ≤ h) (hd : d ≤ i) (he : e ≤ j) (hf : f ≤ k) (hg : g ≤ l)
    {u v : Nat} (hu : u ≤ c) (hv : v ≤ d)
    (hw : a*b + min (h+i+k) (j+l) ≤ 25 + u*v) :
    a*b + min (c+d+f) (e+g) ≤ 25 + c*d :=
  Nat.le_trans (Nat.add_le_add_left (min_le_min
    (Nat.add_le_add (Nat.add_le_add hc hd) hf) (Nat.add_le_add he hg)) _)
    (Nat.le_trans hw (Nat.add_le_add_left (Nat.mul_le_mul hu hv) _))

theorem guard_sound {a lo t hi : Row} (L : Fits lo t) (H : Fits t hi)
    (h : guard a lo hi = true) : guard a t t = true := by
  obtain ⟨La,Lb,Lc,Ld,Le⟩ := L
  obtain ⟨Ha,Hb,Hc,Hd,He⟩ := H
  simp only [guard, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h | h | h | h
  · exact Or.inl (within Ha Hb Hc Hd He La Lb h)
  · exact Or.inr (Or.inl (within Hb Hc Hd He Ha Lb Lc h))
  · exact Or.inr (Or.inr (Or.inl (within Hc Hd He Ha Hb Lc Ld h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (within Hd He Ha Hb Hc Ld Le h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (within He Ha Hb Hc Hd Le La h))))

def every (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && every f n

theorem every_sound (f : Nat → Bool) {n k : Nat}
    (h : every f n = true) (hk : k ≤ n) : f k = true := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact h
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    obtain ⟨hn, hr⟩ := h
    by_cases he : k = n+1
    · simpa [he] using hn
    · exact ih hr (by omega)

def test5 (a : Row) (A B C D E : Nat) : Bool :=
  guard a ⟨A, B, C, D, E⟩ ⟨A, B, C, D, E⟩

theorem sound5 {a t : Row} (ht : Fits t a) (h : test5 a t.a t.b t.c t.d t.e = true) : guard a t t = true := by
  exact h

def test4 (a : Row) (A B C D : Nat) : Bool :=
  guard a ⟨A, B, C, D, 0⟩ ⟨A, B, C, D, a.e⟩ || every (test5 a A B C D) a.e

theorem sound4 {a t : Row} (ht : Fits t a) (h : test4 a t.a t.b t.c t.d = true) : guard a t t = true := by
  simp only [test4, Bool.or_eq_true] at h
  rcases h with h | h
  · apply guard_sound (t := t) (h := h)
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ht.2.2.2.2⟩
  · exact sound5 ht (every_sound _ h ht.2.2.2.2)

def test3 (a : Row) (A B C : Nat) : Bool :=
  guard a ⟨A, B, C, 0, 0⟩ ⟨A, B, C, a.d, a.e⟩ || every (test4 a A B C) a.d

theorem sound3 {a t : Row} (ht : Fits t a) (h : test3 a t.a t.b t.c = true) : guard a t t = true := by
  simp only [test3, Bool.or_eq_true] at h
  rcases h with h | h
  · apply guard_sound (t := t) (h := h)
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ht.2.2.2.1, ht.2.2.2.2⟩
  · exact sound4 ht (every_sound _ h ht.2.2.2.1)

def test2 (a : Row) (A B : Nat) : Bool :=
  guard a ⟨A, B, 0, 0, 0⟩ ⟨A, B, a.c, a.d, a.e⟩ || every (test3 a A B) a.c

theorem sound2 {a t : Row} (ht : Fits t a) (h : test2 a t.a t.b = true) : guard a t t = true := by
  simp only [test2, Bool.or_eq_true] at h
  rcases h with h | h
  · apply guard_sound (t := t) (h := h)
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  · exact sound3 ht (every_sound _ h ht.2.2.1)

def test1 (a : Row) (A : Nat) : Bool :=
  guard a ⟨A, 0, 0, 0, 0⟩ ⟨A, a.b, a.c, a.d, a.e⟩ || every (test2 a A) a.b

theorem sound1 {a t : Row} (ht : Fits t a) (h : test1 a t.a = true) : guard a t t = true := by
  simp only [test1, Bool.or_eq_true] at h
  rcases h with h | h
  · apply guard_sound (t := t) (h := h)
    · exact ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨Nat.le_refl _, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  · exact sound2 ht (every_sound _ h ht.2.1)

def test0 (a : Row)  : Bool :=
  guard a ⟨0, 0, 0, 0, 0⟩ ⟨a.a, a.b, a.c, a.d, a.e⟩ || every (test1 a ) a.a

theorem sound0 {a t : Row} (ht : Fits t a) (h : test0 a  = true) : guard a t t = true := by
  simp only [test0, Bool.or_eq_true] at h
  rcases h with h | h
  · apply guard_sound (t := t) (h := h)
    · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  · exact sound1 ht (every_sound _ h ht.1)

def covers (a : Nat) : Bool :=
  every (fun b => every (fun c => every (fun d =>
    test0 ⟨a,b,c,d,24-a-b-c-d⟩) (24-a-b-c)) (24-a-b)) (24-a)

set_option maxHeartbeats 0 in
theorem all_rows : every covers 24 = true := by decide +kernel

end OMA.CycleBound

open OMA.CycleBound

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3.H1 := by
  intro a t hs ht
  have hs' : a 0 + a 1 + a 2 + a 3 + a 4 = 24 := by
    simpa only [Fin.sum_univ_five, Nat.add_assoc] using hs
  have h0 := every_sound _ all_rows (show a 0 ≤ 24 by omega)
  have h1 := every_sound _ h0 (show a 1 ≤ 24-a 0 by omega)
  have h2 := every_sound _ h1 (show a 2 ≤ 24-a 0-a 1 by omega)
  have h3 := every_sound _ h2 (show a 3 ≤ 24-a 0-a 1-a 2 by omega)
  change test0 ⟨a 0,a 1,a 2,a 3,24-a 0-a 1-a 2-a 3⟩ = true at h3
  rw [show 24-a 0-a 1-a 2-a 3 = a 4 by omega] at h3
  have h := sound0 (t := ⟨t 0,t 1,t 2,t 3,t 4⟩) ⟨ht 0, ht 1, ht 2, ht 3, ht 4⟩ h3
  simp only [OMA.CycleBound.guard, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
