import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R2

-- Reduction Erdos1082.erdos_1082.parts.i.R2.H2.R1 of step Erdos1082.erdos_1082.parts.i.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos1082_erdos_1082_parts_i_R2_H2_R1

/-- Mixed three by three minors with two fixed rows and columns.
This linear algebra statement has no distance or cardinality assumptions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, G i j = G j i) → G.rank ≤ 2 →
    ∀ a b i j,
      (G a a * G b b - G a b ^ 2) * G i j =
        G b b * G a i * G a j + G a a * G b i * G b j -
        G a b * (G a i * G b j + G b i * G a j)

/-- A finite compatibility problem. Fix a triangle with squared sides u,v,w.
Each vertex is labelled by its three squared distances to the triangle.
Two labels determine their edge colour, so there are at most (d+1)^3
candidate labels and no free edge variables. Exclude a selection of size
2d+2 passing the pair and triple tests. -/
def H2 : Prop :=
  ∀ (d : ℕ) (S : Finset ℝ), S.card ≤ d → (∀ t ∈ S, IsAlgebraic ℚ t) →
    ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
    ∀ x y z : Fin (2*d+2) → ℝ,
    (∀ i, x i = 0 ∨ x i ∈ S) →
    (∀ i, y i = 0 ∨ y i ∈ S) →
    (∀ i, z i = 0 ∨ z i ∈ S) →
    let c := u + v - w
    let Δ := 4*u*v - c^2
    let p := fun i => u + x i - y i
    let q := fun i => v + x i - z i
    let E := fun i j => x i + x j -
      (2*v*p i*p j + 2*u*q i*q j - c*(p i*q j + q i*p j)) / Δ
    0 < Δ → (∀ i, E i i = 0) →
    (∀ i j, i ≠ j → E i j ∈ S ∧ 0 < E i j) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      0 < 4 * E i j * E i k - (E i j + E i k - E j k)^2) → False

theorem main : H1 → H2 → OMA.R_Erdos1082_erdos_1082_parts_i_R2.H2 := by
  intro minor exclude d S hS alg D diag symm edge tri
  by_contra hn
  have hr := le_of_not_gt hn
  have hd : 0 < d := by
    have he := edge 0 (⟨1, by omega⟩) (by
      intro h
      have := congrArg Fin.val h
      exact Nat.zero_ne_one this)
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, he.1⟩) hS
  let a : Fin (2*d+2) := ⟨1, by omega⟩
  let b : Fin (2*d+2) := ⟨2, by omega⟩
  have ha : (0 : Fin (2*d+2)) ≠ a := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hb : (0 : Fin (2*d+2)) ≠ b := by
    intro h
    have h' : (0 : ℕ) = 2 := congrArg Fin.val h
    omega
  have hab : a ≠ b := by
    intro h
    have h' : (1 : ℕ) = 2 := congrArg Fin.val h
    omega
  have labels (k i) : D k i = 0 ∨ D k i ∈ S := by
    by_cases h : k = i
    · subst i
      exact Or.inl (diag k)
    · exact Or.inr (edge k i h).1
  have pos := tri 0 a b ha hab hb
  have h := exclude d S hS alg (D 0 a) (edge 0 a ha).1 (D 0 b) (edge 0 b hb).1
    (D a b) (edge a b hab).1 (D 0) (D a) (D b) (labels 0) (labels a) (labels b) pos
  let G := Matrix.of fun i j => D 0 i + D 0 j - D i j
  have gs (i j) : G i j = G j i := by
    simp only [G, Matrix.of_apply]
    rw [symm i j, add_comm (D 0 i)]
  have recov (i j : Fin (2*d+2)) : D 0 i + D 0 j -
      (2*D 0 b*(D 0 a + D 0 i - D a i)*(D 0 a + D 0 j - D a j) +
       2*D 0 a*(D 0 b + D 0 i - D b i)*(D 0 b + D 0 j - D b j) -
       (D 0 a + D 0 b - D a b)*((D 0 a + D 0 i - D a i)*(D 0 b + D 0 j - D b j) +
       (D 0 b + D 0 i - D b i)*(D 0 a + D 0 j - D a j))) /
       (4*D 0 a*D 0 b - (D 0 a + D 0 b - D a b)^2) = D i j := by
    have m := minor _ G gs hr a b i j
    simp only [G, Matrix.of_apply, diag a, diag b, sub_zero] at m
    have swap (r s t : ℝ) : r - s = t ↔ s = r - t := by constructor <;> intro eq <;> linarith
    rw [swap, div_eq_iff pos.ne']
    linear_combination -m
  simp only [recov] at h
  exact h diag edge tri

end OMA.R_Erdos1082_erdos_1082_parts_i_R2_H2_R1
