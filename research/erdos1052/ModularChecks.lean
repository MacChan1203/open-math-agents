import Init

/-! Standalone arithmetic checks for the modular roots and successor chains at levels 42, 43 and 45. Run with Lean 4.33.1. The unitary-perfect-number argument and primality certificates are in Dyadic257Extension.lean. -/

namespace DyadicEvidence

def residue (m : Nat) : Nat → Nat
  | 0 => 257 % m
  | k + 1 => let a := residue m k; a * a % m

theorem root_and_chain_checks :
    residue 79164837199873 42 + 1 = 79164837199873 ∧
    residue 474989023199233 43 + 1 = 474989023199233 ∧
    residue 342625415401046017 45 + 1 = 342625415401046017 ∧
    (79164837199873 + 1) % 39582418599937 = 0 ∧
    (39582418599937 + 1) % 163 = 0 ∧ (163+1) % 41 = 0 ∧
    (39582418599937 + 1) % 121418461963 = 0 ∧ (121418461963 + 1) % 29 = 0 ∧
    (474989023199233 + 1) % 101 = 0 ∧ (474989023199233 + 1) % 317 = 0 ∧
    (342625415401046017 + 1) % 235541 = 0 ∧
    (342625415401046017 + 1) % 11923211009 = 0 ∧
    41 % 3 = 2 ∧ 29 % 3 = 2 ∧ 101 % 3 = 2 ∧ 317 % 3 = 2 ∧
    235541 % 3 = 2 ∧ 11923211009 % 3 = 2 := by decide

#print axioms root_and_chain_checks

end DyadicEvidence
