import Mathlib

open Polynomial

/-- Source §1: `S_0 = {0}`, `S_{n+1} = S_n ∪ {p+1 : p ∈ S_n} ∪ {x p : p ∈ S_n}`. -/
def bkmReach {R : Type} [CommRing R] (x : R) : ℕ → Set R
  | 0 => {0}
  | n + 1 => bkmReach x n ∪ (fun p => p + 1) '' bkmReach x n ∪ (fun p => x * p) '' bkmReach x n

/-- Source §1: `g_0 = {0}`, `g_n = S_n \ S_{n-1}` for `n ≥ 1`. -/
def bkmGen {R : Type} [CommRing R] (x : R) : ℕ → Set R
  | 0 => {0}
  | n + 1 => bkmReach x (n + 1) \ bkmReach x n

/-- Source §1: `G_n = |g_n|`. -/
noncomputable def bkmG {R : Type} [CommRing R] (x : R) (n : ℕ) : ℕ := (bkmGen x n).ncard

/-- The quotient ring `ℤ[x]/(x^2-1)` (Proposition, §3). -/
abbrev SiblingRing : Type := AdjoinRoot (X ^ 2 - C (1 : ℤ) : ℤ[X])

def wishpool_target_prop : Prop :=
  let x : SiblingRing := AdjoinRoot.root _
  bkmG x 0 = 1 ∧
  (∀ n : ℕ, 1 ≤ n → bkmG x n = n) ∧
  (∀ n : ℕ, 3 ≤ n → (bkmG x n : ℤ) = 2 * bkmG x (n - 1) - bkmG x (n - 2)) ∧
  bkmG x 3 = 3
