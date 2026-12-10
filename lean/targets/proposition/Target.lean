import Mathlib

/-- The unnormalized reduced-state eigenvalues in Appendix D, Eq. (D2). -/
noncomputable def photonPairWeight (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam ^ n * ((n + k).choose k : ℝ) ^ 2

noncomputable def photonPairNormalization (k : ℕ) (lam : ℝ) : ℝ :=
  ∑' n : ℕ, photonPairWeight k lam n

/-- The spectrum after adding k photons to each mode of the TMSV. -/
noncomputable def photonPairSpectrum (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  photonPairWeight k lam n / photonPairNormalization k lam

/-- Section I's majorization relation, with the matrix acting on p to produce q. -/
def photonPairMajorizes (p q : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
  (∀ n : ℕ, 0 ≤ q n) ∧ HasSum q 1 ∧
  ∃ D : ℕ → ℕ → ℝ,
    (∀ i j : ℕ, 0 ≤ D i j) ∧
    (∀ j : ℕ, HasSum (fun i : ℕ => D i j) 1) ∧
    (∀ i : ℕ, ∃ r : ℝ, HasSum (fun j : ℕ => D i j) r ∧ r ≤ 1) ∧
    (∀ i : ℕ, HasSum (fun j : ℕ => D i j * p j) (q i))

/-- The proposed adjacent majorization chain in Section V. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (lam : ℝ), 0 ≤ lam → lam < 1 →
    photonPairMajorizes (photonPairSpectrum k lam) (photonPairSpectrum (k + 1) lam)
