import Mathlib

noncomputable def unitDistancePairs {d : ℕ} (points : Finset (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact ((points.powersetCard 2).filter fun pair =>
    ∃ x ∈ pair, ∃ y ∈ pair, dist x y = 1).card

noncomputable def maxUnitDistances (d n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin d)),
    points.card = n ∧ unitDistancePairs points = k}

def leadingCoefficient (d : ℕ) : ℝ :=
  (((d / 2 : ℕ) : ℝ) - 1) / (2 * ((d / 2 : ℕ) : ℝ))

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    Filter.Tendsto (fun n : ℕ => (maxUnitDistances d n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (leadingCoefficient d))
