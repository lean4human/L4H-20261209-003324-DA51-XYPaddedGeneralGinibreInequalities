import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Finset

abbrev AbdesselamXYPGG.Angle := AddCircle (2 * Real.pi)

/-- The free O(2) probability measure on p sites (arXiv:2207.07603v2, p. 2).
The rotation-invariant probability measure on S¹ is the image of normalized Haar measure
on angles under θ ↦ (cos θ, sin θ); configurations use that angle parametrization. -/
noncomputable def AbdesselamXYPGG.freeMeasure (p : ℕ) : Measure (Fin p → AbdesselamXYPGG.Angle) :=
  Measure.pi (fun _ => (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ : Measure AbdesselamXYPGG.Angle))

/-- The unit spin θ ↦ (cos θ, sin θ) in the angle convention of the O(2) model. -/
noncomputable def AbdesselamXYPGG.spin (θ : AbdesselamXYPGG.Angle) : Fin 2 → ℝ := ![Real.Angle.cos θ, Real.Angle.sin θ]

/-- The basic observable σ_i · σ_j for an unordered pair represented by i < j (p. 2). -/
noncomputable def AbdesselamXYPGG.observable {p : ℕ} (x : Fin p → AbdesselamXYPGG.Angle)
    (e : {e : Fin p × Fin p // e.1 < e.2}) : ℝ :=
  dotProduct (AbdesselamXYPGG.spin (x e.1.1)) (AbdesselamXYPGG.spin (x e.1.2))

/-- The monomial O(x)^u = ∏_e O_e(x)^(u_e) (p. 2). -/
noncomputable def AbdesselamXYPGG.monomial {p : ℕ} (u : {e : Fin p × Fin p // e.1 < e.2} → ℕ)
    (x : Fin p → AbdesselamXYPGG.Angle) : ℝ :=
  ∏ e, AbdesselamXYPGG.observable x e ^ u e

/-- The O(N) parity homomorphism: each pair has one parity bit at each endpoint (p. 5). -/
def AbdesselamXYPGG.parity (p : ℕ) : ({e : Fin p × Fin p // e.1 < e.2} → ℤ) →+ (Fin p → ZMod 2) where
  toFun a i := ∑ e : {e : Fin p × Fin p // e.1 < e.2}, ((if e.1.1 = i then (a e : ZMod 2) else 0) +
    (if e.1.2 = i then (a e : ZMod 2) else 0))
  map_zero' := by ext i; simp
  map_add' a b := by
    ext i
    simp only [Pi.add_apply, Int.cast_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs <;> ring

/-- The duplicated padded general Ginibre functional with even padding u (p. 6). -/
noncomputable def AbdesselamXYPGG.pgg {p m : ℕ} (V : Fin m → {e : Fin p × Fin p // e.1 < e.2} → ℕ)
    (ε : Fin m → ℝ)
    (u : {e : Fin p × Fin p // e.1 < e.2} → ℕ) : ℝ :=
  ∫ xy : (Fin p → AbdesselamXYPGG.Angle) × (Fin p → AbdesselamXYPGG.Angle),
    AbdesselamXYPGG.monomial u xy.1 * AbdesselamXYPGG.monomial u xy.2 *
      (∏ i, (AbdesselamXYPGG.monomial (V i) xy.1 + ε i * AbdesselamXYPGG.monomial (V i) xy.2))
    ∂(AbdesselamXYPGG.freeMeasure p).prod (AbdesselamXYPGG.freeMeasure p)

/-- Abdesselam, arXiv:2207.07603v2, §4 Problem 2. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, 0 < p → ∀ (m : ℕ) (V : Fin m → {e : Fin p × Fin p // e.1 < e.2} → ℕ)
    (ε : Fin m → ℝ) (u : {e : Fin p × Fin p // e.1 < e.2} → ℕ),
    (∀ i, ε i = -1 ∨ ε i = 1) →
    AbdesselamXYPGG.parity p (fun e => (u e : ℤ)) = 0 → 0 ≤ AbdesselamXYPGG.pgg V ε u
