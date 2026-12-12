import Mathlib

open scoped BigOperators Matrix ComplexOrder
open Finset

/-- The first `L+1` modes, shared by the input and output sectors. -/
private abbrev EvninMode (L : ℕ) := Fin (L + 1)

/-- Occupations of fixed particle number and momentum within the ambient mode list. -/
private def EvninSector (L N M : ℕ) :=
  {η : EvninMode L → ℕ // (∑ a, η a) = N ∧ (∑ a, a.val * η a) = M}

noncomputable instance evninSectorFintype (L N M : ℕ) : Fintype (EvninSector L N M) :=
  Fintype.ofInjective
    (fun (η : EvninSector L N M) a => (⟨η.val a, by
      have h : η.val a ≤ ∑ b, η.val b :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      rw [η.property.1] at h
      omega⟩ : Fin (N + 1)))
    (fun _ _ h => Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a)))

noncomputable instance evninSectorDecidableEq (L N M : ℕ) : DecidableEq (EvninSector L N M) := Classical.decEq _

private def evninIncrement {L : ℕ} (i j a : EvninMode L) : ℕ :=
  (if a = i then 1 else 0) + if a = j then 1 else 0

private theorem evninSumIncrement {L : ℕ} (i j : EvninMode L) :
    (∑ a, evninIncrement i j a) = 2 := by
  simp [evninIncrement, sum_add_distrib]

private theorem evninMomentumIncrement {L : ℕ} (i j : EvninMode L) :
    (∑ a, a.val * evninIncrement i j a) = i.val + j.val := by
  simp [evninIncrement, mul_add, sum_add_distrib, mul_ite]

/-- Number of ordered removals from two modes, with the correction for equal modes. -/
private noncomputable def evninPairCount {ι : Type*} [DecidableEq ι] (η : ι → ℕ) (i j : ι) : ℝ :=
  (η i : ℝ) * (η j - if i = j then (1 : ℝ) else 0)

private def evninRaise {L N M : ℕ} (hN : 2 ≤ N) (i j : EvninMode L)
    (hM : i.val + j.val ≤ M) (ζ : EvninSector L (N - 2) (M - (i.val + j.val))) :
    EvninSector L N M :=
  ⟨fun a => ζ.val a + evninIncrement i j a, by
    constructor
    · simp only [sum_add_distrib, ζ.property.1, evninSumIncrement]
      omega
    · simp only [mul_add, sum_add_distrib, ζ.property.2, evninMomentumIncrement]
      omega⟩

/-- Matrix of the ordered pair annihilator on the normalized occupation basis. -/
private noncomputable def evninPairAnnihilator {L N M : ℕ} (hN : 2 ≤ N) (i j : EvninMode L)
    (hM : i.val + j.val ≤ M) :
    Matrix (EvninSector L (N - 2) (M - (i.val + j.val))) (EvninSector L N M) ℂ :=
  fun ζ η => if evninRaise hN i j hM ζ = η then (Real.sqrt (evninPairCount η.val i j) : ℂ) else 0

private noncomputable def evninPairWeight (A : ℕ → ℝ) (i j : ℕ) : ℝ := Real.sqrt (A i * A j)

private def evninLeftMode {M : ℕ} (j : EvninMode M) (k : Fin (j.val + 1)) : EvninMode M :=
  ⟨k.val, by omega⟩

private def evninRightMode {M : ℕ} (j : EvninMode M) (k : Fin (j.val + 1)) : EvninMode M :=
  ⟨j.val - k.val, by omega⟩

private theorem evninModeSum {M : ℕ} (j : EvninMode M) (k : Fin (j.val + 1)) :
    (evninLeftMode j k).val + (evninRightMode j k).val = j.val := by
  change k.val + (j.val - k.val) = j.val
  omega

private noncomputable def evninPairAt {N M : ℕ} (hN : 2 ≤ N) (i l : EvninMode M)
    (j : ℕ) (hj : j ≤ M) (h : i.val + l.val = j) :
    Matrix (EvninSector M (N - 2) (M - j)) (EvninSector M N M) ℂ :=
  h ▸ evninPairAnnihilator hN i l (h.symm ▸ hj)

private noncomputable def evninBlockPair {N M : ℕ} (hN : 2 ≤ N) (j : EvninMode M) (k : Fin (j.val + 1)) :
    Matrix (EvninSector M (N - 2) (M - j.val)) (EvninSector M N M) ℂ :=
  evninPairAt hN (evninLeftMode j k) (evninRightMode j k) j.val (Nat.le_of_lt_succ j.isLt) (evninModeSum j k)

private noncomputable def evninBlockWeight {M : ℕ} (A : ℕ → ℝ) (j : EvninMode M) (k : Fin (j.val + 1)) : ℝ :=
  evninPairWeight A (evninLeftMode j k).val (evninRightMode j k).val

/-- The ordered four-operator sum with mode weights `A` and block coefficients `c`. -/
private noncomputable def evninWeightedHamiltonian (A c : ℕ → ℝ) (N M : ℕ) : Matrix (EvninSector M N M) (EvninSector M N M) ℂ :=
  if hN : 2 ≤ N then
    ∑ j : EvninMode M, (c j.val / 2) • ∑ k, ∑ l,
      (evninBlockWeight A j k * evninBlockWeight A j l) • ((evninBlockPair hN j k)ᴴ * evninBlockPair hN j l)
  else 0

/-- Evnin's real Raney coefficients from Eq. (31). -/
private noncomputable def evninRaney (σ r : ℝ) (j : ℕ) : ℝ :=
  r * Real.Gamma (σ * j + r) /
    (Real.Gamma ((σ - 1) * j + r + 1) * Real.Gamma ((j : ℝ) + 1))

/-- The prefactor of the squared block in Evnin's Eq. (32). -/
private noncomputable def evninBlockCoefficient (σ : ℝ) (j : ℕ) : ℝ :=
  (1 + j * (σ - 1) / 2) / evninRaney σ 1 j

/-- Evnin's normally ordered Hamiltonian (Eqs. (19), (30)–(32)). -/
private noncomputable def evninHamiltonian (σ : ℝ) (N M : ℕ) : Matrix (EvninSector M N M) (EvninSector M N M) ℂ :=
  evninWeightedHamiltonian (evninRaney σ 1) (evninBlockCoefficient σ) N M

/-- The claimed top eigenvalue, with real subtraction even for the vacuum. -/
private noncomputable def evninEnergy (σ : ℝ) (N M : ℕ) : ℝ := ((N : ℝ) - 1) * (N + 2 * σ * M) / 2

-- IsGreatest requires spectral membership and an upper bound.
def wishpool_target_prop : Prop :=
  ∀ (σ : ℝ), 1 ≤ σ → ∀ (N M : ℕ), ∀ [Nonempty (EvninSector M N M)],
    IsGreatest (spectrum ℝ (evninHamiltonian σ N M)) (evninEnergy σ N M)
