module

public import FiveThirds.Infinite
public import FiveThirds.Scale
public import FiveThirds.Slope

@[expose] public section

open scoped ENNReal
namespace Five

/-- Lower bound on the upper factor-complexity slope for any finite alphabet
with unbounded additive delay of the first repetition. -/
theorem delayed_lower_bound {α : Type} [Fintype α] {x : Nat → α}
    (h : Delayed x) : (5:ℝ≥0∞)/3 ≤ rho x :=
  (delayed_fiveThirds h).limsup

/-- Corollary 11.3 of Trevor Cappallo, First repetitions and two sharp
thresholds for factor complexity. Applies at every site. The third clause
allows arbitrary variable output lengths, including empty outputs. -/
theorem rule30_five_thirds {x : Int → Bool} {b : Int}
    (hb : x b = true) (hz : ∀ j < b, x j = false) (i : Int) :
    (5:ℝ≥0∞)/3 ≤ rho (Mask x i) ∧
    (5:ℝ≥0∞)/3 ≤ rho (Pair x i) ∧
    ∀ {α : Type} [Fintype α] (z : Nat → α) (cut w : Nat)
      (ψ : Block α w → List (Bool × Bool)),
      Decodes z (shiftWord (Mask x i) cut) w ψ → (5:ℝ≥0∞)/3 ≤ rho z := by
  refine ⟨(mask_fiveThirds hb hz i).limsup, (pair_fiveThirds hb hz i).limsup, ?_⟩
  intro α _ z cut w ψ dec
  exact (decode_fiveThirds dec ((maskDelay hb hz i).shift cut)).limsup

/-- The two observations at the origin for the single black cell seed. -/
theorem singleton_center :
    (5:ℝ≥0∞)/3 ≤ rho (Mask singleton 0) ∧ (5:ℝ≥0∞)/3 ≤ rho (Pair singleton 0) :=
  ⟨(singleton_fiveThirds 0).1.limsup, (singleton_fiveThirds 0).2.limsup⟩

#print axioms delayed_excess
#print axioms rule30_excess
#print axioms singleton_excess
#print axioms delayed_lower_bound
#print axioms rule30_five_thirds
#print axioms singleton_center
end Five
