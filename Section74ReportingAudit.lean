module

public import GridSeedBatchAudit
public import Section74RowsAudit

namespace BaselineAudit

open scoped ENat

@[expose] public def roundReportSeeds {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (tag : RoundRowFamily) (center : V) : Set V :=
  match tag with
  | .previousFull => {center}
  | .typed t => {v | (v = center ∨ G.Adj center v) ∧ kind v + 1 = t}
  | .cumulative t => {v | (v = center ∨ G.Adj center v) ∧ kind v < t}

public theorem roundBallRow_eq_seedReach {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (r : ℤ) (tag : RoundRowFamily) (center : V) :
    roundBallRow G kind r tag center = {v | 0 < r ∧
      reachedBySeeds G (roundReportSeeds G kind tag center) (r - 1).toNat v} := by
  ext v
  cases tag with
  | previousFull =>
    have guard : 0 ≤ r - 1 ↔ 0 < r := by omega
    change (0 ≤ r - 1 ∧ G.edist center v ≤ (↑(r - 1).toNat : ℕ∞)) ↔
      (0 < r ∧ ∃ s ∈ ({center} : Set V), G.edist s v ≤ (↑(r - 1).toNat : ℕ∞))
    rw [guard]
    simp
  | typed t =>
    simp only [roundBallRow, signedTypedBall, Set.mem_ofPred_eq, hasTypedFirstTick_iff_seed_distance,
      roundReportSeeds, reachedBySeeds]
    constructor
    · rintro ⟨h, w, kindOk, edge, reach⟩
      exact ⟨h, w, ⟨edge, kindOk⟩, reach⟩
    · rintro ⟨h, w, ⟨edge, kindOk⟩, reach⟩
      exact ⟨h, w, kindOk, edge, reach⟩
  | cumulative t =>
    simp only [roundBallRow, signedTypedBall, Set.mem_ofPred_eq, hasTypedFirstTick_iff_seed_distance,
      roundReportSeeds, reachedBySeeds]
    constructor
    · rintro ⟨h, w, kindOk, edge, reach⟩
      exact ⟨h, w, ⟨edge, kindOk⟩, reach⟩
    · rintro ⟨h, w, ⟨edge, kindOk⟩, reach⟩
      exact ⟨h, w, kindOk, edge, reach⟩

public theorem reachedBySeeds_iff_seedLayer {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {k : ℕ} {v : V} : reachedBySeeds G seeds k v ↔ ∃ i ≤ k, seedLayer G seeds i v := by
  classical
  constructor
  · intro h
    have existsLayer : ∃ i, reachedBySeeds G seeds i v := ⟨k, h⟩
    refine ⟨Nat.find existsLayer, Nat.find_min' existsLayer h, Nat.find_spec existsLayer, ?_⟩
    exact fun j hj ↦ Nat.find_min existsLayer hj
  · rintro ⟨i, le, ⟨⟨s, hs, dist⟩, _⟩⟩
    exact ⟨s, hs, dist.trans (by exact_mod_cast le)⟩

public theorem roundBallRow_mem_iff_seedLayer {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (r : ℤ) (tag : RoundRowFamily) (center v : V) :
    v ∈ roundBallRow G kind r tag center ↔ 0 < r ∧
      ∃ i ≤ (r - 1).toNat, seedLayer G (roundReportSeeds G kind tag center) i v := by
  rw [roundBallRow_eq_seedReach, Set.mem_ofPred_eq, reachedBySeeds_iff_seedLayer]

#print axioms roundBallRow_eq_seedReach
#print axioms reachedBySeeds_iff_seedLayer
#print axioms roundBallRow_mem_iff_seedLayer

end BaselineAudit
