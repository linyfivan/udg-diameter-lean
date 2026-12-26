module

public import Section74GrowRestrictAudit

namespace BaselineAudit

@[expose] public def windowRounds (E Δ : ℕ) : ℕ := E + Δ - (E - 4 * Δ)

public theorem clampedStart_eq_natSub (E Δ : ℕ) :
    max ((E : ℤ) - 4 * Δ) 0 = ((E - 4 * Δ : ℕ) : ℤ) := by
  omega

public theorem windowRounds_spec (E Δ : ℕ) :
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    0 ≤ r0 ∧ r0 ≤ (E : ℤ) + Δ ∧
      windowRounds E Δ = min (5 * Δ) (E + Δ) ∧
      windowRounds E Δ ≤ 5 * Δ ∧
      r0 + (windowRounds E Δ : ℤ) = (E : ℤ) + Δ ∧
      (∀ j < windowRounds E Δ, 1 ≤ r0 + j + 1 ∧ r0 + j + 1 ≤ (E : ℤ) + Δ) := by
  intro r0
  have start : r0 = ((E - 4 * Δ : ℕ) : ℤ) := clampedStart_eq_natSub E Δ
  refine ⟨by omega, by omega, by unfold windowRounds; omega, by unfold windowRounds; omega,
    by unfold windowRounds; omega, fun j hj ↦ ?_⟩
  unfold windowRounds at hj
  omega

#print axioms clampedStart_eq_natSub
#print axioms windowRounds_spec

public theorem retained_window_end_rows {V : Type*} {G : SimpleGraph V}
    (connected : G.Connected) (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) (P bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {sP : V} {eP E Δ : ℕ} (close : ∀ s ∈ P, G.dist sP s ≤ Δ) (retained : E < eP + Δ) :
    let R := relevantRegion G sP eP Δ
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    let init : V → Set V := fun s ↦ if (E : ℤ) - 4 * Δ < 0 then {s} ∩ R else ∅
    windowRounds E Δ ≤ 5 * Δ ∧
      (∀ s ∈ P, pieceRows G kind σ R bd r0 init (windowRounds E Δ) s =
        signedBall G ((E : ℤ) + Δ) s ∩ R) ∧
      ((∀ t, G.dist sP t ≤ eP) → eP ≤ E →
        ∀ s ∈ P, pieceRows G kind σ R bd r0 init (windowRounds E Δ) s = R) := by
  intro R r0 init
  obtain ⟨_, _, _, le, last, _⟩ := windowRounds_spec E Δ
  have rows : ∀ s ∈ P, pieceRows G kind σ R bd r0 init (windowRounds E Δ) s =
      signedBall G ((E : ℤ) + Δ) s ∩ R := by
    intro s hs
    have h := retained_window_rows_clamped connected kind cover P bd closed close retained
      (windowRounds E Δ) s hs
    have last' : r0 + (windowRounds E Δ : ℤ) = (E : ℤ) + Δ := last
    rw [← last']
    exact h
  refine ⟨le, rows, fun repBound lowerBound s hs ↦ ?_⟩
  rw [rows s hs]
  refine Set.inter_eq_right.mpr fun t _ ↦ ⟨by omega, ?_⟩
  have tri : G.dist s t ≤ G.dist s sP + G.dist sP t := connected.dist_triangle
  have back : G.dist s sP = G.dist sP s := G.dist_comm
  have bound : G.dist s t ≤ E + Δ := by
    have := close s hs
    have := repBound t
    omega
  rw [← (connected.preconnected s t).coe_dist_eq_edist]
  have cast : (((E : ℤ) + Δ).toNat : ℕ) = E + Δ := by omega
  rw [cast]
  exact_mod_cast bound

#print axioms retained_window_end_rows

@[expose] public def relevantFinset {V : Type*} [Fintype V] (d : V → ℕ) (eP Δ : ℕ) :
    Finset V :=
  Finset.univ.filter fun t ↦ (eP : ℤ) - 2 * Δ ≤ d t

@[expose] public def startTable {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (eP E Δ : ℕ) (s : V) : Finset V :=
  if (E : ℤ) - 4 * Δ < 0 then
    Finset.univ.filter fun t ↦ t = s ∧ (eP : ℤ) - 2 * Δ ≤ d t
  else ∅

public theorem relevantFinset_coe {V : Type*} [Fintype V] (G : SimpleGraph V) (sP : V)
    (eP Δ : ℕ) :
    (relevantFinset (G.dist sP) eP Δ : Set V) = relevantRegion G sP eP Δ := by
  ext t
  simp [relevantFinset, relevantRegion]

public theorem startTable_coe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (sP : V) (eP E Δ : ℕ) (s : V) :
    (startTable (G.dist sP) eP E Δ s : Set V) =
      if (E : ℤ) - 4 * Δ < 0 then {s} ∩ relevantRegion G sP eP Δ else ∅ := by
  unfold startTable
  split_ifs
  · ext t
    simp [relevantRegion]
  · simp

public theorem startTable_eq_ite {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (eP E Δ : ℕ) (s : V) :
    startTable d eP E Δ s =
      if (E : ℤ) - 4 * Δ < 0 ∧ (eP : ℤ) - 2 * Δ ≤ d s then {s} else ∅ := by
  unfold startTable
  split_ifs with neg both both
  · ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, both.2⟩
  · ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl mem
    exact both ⟨neg, mem⟩
  · exact absurd both.1 neg
  · rfl

public theorem startTable_congr {V : Type*} [Fintype V] [DecidableEq V] {d d' : V → ℕ}
    (eP E Δ : ℕ) (s : V) (same : d s = d' s) :
    startTable d eP E Δ s = startTable d' eP E Δ s := by
  rw [startTable_eq_ite, startTable_eq_ite, same]

public theorem retained_window_rows_startTable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (connected : G.Connected) (kind : V → ℕ) {σ : ℕ}
    (cover : ∀ v, kind v < σ) (P bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {sP : V} {eP E Δ : ℕ} (close : ∀ s ∈ P, G.dist sP s ≤ Δ) (retained : E < eP + Δ) :
    let R := relevantRegion G sP eP Δ
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    let init : V → Set V := fun s ↦ (startTable (G.dist sP) eP E Δ s : Set V)
    (∀ j, ∀ s ∈ P, pieceRows G kind σ R bd r0 init j s = signedBall G (r0 + j) s ∩ R) ∧
      windowRounds E Δ ≤ 5 * Δ ∧
      (∀ s ∈ P, pieceRows G kind σ R bd r0 init (windowRounds E Δ) s =
        signedBall G ((E : ℤ) + Δ) s ∩ R) ∧
      ((∀ t, G.dist sP t ≤ eP) → eP ≤ E →
        ∀ s ∈ P, pieceRows G kind σ R bd r0 init (windowRounds E Δ) s = R) := by
  intro R r0 init
  have same : init = fun s ↦ if (E : ℤ) - 4 * Δ < 0 then {s} ∩ R else ∅ :=
    funext fun s ↦ startTable_coe G sP eP E Δ s
  rw [same]
  exact ⟨fun j ↦ retained_window_rows_clamped connected kind cover P bd closed close retained j,
    retained_window_end_rows connected kind cover P bd closed close retained⟩

#print axioms relevantFinset_coe
#print axioms startTable_coe
#print axioms startTable_eq_ite
#print axioms startTable_congr
#print axioms retained_window_rows_startTable

end BaselineAudit
