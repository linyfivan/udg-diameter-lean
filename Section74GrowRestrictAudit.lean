module

public import Section74ConvRowsAudit

namespace BaselineAudit

@[expose] public def pieceTyped {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (prev : V → Set V) (t : ℕ) (s : V) : Set V :=
  ⋃ w ∈ {v | kind v + 1 = t} ∩ {w | w = s ∨ G.Adj s w}, prev w

@[expose] public def pieceCumulative {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (prev : V → Set V) : ℕ → V → Set V
  | 0, _ => ∅
  | t + 1, s => pieceCumulative G kind prev t s ∪ pieceTyped G kind prev (t + 1) s

@[expose] public def pieceBoundary {V : Type*} (G : SimpleGraph V) (r : ℤ) (region : Set V)
    (prev : V → Set V) (s : V) : Set V :=
  prev s ∪ (signedDistanceLayer G r s ∩ region)

@[expose] public noncomputable def pieceRound {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (σ : ℕ) (region bd : Set V) (r : ℤ) (prev : V → Set V) (s : V) : Set V := by
  classical
  exact if s ∈ bd then pieceBoundary G r region prev s else pieceCumulative G kind prev σ s

@[expose] public noncomputable def pieceRows {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (σ : ℕ) (region bd : Set V) (r0 : ℤ) (init : V → Set V) : ℕ → V → Set V
  | 0 => init
  | j + 1 => pieceRound G kind σ region bd (r0 + j + 1) (pieceRows G kind σ region bd r0 init j)

private theorem roundBallRow_typed_nonpos {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {r : ℤ} (nonpos : r ≤ 0) (t : ℕ) (s : V) : roundBallRow G kind r (.typed t) s = ∅ := by
  ext x
  simp only [roundBallRow, signedTypedBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro h
  omega

public theorem pieceTyped_eq {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) (region : Set V)
    {r : ℤ} {prev : V → Set V} {s : V}
    (stored : ∀ w, (w = s ∨ G.Adj s w) → prev w = roundBallRow G kind r .previousFull w ∩ region)
    (t : ℕ) :
    pieceTyped G kind prev t s = roundBallRow G kind r (.typed t) s ∩ region := by
  have rewrite : pieceTyped G kind prev t s =
      ⋃ w ∈ {v | kind v + 1 = t} ∩ {w | w = s ∨ G.Adj s w},
        (roundBallRow G kind r .previousFull w ∩ region) := by
    unfold pieceTyped
    refine Set.iUnion₂_congr fun w hw ↦ ?_
    exact stored w hw.2
  rw [rewrite]
  by_cases positive : 0 < r
  · exact (intervalSearch_row G kind positive t s region).symm
  · have nonpos : r ≤ 0 := by omega
    rw [roundBallRow_typed_nonpos G kind nonpos, Set.empty_inter]
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    simp only [Set.mem_iUnion] at hx
    obtain ⟨w, _, inside⟩ := hx
    have empty : roundBallRow G kind r .previousFull w = ∅ :=
      signedBall_neg G w (by omega)
    rw [empty, Set.empty_inter] at inside
    exact inside

public theorem pieceCumulative_eq {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (region : Set V) {r : ℤ} {prev : V → Set V} {s : V}
    (stored : ∀ w, (w = s ∨ G.Adj s w) → prev w = roundBallRow G kind r .previousFull w ∩ region)
    (t : ℕ) :
    pieceCumulative G kind prev t s = roundBallRow G kind r (.cumulative t) s ∩ region := by
  induction t with
  | zero => simp [pieceCumulative, roundBallRow_cumulative_zero]
  | succ k ih =>
    rw [pieceCumulative, ih, pieceTyped_eq G kind region stored,
      roundBallRow_cumulative_clipped]

public theorem pieceBoundary_eq {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) {σ : ℕ}
    (cover : ∀ v, kind v < σ) (region : Set V) {r : ℤ} {prev : V → Set V} {s : V}
    (stored : prev s = roundBallRow G kind r .previousFull s ∩ region) :
    pieceBoundary G r region prev s = signedBall G r s ∩ region ∧
      (0 < r → pieceBoundary G r region prev s =
        roundBallRow G kind r (.cumulative σ) s ∩ region) := by
  have ball : pieceBoundary G r region prev s = signedBall G r s ∩ region := by
    rw [pieceBoundary, stored]
    exact signedBall_boundary_insert G r s region
  refine ⟨ball, fun positive ↦ ?_⟩
  rw [ball, roundBallRow_allTypes G kind cover positive]

public theorem pieceRound_rows {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) {σ : ℕ}
    (cover : ∀ v, kind v < σ) (P region bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r : ℤ} {prev : V → Set V}
    (stored : ∀ w ∈ P, prev w = roundBallRow G kind r .previousFull w ∩ region) :
    (∀ s ∈ P, s ∉ bd → ∀ t,
        pieceTyped G kind prev t s = roundBallRow G kind r (.typed t) s ∩ region ∧
        pieceCumulative G kind prev t s = roundBallRow G kind r (.cumulative t) s ∩ region) ∧
      (∀ s ∈ P, s ∈ bd → pieceBoundary G r region prev s = signedBall G r s ∩ region) ∧
      (0 < r → ∀ s ∈ P,
        pieceRound G kind σ region bd r prev s =
          roundBallRow G kind r (.cumulative σ) s ∩ region ∧
        pieceRound G kind σ region bd r prev s =
          roundBallRow G kind (r + 1) .previousFull s ∩ region ∧
        pieceRound G kind σ region bd r prev s = signedBall G r s ∩ region) := by
  have near (s : V) (hs : s ∈ P) (interior : s ∉ bd) :
      ∀ w, (w = s ∨ G.Adj s w) →
        prev w = roundBallRow G kind r .previousFull w ∩ region := by
    rintro w (rfl | adj)
    · exact stored w hs
    · exact stored w (closed s hs interior w adj)
  have inner : ∀ s ∈ P, s ∉ bd → ∀ t,
      pieceTyped G kind prev t s = roundBallRow G kind r (.typed t) s ∩ region ∧
      pieceCumulative G kind prev t s = roundBallRow G kind r (.cumulative t) s ∩ region :=
    fun s hs interior t ↦
      ⟨pieceTyped_eq G kind region (near s hs interior) t,
        pieceCumulative_eq G kind region (near s hs interior) t⟩
  refine ⟨inner, fun s hs _ ↦ (pieceBoundary_eq G kind cover region (stored s hs)).1, ?_⟩
  intro positive s hs
  have cum : pieceRound G kind σ region bd r prev s =
      roundBallRow G kind r (.cumulative σ) s ∩ region := by
    unfold pieceRound
    by_cases boundary : s ∈ bd
    · rw [ite_eq_left boundary]
      exact (pieceBoundary_eq G kind cover region (stored s hs)).2 positive
    · rw [ite_eq_right boundary]
      exact (inner s hs boundary σ).2
  have full : roundBallRow G kind r (.cumulative σ) s = signedBall G r s :=
    roundBallRow_allTypes G kind cover positive s
  refine ⟨cum, ?_, cum.trans (by rw [full])⟩
  rw [cum, full]
  simp only [roundBallRow, add_sub_cancel_right]

#print axioms pieceTyped_eq
#print axioms pieceCumulative_eq
#print axioms pieceBoundary_eq
#print axioms pieceRound_rows

public theorem pieceRows_eq {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) {σ : ℕ}
    (cover : ∀ v, kind v < σ) (P region bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r0 : ℤ} (start : 0 ≤ r0) {init : V → Set V}
    (initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ region) (j : ℕ) :
    (∀ s ∈ P, pieceRows G kind σ region bd r0 init j s = signedBall G (r0 + j) s ∩ region) ∧
      (∀ s ∈ P, pieceRows G kind σ region bd r0 init j s =
        roundBallRow G kind (r0 + j + 1) .previousFull s ∩ region) ∧
      (∀ s ∈ P, s ∉ bd → ∀ t,
        pieceTyped G kind (pieceRows G kind σ region bd r0 init j) t s =
            roundBallRow G kind (r0 + j + 1) (.typed t) s ∩ region ∧
        pieceCumulative G kind (pieceRows G kind σ region bd r0 init j) t s =
            roundBallRow G kind (r0 + j + 1) (.cumulative t) s ∩ region) ∧
      (∀ s ∈ P, pieceRows G kind σ region bd r0 init (j + 1) s =
        roundBallRow G kind (r0 + j + 1) (.cumulative σ) s ∩ region) := by
  have balls : ∀ j : ℕ, ∀ s ∈ P,
      pieceRows G kind σ region bd r0 init j s = signedBall G (r0 + j) s ∩ region := by
    intro j
    induction j with
    | zero => simpa [pieceRows] using initial
    | succ k ih =>
      intro s hs
      have prevRows : ∀ w ∈ P, pieceRows G kind σ region bd r0 init k w =
          roundBallRow G kind (r0 + k + 1) .previousFull w ∩ region := by
        intro w hw
        rw [ih w hw]
        simp only [roundBallRow, add_sub_cancel_right]
      have round := (pieceRound_rows G kind cover P region bd closed prevRows).2.2
        (by omega) s hs
      rw [pieceRows, round.2.2]
      push_cast
      ring_nf
  have prevRows : ∀ w ∈ P, pieceRows G kind σ region bd r0 init j w =
      roundBallRow G kind (r0 + j + 1) .previousFull w ∩ region := by
    intro w hw
    rw [balls j w hw]
    simp only [roundBallRow, add_sub_cancel_right]
  have round := pieceRound_rows G kind cover P region bd closed prevRows
  refine ⟨balls j, prevRows, round.1, fun s hs ↦ ?_⟩
  rw [pieceRows]
  exact (round.2.2 (by omega) s hs).1

#print axioms pieceRows_eq

@[expose] public def relevantRegion {V : Type*} (G : SimpleGraph V) (sP : V) (eP Δ : ℕ) :
    Set V :=
  {t | (eP : ℤ) - 2 * Δ ≤ G.dist sP t}

public theorem relevantRegion_window_empty {V : Type*} {G : SimpleGraph V}
    (connected : G.Connected) {sP s : V} {eP E Δ : ℕ} (close : G.dist sP s ≤ Δ)
    (retained : E < eP + Δ) :
    signedBall G ((E : ℤ) - 4 * Δ) s ∩ relevantRegion G sP eP Δ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun t ⟨⟨nonneg, within⟩, far⟩ ↦ ?_
  have distLe : G.dist s t ≤ ((E : ℤ) - 4 * Δ).toNat := by
    exact_mod_cast SimpleGraph.natCast_dist_le_edist.trans within
  have far' : (eP : ℤ) - 2 * Δ ≤ G.dist sP t := far
  have tri : G.dist sP t ≤ G.dist sP s + G.dist s t := connected.dist_triangle
  have cast : ((((E : ℤ) - 4 * Δ).toNat : ℕ) : ℤ) = (E : ℤ) - 4 * Δ := Int.toNat_of_nonneg nonneg
  have distLeZ : (G.dist s t : ℤ) ≤ (E : ℤ) - 4 * Δ := by
    rw [← cast]
    exact_mod_cast distLe
  omega

public theorem retained_window_rows {V : Type*} {G : SimpleGraph V} (connected : G.Connected)
    (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) (P bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {sP : V} {eP E Δ : ℕ} (close : ∀ s ∈ P, G.dist sP s ≤ Δ) (retained : E < eP + Δ)
    (start : 4 * Δ ≤ E) (j : ℕ) :
    let R := relevantRegion G sP eP Δ
    let rows := pieceRows G kind σ R bd ((E : ℤ) - 4 * Δ) (fun _ ↦ ∅)
    (∀ s ∈ P, rows 0 s = ∅ ∧ rows 0 s = signedBall G ((E : ℤ) - 4 * Δ) s ∩ R) ∧
      (∀ s ∈ P, rows j s = signedBall G ((E : ℤ) - 4 * Δ + j) s ∩ R) ∧
      (∀ s ∈ P, rows j s =
        roundBallRow G kind ((E : ℤ) - 4 * Δ + j + 1) .previousFull s ∩ R) ∧
      (∀ s ∈ P, s ∉ bd → ∀ t,
        pieceTyped G kind (rows j) t s =
            roundBallRow G kind ((E : ℤ) - 4 * Δ + j + 1) (.typed t) s ∩ R ∧
        pieceCumulative G kind (rows j) t s =
            roundBallRow G kind ((E : ℤ) - 4 * Δ + j + 1) (.cumulative t) s ∩ R) ∧
      (∀ s ∈ P, rows (j + 1) s =
        roundBallRow G kind ((E : ℤ) - 4 * Δ + j + 1) (.cumulative σ) s ∩ R) := by
  intro R rows
  have initial : ∀ s ∈ P, (fun _ ↦ (∅ : Set V)) s = signedBall G ((E : ℤ) - 4 * Δ) s ∩ R :=
    fun s hs ↦ (relevantRegion_window_empty connected (close s hs) retained).symm
  obtain ⟨balls, prev, inner, out⟩ :=
    pieceRows_eq G kind cover P R bd closed (by omega) initial j
  exact ⟨fun s hs ↦ ⟨rfl, initial s hs⟩, balls, prev, inner, out⟩

#print axioms relevantRegion_window_empty
#print axioms retained_window_rows

public theorem pieceRows_radiusZero_fails :
    signedBall (⊥ : SimpleGraph Unit) (-1) () ∩ Set.univ = ∅ ∧
      pieceRows (⊥ : SimpleGraph Unit) (fun _ ↦ 0) 1 Set.univ ∅ (-1) (fun _ ↦ ∅) 1 () = ∅ ∧
      signedBall (⊥ : SimpleGraph Unit) 0 () ∩ Set.univ = {()} := by
  refine ⟨by simp, ?_, by simp⟩
  simp only [pieceRows, pieceRound, Set.mem_empty_iff_false, ite_false, pieceCumulative,
    pieceTyped, Set.empty_union]
  ext x
  simp

public theorem retained_window_rows_clamped {V : Type*} {G : SimpleGraph V}
    (connected : G.Connected) (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) (P bd : Set V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {sP : V} {eP E Δ : ℕ} (close : ∀ s ∈ P, G.dist sP s ≤ Δ) (retained : E < eP + Δ)
    (j : ℕ) :
    let R := relevantRegion G sP eP Δ
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    let init : V → Set V := fun s ↦ if (E : ℤ) - 4 * Δ < 0 then {s} ∩ R else ∅
    ∀ s ∈ P, pieceRows G kind σ R bd r0 init j s = signedBall G (r0 + j) s ∩ R := by
  intro R r0 init
  have initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ R := by
    intro s hs
    by_cases negative : (E : ℤ) - 4 * Δ < 0
    · have zero : r0 = 0 := max_eq_right negative.le
      simp only [init, ite_eq_left negative, zero, signedBall_zero]
    · have same : r0 = (E : ℤ) - 4 * Δ := max_eq_left (by omega)
      simp only [init, ite_eq_right negative, same]
      exact (relevantRegion_window_empty connected (close s hs) retained).symm
  exact (pieceRows_eq G kind cover P R bd closed (le_max_right _ _) initial j).1

#print axioms pieceRows_radiusZero_fails
#print axioms retained_window_rows_clamped

end BaselineAudit
