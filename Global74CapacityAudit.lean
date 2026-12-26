module

public import Round74SpecAudit
public import Query74RecordsAudit
public import Small74LogicAudit
public import Sampler74PrologueAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section capacity
variable {n : ℕ}

public theorem pieceRows74_cells_le_canon {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {N : ℕ}
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ N) :
    rowListCells (L.pieceRows74 p row) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * ((N + 1) / 2)) := by
  refine rowListCells_le (by rw [StaticData74.pieceRows74_length]) ?_
  intro r hr
  simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  split_ifs with hn
  · have hm : L.member ⟨L.pieceStart p + i, hn⟩ ∈ L.piece p := by
      simp only [StaticData74.piece, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hv.member_pieceOf_eq_iff p _).mpr ⟨by simp, by simp; omega⟩
    exact canonicalRuns_length_le (h _ hm).1 (h _ hm).2
  · simp

public theorem pieceGround74_card_le (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) : (pieceGround74 ctx L p).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

public theorem piece74_card_le (L : StaticData74 n) (p : Fin L.count) : (L.piece p).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

public theorem pieceRows74_cells_le_n {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {N : ℕ} (hN : N ≤ n)
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ N) :
    rowListCells (L.pieceRows74 p row) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2)) := by
  have a := pieceRows74_cells_le_canon hv p row h
  have b : (N + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (by omega)
  have c := Nat.mul_le_mul_left (L.piece p).card b
  omega

public theorem pieceRows74_cells_le_ground {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (ctx : Section74Context n) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) :
    rowListCells (L.pieceRows74 p row) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * ((pieceGround74 ctx L p).card + 1)) := by
  have a := pieceRows74_cells_le_canon hv p row h
  have b : ((pieceGround74 ctx L p).card + 1) / 2 ≤ (pieceGround74 ctx L p).card + 1 :=
    Nat.div_le_self _ _
  have c := Nat.mul_le_mul_left (L.piece p).card b
  omega

private theorem pieceBound74_le_seg {a K : ℕ} (ha : a ≤ n) (hK : 2 * K ≤ n + 1) :
    3 * n + 1 + (a + 1 + 3 * (a * K)) ≤ seg n := by
  have q := quadratic_le_seg n
  have m1 : a * K ≤ n * K := Nat.mul_le_mul_right K ha
  have m2 : n * (2 * K) ≤ n * (n + 1) := Nat.mul_le_mul_left n hK
  have e1 : n * (2 * K) = 2 * (n * K) := by ring
  have e2 : n * (n + 1) = n * n + n := by ring
  have e3 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  omega

public theorem pieceRows74_cells_le_seg {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {N : ℕ} (hN : N ≤ n)
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ N) :
    rowListCells (L.pieceRows74 p row) ≤ seg n := by
  have a := pieceRows74_cells_le_n hv p row hN h
  have b := pieceBound74_le_seg (n := n) (piece74_card_le L p)
    (K := (n + 1) / 2) (Nat.mul_div_le (n + 1) 2)
  omega

public theorem sum_card_piece74_le (L : StaticData74 n) (S : Finset (Fin L.count)) :
    ∑ q ∈ S, (L.piece q).card ≤ n :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans_eq L.sum_card_piece

private theorem sum_pieceBound74_eq (L : StaticData74 n) (K : ℕ) (S : Finset (Fin L.count)) :
    ∑ q ∈ S, ((L.piece q).card + 1 + 3 * ((L.piece q).card * K)) =
      (∑ q ∈ S, (L.piece q).card) + S.card + 3 * ((∑ q ∈ S, (L.piece q).card) * K) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.mul_sum, ← Finset.sum_mul]

public theorem sum_pieceBound74_le (L : StaticData74 n) (K : ℕ) (S : Finset (Fin L.count)) :
    ∑ q ∈ S, ((L.piece q).card + 1 + 3 * ((L.piece q).card * K)) ≤
      n + L.count + 3 * (n * K) := by
  rw [sum_pieceBound74_eq]
  have a := sum_card_piece74_le L S
  have b : S.card ≤ L.count := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have c := Nat.mul_le_mul_right K a
  omega

public theorem pieceCursor74_room (L : StaticData74 n) (K : ℕ) (S : Finset (Fin L.count))
    {p : Fin L.count} (hp : p ∉ S) (cells : Fin L.count → ℕ)
    (hcells : ∀ q ∈ S, cells q ≤ (L.piece q).card + 1 + 3 * ((L.piece q).card * K)) :
    bankTable74 n + ∑ q ∈ S, cells q + ((L.piece p).card + 1 + 3 * ((L.piece p).card * K)) ≤
      2 * n + 1 + L.count + 3 * (n * K) := by
  have a : ∑ q ∈ S, cells q ≤ ∑ q ∈ S, ((L.piece q).card + 1 + 3 * ((L.piece q).card * K)) :=
    Finset.sum_le_sum hcells
  have b := sum_pieceBound74_le L K (insert p S)
  rw [Finset.sum_insert hp] at b
  unfold bankTable74
  omega

public theorem round74Piece_cursor_room {L : StaticData74 n} (hcount : L.count ≤ n)
    (S : Finset (Fin L.count)) {p : Fin L.count} (hp : p ∉ S) (cells : Fin L.count → ℕ)
    (hcells : ∀ q ∈ S, cells q ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)))
    {c : ℕ} (hc : c = bankTable74 n + ∑ q ∈ S, cells q) :
    bankTable74 n ≤ c ∧
      c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n := by
  have a := pieceCursor74_room L ((n + 1) / 2) S hp cells hcells
  have b := pieceBound74_le_seg (n := n) (a := n) le_rfl
    (K := (n + 1) / 2) (Nat.mul_div_le (n + 1) 2)
  subst hc
  refine ⟨Nat.le_add_right _ _, ?_⟩
  omega

public theorem round74Piece_out_cells_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (ctx : Section74Context n) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) :
    rowListCells (L.pieceRows74 p row) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2)) :=
  pieceRows74_cells_le_n hv p row (pieceGround74_card_le ctx L p) h

public theorem bankRows74_entry_fit {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hcount : L.count ≤ n) (ctx : Section74Context n)
    (S : Finset (Fin L.count)) {p : Fin L.count} (hp : p ∉ S) (cells : Fin L.count → ℕ)
    (hcells : ∀ q ∈ S, cells q ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)))
    {o : ℕ} (ho : o = bankTable74 n + ∑ q ∈ S, cells q) (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) :
    bankTable74 n ≤ o ∧ o + rowListCells (L.pieceRows74 p row) ≤ seg n := by
  obtain ⟨a, b⟩ := round74Piece_cursor_room hcount S hp cells hcells ho
  have c := round74Piece_out_cells_le hv ctx p row h
  exact ⟨a, by omega⟩

public theorem start74_cells_le (L : StaticData74 n) (p : Fin L.count) (order : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (E Δ : ℕ) :
    rowListCells (L.pieceRows74 p (startRow74 order ground E Δ)) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * 1) := by
  refine rowListCells_le (by rw [StaticData74.pieceRows74_length]) ?_
  intro r hr
  simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  split_ifs
  · exact (startRow74_shape order ground E Δ _).2.1
  · simp

public theorem start74_cursor_room {L : StaticData74 n} (hcount : L.count ≤ n)
    (S : Finset (Fin L.count)) {p : Fin L.count} (hp : p ∉ S) (cells : Fin L.count → ℕ)
    (hcells : ∀ q ∈ S, cells q ≤ (L.piece q).card + 1 + 3 * ((L.piece q).card * 1))
    {a : ℕ} (ha : a = bankTable74 n + ∑ q ∈ S, cells q) :
    bankTable74 n ≤ a ∧ a + 4 * n + 1 ≤ seg n ∧
      a + ((L.piece p).card + 1 + 3 * ((L.piece p).card * 1)) ≤ seg n := by
  have r := pieceCursor74_room L 1 S hp cells hcells
  have q := quadratic_le_seg n
  have e3 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  subst ha
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩ <;> nlinarith

public theorem slotList74_fit (k : Fin 10) {cells : ℕ} (h : cells ≤ seg n) :
    slotBase74 n k + cells ≤ slotBase74 n k + seg n ∧
      slotBase74 n k + cells ≤ regionBase n .query := by
  have := slotBase74_query n k
  exact ⟨by omega, by omega⟩

public theorem slotList74_below {k k' : Fin 10} (hk : k < k') {cells : ℕ} (h : cells ≤ seg n) :
    slotBase74 n k + cells ≤ slotBase74 n k' := by
  have := slotBase74_lt n hk
  omega

public theorem q5Typed_srcBelow74 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {D : ℕ} (hD : D ≤ n)
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ D) :
    slotBase74 n 1 + rowListCells (L.pieceRows74 p row) ≤ slotBase74 n 2 :=
  slotList74_below (by decide) (pieceRows74_cells_le_seg hv p row hD h)

public theorem slotSource74_fit {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (k : Fin 10) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {N : ℕ}
    (hN : N ≤ n) (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧ ∀ x ∈ row v, x.2 ≤ N) :
    slotBase74 n k + rowListCells (L.pieceRows74 p row) ≤ regionBase n (.slot k) + seg n :=
  (slotList74_fit k (pieceRows74_cells_le_seg hv p row hN h)).1

public theorem legDest74_fit (k : Fin 10) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    slotBase74 n k + a + 1 + 3 * (a * (2 * b)) ≤ regionBase n (.slot k) + seg n ∧
      slotBase74 n k + a + 1 + 3 * (a * (2 * b)) ≤ regionBase n .query ∧
      slotBase74 n k + a + 1 + 3 * (a * (2 * b)) < 2 ^ wordWidth 96 n := by
  have f := legOut74_fits ha hb
  have qq := slotBase74_query n k
  have ql := regionBase_lt n .query
  unfold slotBase74 at qq ⊢
  refine ⟨by omega, by omega, by omega⟩

public theorem q5Typed_roomQ74 (k : Fin 10) {kT r0 a D : ℕ} (hk : kT ≤ n) (hr : r0 ≤ n * n)
    (ha : a ≤ n) (hD : D ≤ n) :
    slotBase74 n k + kT + 1 + 3 * (r0 + a * D) ≤ regionBase n .query := by
  have qq := slotBase74_query n k
  have q := quadratic_le_seg n
  have m : a * D ≤ n * n := Nat.mul_le_mul ha hD
  have e3 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  omega

public theorem q5Typed_roomQ74_nil (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) :
    slotBase74 n 2 + (L.piece p).card + 1 +
        3 * (runsBefore ([] : List (List (ℕ × ℕ))) ([] : List (List (ℕ × ℕ))).length +
          (L.piece p).card * (pieceGround74 ctx L p).card) ≤ regionBase n .query ∧
      ([] : List (List (ℕ × ℕ))).length + (L.piece p).card ≤ (L.piece p).card := by
  refine ⟨?_, by simp⟩
  rw [List.length_nil, runsBefore_zero, Nat.zero_add]
  have := q5Typed_roomQ74 (n := n) 2 (r0 := 0) (piece74_card_le L p) (Nat.zero_le _)
    (piece74_card_le L p) (pieceGround74_card_le ctx L p)
  simpa using this

public theorem q5Piece_roomQ74 (k : Fin 10) {kT r0 a D : ℕ} (hk : kT ≤ n) (hr : r0 ≤ n * n)
    (ha : a ≤ n) (hD : D ≤ n) :
    slotBase74 n k + kT + 1 + 3 * (r0 + 25 * (a * D)) ≤ regionBase n .query := by
  have qq := slotBase74_query n k
  have q := quadratic_le_seg n
  have m : a * D ≤ n * n := Nat.mul_le_mul ha hD
  have e3 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  omega

public theorem card_mul_le_of_large (L : StaticData74 n) {A : ℕ} (S : Finset (Fin L.count))
    (hS : ∀ p ∈ S, A ≤ (L.piece p).card) : S.card * A ≤ n := by
  calc S.card * A = S.card • A := (smul_eq_mul _ _).symm
    _ ≤ ∑ p ∈ S, (L.piece p).card := Finset.card_nsmul_le_sum S _ _ hS
    _ ≤ n := sum_card_piece74_le L S

public theorem largeCount_mul_sq_le (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) :
    L.largeCount G Δ * Δ ^ 2 ≤ n := by
  unfold StaticData74.largeCount
  exact card_mul_le_of_large L _ fun p hp ↦ (Finset.mem_filter.mp hp).2.1

public theorem largePieces74_card_mul_sq_le (ctx : Section74Context n) (L : StaticData74 n) :
    (largePieces74 ctx L).card * ctx.Δ ^ 2 ≤ n := by
  classical
  unfold largePieces74
  exact card_mul_le_of_large L _ fun p hp ↦ (Finset.mem_filter.mp hp).2.1

public theorem views74_fit_static {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) :
    viewsEnd74 n ctx.σ + 3 * n * (5 * ctx.σ + 2) ≤ regionBase n .views + seg n :=
  views_fit n (by rw [h.sigma_eq])

public theorem table74_fit_mainPath {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (hΔ : ctx.Δ = delta74 n) :
    2 * n < 2 ^ wordWidth 96 n ∧ low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len ctx < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len ctx ≤ regionBase n .staticData :=
  sampler74_params h.paper (by rw [hΔ]; exact MainPath74.rho_le)

end capacity

#print axioms pieceRows74_cells_le_canon
#print axioms pieceGround74_card_le
#print axioms piece74_card_le
#print axioms pieceRows74_cells_le_n
#print axioms pieceRows74_cells_le_ground
#print axioms pieceRows74_cells_le_seg
#print axioms sum_card_piece74_le
#print axioms sum_pieceBound74_le
#print axioms pieceCursor74_room
#print axioms round74Piece_cursor_room
#print axioms round74Piece_out_cells_le
#print axioms bankRows74_entry_fit
#print axioms start74_cells_le
#print axioms start74_cursor_room
#print axioms slotList74_fit
#print axioms slotList74_below
#print axioms q5Typed_srcBelow74
#print axioms slotSource74_fit
#print axioms legDest74_fit
#print axioms q5Typed_roomQ74
#print axioms q5Typed_roomQ74_nil
#print axioms q5Piece_roomQ74
#print axioms card_mul_le_of_large
#print axioms largeCount_mul_sq_le
#print axioms largePieces74_card_mul_sq_le
#print axioms views74_fit_static
#print axioms table74_fit_mainPath

end BaselineAudit
