module

public import BeyondImp033SelAudit

namespace BeyondImp033Classify

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp033Route BeyondImp033Sel

section Code

@[expose] public def hdrBit33 (rows : List (List (ℕ × ℕ))) (k : ℕ) : ℕ :=
  if runsBefore rows k < runsBefore rows (k + 1) then 1 else 0

@[expose] public def clsWord33 (rowsA rowsB : List (List (ℕ × ℕ))) (k : ℕ) : ℕ :=
  hdrBit33 rowsA k + 2 * hdrBit33 rowsB k

public theorem hdrBit33_eq {rows : List (List (ℕ × ℕ))} {k : ℕ} (hk : k < rows.length) :
    hdrBit33 rows k = if rows[k] = [] then 0 else 1 := by
  unfold hdrBit33
  rw [runsBefore_succ hk]
  by_cases h : rows[k] = []
  · simp [h]
  · have : 0 < rows[k].length := List.length_pos_iff.mpr h
    rw [ite_eq_right h, ite_eq_left (by omega)]

public theorem routeCode33_routeOfRows33 (a b : List (ℕ × ℕ)) :
    routeCode33 (routeOfRows33 a b) =
      (if a = [] then 0 else 1) + 2 * (if b = [] then 0 else 1) := by
  unfold routeOfRows33
  by_cases ha : a = [] <;> by_cases hb : b = [] <;> simp [ha, hb, routeCode33]

variable {n : ℕ}

public theorem clsWord33_eq_route {point : Fin n → ℝ × ℝ} {Δ : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point Δ) (j t : ℕ) (p : Fin L.count)
    {ordA ordB : Fin n ≃ Fin n} {rowA rowB : Fin n → List (ℕ × ℕ)}
    (hA : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ordA (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t - 1)) v) (rowA v))
    (hB : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ordB (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed t) v) (rowB v))
    (bd : ∀ v ∈ L.piece p ∩ L.bd, rowA v = [] ∧ rowB v = [])
    (i : Fin n) (hi : L.member i ∈ L.piece p) :
    (i : ℕ) - L.pieceStart p < (L.piece p).card ∧
      L.pieceStart p + ((i : ℕ) - L.pieceStart p) = i ∧
      clsWord33 (L.pieceRows74 p rowA) (L.pieceRows74 p rowB) ((i : ℕ) - L.pieceStart p) =
        routeCode33 (route33 ctx L j t p (L.member i)) := by
  classical
  have hb := (ss31_block L hv p i).mp (by simpa [StaticData74.piece] using hi)
  set k := (i : ℕ) - L.pieceStart p with hkdef
  refine ⟨by omega, by omega, ?_⟩
  have lA := L.pieceRows74_length p rowA
  have lB := L.pieceRows74_length p rowB
  have er : ∀ row : Fin n → List (ℕ × ℕ), ∀ h : k < (L.pieceRows74 p row).length,
      (L.pieceRows74 p row)[k] = row (L.member i) := by
    intro row h
    rw [StaticData74.pieceRows74_getElem]
    congr 2
    exact Fin.ext (by simp only; omega)
  unfold clsWord33
  rw [hdrBit33_eq (by omega), hdrBit33_eq (by omega), er rowA (by omega), er rowB (by omega),
    ← routeCode33_routeOfRows33]
  congr 1
  by_cases hbd : L.member i ∈ L.bd
  · obtain ⟨ea, eb⟩ := bd _ (Finset.mem_inter.mpr ⟨hi, hbd⟩)
    rw [ea, eb]
    unfold route33
    rw [ite_eq_left hbd]
    simp [routeOfRows33]
  · have hm : L.member i ∈ L.piece p \ L.bd := Finset.mem_sdiff.mpr ⟨hi, hbd⟩
    exact (route33_of_rows ctx L j t p (hA _ hm) (hB _ hm) hbd).symm

end Code

section Prog

variable {n : ℕ}

@[expose] public def cls33Init : Stmt :=
  .seq (copyWordCell 44 48) (.seq (copyWordCell 244 52) (.seq (copyWordCell 239 53)
    (bumpCell 54 191 45 1)))

@[expose] public def cls33Body : Stmt :=
  .seq (derefWordCell 52 0 55) (.seq (derefWordCell 52 1 56) (.seq (wordOpCells .lt 57 55 56)
  (.seq (derefWordCell 53 0 55) (.seq (derefWordCell 53 1 56) (.seq (wordOpCells .lt 58 55 56)
  (.seq (bumpCell 59 57 58 2) (.seq (storeWordDeref 59 54 0)
  (.seq (addConstCell 52 52 1) (.seq (addConstCell 53 53 1) (.seq (addConstCell 54 54 1)
    (subConstCell 48 48 1)))))))))))

@[expose] public def classify33 : Stmt :=
  .seq ss31SelSetup (.seq cls33Init (whileCell 48 cls33Body))

@[expose] public def Cls33Inv (K ps SA SB B : ℕ) (rowsA rowsB : List (List (ℕ × ℕ)))
    (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ K ∧ Holds m 48 r ∧ Holds m 52 (SA + (K - r)) ∧ Holds m 53 (SB + (K - r)) ∧
  Holds m 54 (B + ps + (K - r)) ∧
  (∀ k, k < K - r → Holds m (B + ps + k) (clsWord33 rowsA rowsB k)) ∧
  FrameOn (fun a ↦ (48 ≤ a ∧ a < 60) ∨ (B + ps ≤ a ∧ a < B + ps + K)) m₀ m

public theorem cls33Body_spec {K ps SA SB B : ℕ} {rowsA rowsB : List (List (ℕ × ℕ))}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (lA : RowList74 m₀ SA rowsA) (lB : RowList74 m₀ SB rowsB)
    (lenA : rowsA.length = K) (lenB : rowsB.length = K)
    (hSA : 256 ≤ SA) (hSB : 256 ≤ SB) (hAB : SA + K + 1 ≤ B + ps) (hBB : SB + K + 1 ≤ B + ps)
    (fitB : B + ps + K < 2 ^ wordWidth 96 n)
    (inv : Cls33Inv K ps SA SB B rowsA rowsB m₀ (r + 1) m) :
    MemSpec cls33Body m fun k m' ↦ Cls33Inv K ps SA SB B rowsA rowsB m₀ r m' ∧ k ≤ 90 := by
  obtain ⟨hr, c48, c52, c53, c54, words, F⟩ := inv
  have hb := word_big n
  obtain ⟨-, fA, hdA, -⟩ := lA
  obtain ⟨-, fB, hdB, -⟩ := lB
  rw [lenA] at fA hdA
  rw [lenB] at fB hdB
  set k := K - (r + 1) with hkdef
  have hkK : k < K := by omega
  have mA0 := runsBefore_mono (rows := rowsA) (show k ≤ K by omega)
  have mA1 := runsBefore_mono (rows := rowsA) (show k + 1 ≤ K by omega)
  have mB0 := runsBefore_mono (rows := rowsB) (show k ≤ K by omega)
  have mB1 := runsBefore_mono (rows := rowsB) (show k + 1 ≤ K by omega)
  have fa0 : runsBefore rowsA k < 2 ^ wordWidth 96 n := by omega
  have fa1 : runsBefore rowsA (k + 1) < 2 ^ wordWidth 96 n := by omega
  have fb0 : runsBefore rowsB k < 2 ^ wordWidth 96 n := by omega
  have fb1 : runsBefore rowsB (k + 1) < 2 ^ wordWidth 96 n := by omega
  have a0 := holds_frame F (hdA k (by omega)) (by omega) (by omega)
  have a1 := holds_frame F (hdA (k + 1) (by omega)) (by omega) (by omega)
  have b0 := holds_frame F (hdB k (by omega)) (by omega) (by omega)
  have b1 := holds_frame F (hdB (k + 1) (by omega)) (by omega) (by omega)
  rw [← Nat.add_assoc] at a1 b1
  unfold Holds at c48 c52 c53 c54 a0 a1 b0 b1
  unfold cls33Body
  mstep derefWordCell_spec (off := 0) (dst := 55) (p := SA + k) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := 56) (p := SA + k) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 57) (by cell_read) (by cell_read) (eval_lt_ofNat fa0 fa1)
  mstep derefWordCell_spec (off := 0) (dst := 55) (p := SB + k) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := 56) (p := SB + k) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 58) (by cell_read) (by cell_read) (eval_lt_ofNat fb0 fb1)
  mstep bumpCell_spec (mult := 2) (dst := 59) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := B + ps + k) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 52) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 53) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 54) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 48) (k := 1) (by cell_read)) ?_
  intro c m' h
  obtain ⟨hc, hm⟩ := h
  subst hc
  have e52 : SA + k + 1 = SA + (K - r) := by omega
  have e53 : SB + k + 1 = SB + (K - r) := by omega
  have e54 : B + ps + k + 1 = B + ps + (K - r) := by omega
  refine ⟨⟨by omega, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel],
    by rw [hm]; unfold Holds; rw [← e52]; cell_read,
    by rw [hm]; unfold Holds; rw [← e53]; cell_read,
    by rw [hm]; unfold Holds; rw [← e54]; cell_read, fun k' hk' ↦ ?_, ?_⟩, by omega⟩
  · rw [hm]
    unfold Holds
    by_cases hlt : k' < k
    · have w := words k' (by omega)
      unfold Holds at w
      simp (disch := omega) only [cellUpdate_other]
      exact w
    · rw [show k' = k by omega]
      unfold clsWord33 hdrBit33
      simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]
  · intro i hi hW
    rw [hm]
    simp (disch := omega) only [cellUpdate_other]
    exact F i hi hW

public theorem cls33Loop_spec {K ps SA SB B : ℕ} {rowsA rowsB : List (List (ℕ × ℕ))}
    {m₀ : Mem (wordWidth 96 n)}
    (lA : RowList74 m₀ SA rowsA) (lB : RowList74 m₀ SB rowsB)
    (lenA : rowsA.length = K) (lenB : rowsB.length = K)
    (hSA : 256 ≤ SA) (hSB : 256 ≤ SB) (hAB : SA + K + 1 ≤ B + ps) (hBB : SB + K + 1 ≤ B + ps)
    (fitB : B + ps + K < 2 ^ wordWidth 96 n)
    (c48 : Holds m₀ 48 K) (c52 : Holds m₀ 52 SA) (c53 : Holds m₀ 53 SB)
    (c54 : Holds m₀ 54 (B + ps)) :
    MemSpec (whileCell 48 cls33Body) m₀ fun k m' ↦
      (∀ k', k' < K → Holds m' (B + ps + k') (clsWord33 rowsA rowsB k')) ∧
      FrameOn (fun a ↦ (48 ≤ a ∧ a < 60) ∨ (B + ps ≤ a ∧ a < B + ps + K)) m₀ m' ∧
      k ≤ 94 * K + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 90)
    (Cls33Inv K ps SA SB B rowsA rowsB m₀) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ cls33Body_spec lA lB lenA lenB hSA hSB hAB hBB fitB h) (N := K) ?_) ?_
  · refine ⟨le_rfl, c48, ?_, ?_, ?_, fun k hk ↦ by omega, fun _ _ _ ↦ rfl⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact c52
    · rw [Nat.sub_self, Nat.add_zero]; exact c53
    · rw [Nat.sub_self, Nat.add_zero]; exact c54
  · rintro k m' ⟨⟨-, -, -, -, -, words, F⟩, hk⟩
    refine ⟨fun k' hk' ↦ words k' (by omega), F, by omega⟩

end Prog

section Run

variable {n : ℕ}

@[expose] public def classify33Writes (n B : ℕ) (a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 60) ∨ (B ≤ a ∧ a < B + n)

public theorem classify33_run {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {SA SB B : ℕ} {rowA rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (c178 : Holds m 178 p) (c244 : Holds m 244 SA)
    (c239 : Holds m 239 SB) (c191 : Holds m 191 B)
    (lA : RowList74 m SA (L.pieceRows74 p rowA)) (lB : RowList74 m SB (L.pieceRows74 p rowB))
    (hSA : 256 ≤ SA) (hSB : 256 ≤ SB) (eA : SA + rowListCells (L.pieceRows74 p rowA) ≤ B)
    (eB : SB + rowListCells (L.pieceRows74 p rowB) ≤ B)
    (hB : regionBase n .bfsWork ≤ B) (fitB : B + n < 2 ^ wordWidth 96 n) :
    MemSpec classify33 m fun k m' ↦
      (∀ k', k' < (L.piece p).card →
        Holds m' (B + L.pieceStart p + k')
          (clsWord33 (L.pieceRows74 p rowA) (L.pieceRows74 p rowB) k')) ∧
      RowList74 m' SA (L.pieceRows74 p rowA) ∧ RowList74 m' SB (L.pieceRows74 p rowB) ∧
      Static74 m' ctx L ∧ Holds m' 191 B ∧ FrameOn (classify33Writes n B) m m' ∧
      k ≤ 94 * (L.piece p).card + 180 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have lenA := L.pieceRows74_length p rowA
  have lenB := L.pieceRows74_length p rowB
  have cA : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowA) := by
    unfold rowListCells; rw [lenA]; omega
  have cB : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowB) := by
    unfold rowListCells; rw [lenB]; omega
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fitS : regionBase n .bfsWork ≤ 2 ^ wordWidth 96 n := by omega

  unfold classify33
  refine MemSpec.bind (ss31SelSetup_spec st c178) ?_
  rintro k₁ m₁ ⟨-, -, -, -, c44, c45, F₁, hk₁⟩
  have g1 : ∀ {a v : ℕ}, Holds m a v → ¬ (40 ≤ a ∧ a < 60) → a < 2 ^ wordWidth 96 n →
      Holds m₁ a v := fun h wa fa ↦ holds_frame F₁ h fa wa
  have c244' := g1 c244 (by omega) (by omega)
  have c239' := g1 c239 (by omega) (by omega)
  have c191' := g1 c191 (by omega) (by omega)
  unfold Holds at c44 c45 c244' c239' c191'

  refine MemSpec.bind (Q₁ := fun k m₂ ↦ Holds m₂ 48 (L.piece p).card ∧ Holds m₂ 52 SA ∧
      Holds m₂ 53 SB ∧ Holds m₂ 54 (B + L.pieceStart p) ∧
      FrameOn (fun a ↦ 48 ≤ a ∧ a < 60) m₁ m₂ ∧ k ≤ 20) ?_ ?_
  · unfold cls33Init
    mstep copyWordCell_spec (dst := 48) (by cell_read)
    mstep copyWordCell_spec (dst := 52) (by cell_read)
    mstep copyWordCell_spec (dst := 53) (by cell_read)
    mlast bumpCell_spec (mult := 1) (dst := 54) (by cell_read) (by cell_read)
    exact ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by vr_frame, by omega⟩
  rintro k₂ m₂ ⟨c48, c52, c53, c54, F₂, hk₂⟩
  have F12 : FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m₂ :=
    F₁.trans (F₂.mono fun i h ↦ by omega)
  have offL : ∀ i, 256 ≤ i → ¬ (40 ≤ i ∧ i < 60) := fun i h w ↦ by omega
  have lA₂ := rowList_frame F12 lA fun i h1 h2 ↦ offL i (by omega)
  have lB₂ := rowList_frame F12 lB fun i h1 h2 ↦ offL i (by omega)

  refine MemSpec.mono (cls33Loop_spec lA₂ lB₂ lenA lenB hSA hSB (by omega) (by omega) (by omega)
    c48 c52 c53 c54) ?_
  rintro k₃ m₃ ⟨words, F₃, hk₃⟩
  have Fall : FrameOn (classify33Writes n B) m m₃ :=
    (F12.mono fun i h ↦ Or.inl h).trans (F₃.mono fun i h ↦ by omega)
  have offB : ∀ i, 256 ≤ i → i < B → ¬ classify33Writes n B i := fun i h h' w ↦ by
    unfold classify33Writes at w; omega
  refine ⟨words, rowList_frame Fall lA fun i h1 h2 ↦ offB i (by omega) (by omega),
    rowList_frame Fall lB fun i h1 h2 ↦ offB i (by omega) (by omega), ?_,
    holds_frame Fall c191 (by omega) (by unfold classify33Writes; omega), Fall, by omega⟩
  exact st.of_frameOn fitS Fall
    (fun i li ui ne w ↦ by unfold classify33Writes low74Dir cstackBase at *; omega)
    (fun i li ui w ↦ by unfold classify33Writes at w; omega)
    (fun i li ui w ↦ by unfold classify33Writes at w; omega)

end Run

section Spec

@[expose] public def Classify33Spec (prog : Stmt) (c₁ c₀ : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ) (p : Fin L.count)
    (ordA ordB : Fin n ≃ Fin n) (rowA rowB : Fin n → List (ℕ × ℕ)) (B : ℕ)
    (m : Mem (wordWidth 96 n)),
    Static74 m ctx L →
    RowList74 m (slotBase74 n 7) (L.pieceRows74 p rowA) →
    rowListCells (L.pieceRows74 p rowA) ≤ seg n →
    RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB) →
    rowListCells (L.pieceRows74 p rowB) ≤ seg n →
    (∀ v ∈ L.piece p \ L.bd, RunsOk31 ordA (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t - 1)) v) (rowA v)) →
    (∀ v ∈ L.piece p \ L.bd, RunsOk31 ordB (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed t) v) (rowB v)) →
    (∀ v ∈ L.piece p ∩ L.bd, rowA v = [] ∧ rowB v = []) →
    Holds m ctl74Piece p → Holds m ctl33SelBase B → segBase n 28 ≤ B → B + n ≤ segBase n 29 →
    MemSpec prog m fun k m' ↦
      RouteWords33 ctx L j t p B m' ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rowA) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p rowB) ∧
      Static74 m' ctx L ∧ Holds m' ctl33SelBase B ∧
      FrameOn (classify33Writes n B) m m' ∧ k ≤ c₁ * (L.piece p).card + c₀

public theorem classify33_spec : Classify33Spec classify33 94 180 := by
  intro n ctx L j t p ordA ordB rowA rowB B m st lA cA lB cB hA hB bd c178 c191 b1 b2
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, big, -⟩ := c31_lay n 0
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have s2 : slotBase74 n 2 = 15 * seg n := rfl
  have low := low_le_seg n
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  refine MemSpec.mono (classify33_run st c178 d244 d239 c191 lA lB (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_
  rintro k m' ⟨words, lA', lB', st', c191', F, hk⟩
  refine ⟨fun i hi ↦ ?_, lA', lB', st', c191', F, hk⟩
  obtain ⟨hk', e, ew⟩ := clsWord33_eq_route ctx L st.valid j t p hA hB bd i hi
  have w := words _ hk'
  rw [ew, Nat.add_assoc, e] at w
  exact w

end Spec

section Frame

variable {n : ℕ}

public theorem routeWords33_frame {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {B : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : RouteWords33 ctx L j t p B m) (F : FrameOn W m m') (fit : B + n ≤ 2 ^ wordWidth 96 n)
    (off : ∀ a, B ≤ a → a < B + n → ¬ W a) : RouteWords33 ctx L j t p B m' := fun i hi ↦
  holds_frame F (h i hi) (by have := i.isLt; omega) (off _ (by omega) (by have := i.isLt; omega))

private theorem conv31Writes_off28 {dst : Fin 10} {a : ℕ} (h : conv31Writes n dst a) :
    a < segBase n 28 ∨ segBase n 29 ≤ a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, -, -, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  obtain ⟨s28, s29, sl, -⟩ := seg28_facts n
  unfold conv31Writes at h
  rw [lE, lR] at h
  unfold cstackBase at h
  omega

public theorem routeWords33_conv31 {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {B : ℕ} {m m' : Mem (wordWidth 96 n)} {dst : Fin 10}
    (h : RouteWords33 ctx L j t p B m) (b1 : segBase n 28 ≤ B) (b2 : B + n ≤ segBase n 29)
    (F : FrameOn (conv31Writes n dst) m m') : RouteWords33 ctx L j t p B m' := by
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  exact routeWords33_frame h F (by omega) fun a h1 h2 w ↦ by
    have := conv31Writes_off28 w; omega

public theorem routeWords33_type31 {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {B : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : RouteWords33 ctx L j t p B m) (b1 : segBase n 28 ≤ B) (b2 : B + n ≤ segBase n 29)
    (F : FrameOn (type31Writes n) m m') : RouteWords33 ctx L j t p B m' := by
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  obtain ⟨lP, lL, sl1, sl2, lE, lR, -, -, l32, l37, l27, lV, -, -, big', room⟩ := c31_lay n 0
  have sv : regionBase n .sort ≤ regionBase n .views :=
    (Nat.le_add_right _ _).trans (regionBase_le (by simp [Region74.index]))
  refine routeWords33_frame h F (by omega) fun a h1 h2 w ↦ ?_
  unfold type31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at w
  rw [lR, l27, lV] at w
  rw [lV] at sv
  omega

public theorem selRoute33_of_routeWords33 {ctx : Section74Context n} {L : StaticData74 n}
    {j t : ℕ} {p : Fin L.count} {B : ℕ} {m : Mem (wordWidth 96 n)} {c : RouteClass33}
    (hc : c ≠ .zero) (h : RouteWords33 ctx L j t p B m)
    (c190 : Holds m ctl31ConvCenter (routeCode33 c)) (c191 : Holds m ctl33SelBase B)
    (b1 : segBase n 28 ≤ B) (b2 : B + n ≤ segBase n 29) :
    selRoute33 n ctx L p (routeSet33 ctx L j t p c) m :=
  ⟨j, t, c, B, hc, rfl, c190, c191, b1, b2, h⟩

end Frame

end BeyondImp033Classify

#print axioms BeyondImp033Classify.hdrBit33_eq
#print axioms BeyondImp033Classify.routeCode33_routeOfRows33
#print axioms BeyondImp033Classify.clsWord33_eq_route
#print axioms BeyondImp033Classify.cls33Body_spec
#print axioms BeyondImp033Classify.cls33Loop_spec
#print axioms BeyondImp033Classify.classify33_run
#print axioms BeyondImp033Classify.classify33_spec
#print axioms BeyondImp033Classify.routeWords33_frame
#print axioms BeyondImp033Classify.routeWords33_conv31
#print axioms BeyondImp033Classify.routeWords33_type31
#print axioms BeyondImp033Classify.selRoute33_of_routeWords33
