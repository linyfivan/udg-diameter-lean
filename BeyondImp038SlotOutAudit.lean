module

public import BeyondImp038DenseCallSpecAudit
public import BeyondImp038DenseRowsAudit
public import BeyondImp037DecodeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038SlotOut

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop BeyondImp037ConvMath BeyondImp037Decode
  BeyondImp038DenseTree BeyondImp038DenseRows BeyondImp038DenseCallSpec

variable {n : ℕ}

public theorem cumRows36_canon38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (v : Fin n) :
    CanonicalRuns (cumRows36 ctx L u j t p v) ∧
      ∀ x ∈ cumRows36 ctx L u j t p v, x.2 ≤ (pieceGround74 ctx L p).card := by
  unfold cumRows36 canonRow36
  by_cases ex : ∃ r, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) r
  · simp only [ex, ↓reduceDIte]
    exact ⟨ex.choose_spec.1, ex.choose_spec.2.1⟩
  · simp only [ex, ↓reduceDIte]
    exact ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩

public theorem targetRuns_range38 {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H i N : ℕ} (hi : i < 2 ^ H) (hN : ∀ r ∈ R i, r.2 ≤ N) :
    targetRuns R H (List.range N) i = R i := by
  obtain ⟨-, -, -, hc, hs, -, -⟩ := targetRuns_exact hR hi (List.range N)
  refine canonical_eq_of_runSet_eq hc (hR i) ?_
  rw [hs]
  ext x
  simp only [Finset.mem_coe, mem_listPos, atPos]
  by_cases hx : x < N
  · rw [List.getElem?_eq_getElem (by simpa using hx), List.getElem_range, Option.any_some]
    exact (inRuns_iff _ _).trans (by rfl)
  · rw [List.getElem?_eq_none (by simpa using hx)]
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr, h1, h2⟩
    exact hx (lt_of_lt_of_le h2 (hN r hr))

@[expose] public noncomputable def gR38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)
    (i : ℕ) : List (ℕ × ℕ) :=
  ((groupRows L p g).map (cumRows36 ctx L u j t p)).getD i []

public theorem gR38_canon (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) (i : ℕ) :
    CanonicalRuns (gR38 ctx L u j t p g i) ∧
      ∀ x ∈ gR38 ctx L u j t p g i, x.2 ≤ (pieceGround74 ctx L p).card := by
  unfold gR38
  by_cases hi : i < (groupRows L p g).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact cumRows36_canon38 ctx L u j t p _
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    exact ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩

public theorem gR38_pad (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) {i : ℕ}
    (hi : (groupRows L p g).length ≤ i) : gR38 ctx L u j t p g i = [] := by
  unfold gR38
  exact List.getD_eq_default _ _ (by simpa using hi)

public theorem tRows_gR38 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) {H : ℕ}
    (hm : (groupRows L p g).length ≤ 2 ^ H) :
    tRows (gR38 ctx L u j t p g) H (List.range (pieceGround74 ctx L p).card)
        (groupRows L p g).length =
      (groupRows L p g).map (cumRows36 ctx L u j t p) := by
  unfold tRows
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < (groupRows L p g).length := by simpa using h1
  rw [targetRuns_range38 (fun k ↦ (gR38_canon ctx L u j t p g k).1) (by omega)
    (gR38_canon ctx L u j t p g i).2]
  unfold gR38
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

@[expose] public def slW38 (n a : ℕ) : Prop :=
  a < 60 ∨ (slotBase74 n 8 ≤ a ∧ a < slotBase74 n 9)

@[expose] public def slTest38 : Stmt :=
  .seq (wordOpCells .add 56 43 54) (.seq (derefWordCell 56 0 56) (.seq (wordOpCells .eq 56 56 45)
  (.seq (wordOpCells .add 57 44 54) (.seq (derefWordCell 57 0 57) (.seq (wordOpCells .eq 57 57 59)
    (mulCells 56 56 57))))))

@[expose] public def slEmpty38 : Stmt := .seq (copyWordCell 4 19) (storeConstCell 0 20)

@[expose] public def slCopy38 : Stmt :=
  .seq (copyWordCell 24 6) (.seq (rowListLocate 0) (.seq (copyWordCell 1 19) (copyWordCell 0 20)))

@[expose] public def slBody38 : Stmt :=
  .seq (derefWordCell 48 0 54) (.seq (derefWordCell 50 0 55) (.seq slTest38
  (.seq (iteCell 55 slEmpty38 slCopy38) (.seq (rowListAppend 12)
  (.seq (wordOpCells .add 24 24 56) (.seq (addConstCell 48 48 1)
  (.seq (addConstCell 50 50 1) (subConstCell 47 47 1))))))))

@[expose] public def slSetup38 : Stmt :=
  .seq sc36Setup (.seq (bumpCell 43 40 41 5) (.seq (bumpCell 44 40 41 2)
  (.seq (copyWordCell 181 45) (.seq (storeConstCell 0 59) (.seq (copyWordCell 245 16)
  (.seq (copyWordCell 47 17) (.seq (rowListInit 12) (storeConstCell 0 24))))))))

@[expose] public def slotOut38 : Stmt := .seq slSetup38 (whileCell 47 slBody38)

public theorem sl_eval_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha hb, ss31_bitWord]
  simp

set_option maxHeartbeats 4000000 in

public theorem slTest38_spec {m : Mem (wordWidth 96 n)} {gb bb g gv bv v : ℕ}
    (hgv : gv ≤ n) (hg : g ≤ n) (hbv : bv ≤ n) (hv : v < n) (lo : 60 ≤ gb ∧ 60 ≤ bb)
    (hgb : gb + n < 2 ^ wordWidth 96 n) (hbb : bb + n < 2 ^ wordWidth 96 n)
    (c43 : Holds m 43 gb) (c44 : Holds m 44 bb) (c45 : Holds m 45 g) (c59 : Holds m 59 0)
    (c54 : Holds m 54 v) (rg : Holds m (gb + v) gv) (rb : Holds m (bb + v) bv) :
    MemSpec slTest38 m fun k m' ↦ Holds m' 56 (if gv = g ∧ bv = 0 then 1 else 0) ∧
      FrameOn (fun a ↦ 56 ≤ a ∧ a < 58) m m' ∧ k ≤ 49 := by
  have hbig := word_big n
  unfold Holds at c43 c44 c45 c59 c54 rg rb
  unfold slTest38
  mstep wordOpCells_spec (dst := 56) (r := BitVec.ofNat _ (gb + v)) (by cell_read)
    (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 56) (p := gb + v) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 56) (by cell_read) (by cell_read)
    (sl_eval_eq (a := gv) (b := g) (by omega) (by omega))
  mstep wordOpCells_spec (dst := 57) (r := BitVec.ofNat _ (bb + v)) (by cell_read)
    (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 57) (p := bb + v) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 57) (by cell_read) (by cell_read)
    (sl_eval_eq (a := bv) (b := 0) (by omega) (by omega))
  mlast mulCells_spec (dst := 56) (by cell_read) (by cell_read)
  refine ⟨?_, by vr_frame, by omega⟩
  have e : (if gv = g then 1 else 0) * (if bv = 0 then 1 else 0) =
      (if gv = g ∧ bv = 0 then 1 else 0) := by
    split_ifs <;> simp_all
  rw [← e]
  vr_val

public theorem slEmpty38_spec {m : Mem (wordWidth 96 n)} {S : ℕ} (c4 : Holds m 4 S) :
    MemSpec slEmpty38 m fun k m' ↦ Holds m' 19 S ∧ Holds m' 20 0 ∧
      FrameOn (fun a ↦ a = 19 ∨ a = 20) m m' ∧ k ≤ 7 := by
  have hbig := word_big n
  unfold Holds at c4
  unfold slEmpty38
  mstep copyWordCell_spec (dst := 19) (by cell_read)
  mlast storeConstCell_spec (k := 0) (dst := 20)
  exact ⟨by vr_read c4, by vr_val, by vr_frame, by omega⟩

public theorem slCopy38_spec {m : Mem (wordWidth 96 n)} {S K : ℕ} {rows : List (List (ℕ × ℕ))}
    (list : RowList74 m S rows) (hK : K < rows.length) (hS : 12 ≤ S)
    (c4 : Holds m 4 S) (c5 : Holds m 5 rows.length) (c24 : Holds m 24 K) :
    MemSpec slCopy38 m fun k m' ↦
      Holds m' 19 (S + rows.length + 1 + 3 * runsBefore rows K) ∧
      Holds m' 20 rows[K].length ∧
      FrameOn (fun a ↦ a < 2 ∨ a = 6 ∨ (9 ≤ a ∧ a < 12) ∨ a = 19 ∨ a = 20) m m' ∧ k ≤ 65 := by
  have hbig := word_big n
  unfold Holds at c4 c5 c24
  unfold slCopy38
  mstep copyWordCell_spec (dst := 6) (by cell_read)
  refine MemSpec.bind (rowListLocate_spec (C := 0) (b := S) (k := rows.length) (i := K)
    (by omega) (list.of_same (fun i fi l u ↦ by
      simp (disch := omega) only [cellUpdate_other])) hK
    (by simpa using (show _ from by cell_read)) (by simpa using (show _ from by cell_read))
    (by simpa using (show _ from by cell_read))) ?_
  rintro k₁ m₁ ⟨a0, a1, -, keep, same, -, hk₁⟩
  simp only [Nat.zero_add] at a1 same
  mstep copyWordCell_spec (dst := 19) a1
  mlast copyWordCell_spec (dst := 20) (by simpa using (show _ from by cell_read))
  refine ⟨by vr_read, by vr_read, ?_, by omega⟩
  refine FrameOn.update (FrameOn.update ?_ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (by omega) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  intro i fi wi
  by_cases h1 : i < 12
  · have h2 : 2 ≤ i ∧ i < 9 ∧ i ≠ 6 := by omega
    rw [same.read fi h2.1 h2.2.1]
    simp (disch := omega) only [cellUpdate_other]
  · rw [keep.read fi (by omega) (Or.inr (by omega))]
    simp (disch := omega) only [cellUpdate_other]

public abbrev slRows38 (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (U : Fin n → List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  L.pieceRows74 p (restr36 I U)

public structure SlHyp38 (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    (g : Fin L.G) (I : Finset (Fin n)) (U : Fin n → List (ℕ × ℕ)) (S : ℕ)
    (m₀ : Mem (wordWidth 96 n)) : Prop where
  st : Static74 m₀ ctx L
  words : BatchWords36 L p I m₀
  hIS : I ⊆ groupSites L p g
  src : RowList74 m₀ S ((groupRows L p g).map U)
  hS : slotBase74 n 9 ≤ S
  cap : (L.piece p).card + 1 + 3 * ∑ v ∈ I, (U v).length ≤ seg n

public structure SlInv38 (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G)
    (I : Finset (Fin n)) (U : Fin n → List (ℕ × ℕ)) (S : ℕ) (m₀ : Mem (wordWidth 96 n)) (d : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop where
  hd : d ≤ (L.piece p).card
  c47 : Holds m 47 ((L.piece p).card - d)
  c48 : Holds m 48 (regionBase n .staticData + stVec n 3 + (L.pieceStart p + d))
  c50 : Holds m 50 (lay36W n + (L.pieceStart p + d))
  c24 : Holds m 24 (ss31Cnt L (groupSites L p g) (L.pieceStart p + d))
  c43 : Holds m 43 (regionBase n .staticData + stVec n 5)
  c44 : Holds m 44 (regionBase n .staticData + stVec n 2)
  c45 : Holds m 45 g
  c59 : Holds m 59 0
  c4 : Holds m 4 S
  c5 : Holds m 5 (groupRows L p g).length
  c16 : Holds m 16 (slotBase74 n 8)
  c17 : Holds m 17 (L.piece p).card
  c18 : Holds m 18 d
  list : RowListBuild74 m (slotBase74 n 8) (L.piece p).card ((slRows38 L p I U).take d)
  fr : FrameOn (slW38 n) m₀ m

public theorem runsBefore_take38 (rows : List (List (ℕ × ℕ))) {d : ℕ} (hd : d ≤ rows.length) :
    runsBefore (rows.take d) (rows.take d).length = runsBefore rows d := by
  unfold runsBefore
  rw [List.take_take, List.length_take, Nat.min_eq_left hd, Nat.min_self]

public theorem slRows38_total {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) {I : Finset (Fin n)} (hIP : I ⊆ L.piece p)
    (U : Fin n → List (ℕ × ℕ)) :
    runsBefore (slRows38 L p I U) (slRows38 L p I U).length = ∑ v ∈ I, (U v).length := by
  rw [runsBefore_pieceRows74 hv p]
  exact sum_len_batch36 hIP (fun v _ hv ↦ by unfold restr36; simp [hv])
    (fun v hv ↦ by unfold restr36; simp [hv])

public theorem groupSites_sub_piece38 (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G) :
    groupSites L p g ⊆ L.piece p := fun _ h ↦ (Finset.mem_filter.1 h).1

public theorem slTest38_val {L : StaticData74 n} {p : Fin L.count} {g : Fin L.G} {v : Fin n}
    (hv : v ∈ L.piece p) :
    (if L.grpOf v = g ∧ L.bdIndexSucc v = 0 then 1 else 0) =
      (if v ∈ groupSites L p g then 1 else 0) := by
  have hp : L.pieceOf v = p := (L.mem_piece).1 hv
  have e : (L.grpOf v = g ∧ L.bdIndexSucc v = 0) ↔ v ∈ groupSites L p g := by
    rw [mem_groupSites]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hp, fun hb ↦ by have := (L.bdIndexSucc_pos_iff).2 hb; omega, h1⟩
    · rintro ⟨-, h2, h3⟩
      exact ⟨h3, L.bdIndexSucc_of_not_mem h2⟩
  by_cases h : v ∈ groupSites L p g
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (e.1 h')), ite_eq_right h]

set_option maxHeartbeats 8000000 in

public theorem slBody38_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {g : Fin L.G} {I : Finset (Fin n)} {U : Fin n → List (ℕ × ℕ)} {S d : ℕ}
    {m₀ m : Mem (wordWidth 96 n)} (H : SlHyp38 ctx L p g I U S m₀)
    (inv : SlInv38 L p g I U S m₀ d m) (hd : d < (L.piece p).card) :
    MemSpec slBody38 m fun k m' ↦ SlInv38 L p g I U S m₀ (d + 1) m' ∧
      k ≤ 50 * ((slRows38 L p I U).getD d []).length + 233 := by
  obtain ⟨-, c47, c48, c50, c24, c43, c44, c45, c59, c4, c5, c16, c17, c18, list, fr⟩ := inv
  have st := H.st
  obtain ⟨e8, e9, -, quad, low, fit, eS⟩ := acc36_lay n
  obtain ⟨eW, -, -, -, -, -, -, -, -, hseg, big37⟩ := lay36_facts n
  have hbig := word_big n
  obtain ⟨cN, bN, gN⟩ := st.sizes
  have PS := L.pieceStart_add_card_le p
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have e2 : stVec n 2 = 16 + 2 * (n + 1) := rfl
  have e3 : stVec n 3 = 16 + 3 * (n + 1) := rfl
  have e5 : stVec n 5 = 16 + 5 * (n + 1) := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  set ps := L.pieceStart p with hps
  set P := (L.piece p).card with hP
  set rows := slRows38 L p I U with hrows
  set b := slotBase74 n 8 with hb
  set SG := groupSites L p g with hSG
  set src := (groupRows L p g).map U with hsrc
  have hlen : rows.length = P := L.pieceRows74_length p _
  have hpos : ps + d < n := by omega
  set ii : Fin n := ⟨ps + d, hpos⟩ with hii
  set v := L.member ii with hvdef
  have hvP : v ∈ L.piece p := posRow36_member st.valid p hd hpos
  have hvn := v.isLt
  have hgv := (L.grpOf v).isLt
  have hgg := g.isLt
  have hbv := bdIndexSucc_le74 L v
  have hIP : I ⊆ L.piece p := H.hIS.trans (groupSites_sub_piece38 L p g)
  have hT := slRows38_total st.valid p hIP U
  rw [← hrows] at hT
  have cap := H.cap
  have hS := H.hS
  set T := ∑ v ∈ I, (U v).length with hTdef
  have rbS := runsBefore_succ (rows := rows) (i := d) (by omega)
  have rbM := runsBefore_mono (rows := rows) (show d + 1 ≤ rows.length by omega)
  have rbT := runsBefore_take38 rows (show d ≤ rows.length by omega)
  have tlen : (rows.take d).length = d := by rw [List.length_take]; omega
  have rowd : rows[d]'(by omega) = restr36 I U v := L.pieceRows74_getElem p _ _
  have getd : rows.getD d [] = rows[d]'(by omega) := by
    rw [List.getD_eq_getElem]

  have offS : ∀ a, 60 ≤ a → a < b → ¬ slW38 n a := fun a h1 h2 w ↦ by unfold slW38 at w; omega
  have offH : ∀ a, slotBase74 n 9 ≤ a → ¬ slW38 n a := fun a h1 w ↦ by unfold slW38 at w; omega
  have rm : Holds m (regionBase n .staticData + stVec n 3 + (ps + d)) v :=
    holds_frame fr (st.member ii) (by rw [sv]; omega) (offS _ (by rw [sv]; omega)
      (by rw [sv]; omega))
  have rsel : Holds m (lay36W n + (ps + d)) (if v ∈ I then 1 else 0) :=
    holds_frame fr (H.words ii hvP) (by omega) (offH _ (by omega))
  have rg : Holds m (regionBase n .staticData + stVec n 5 + v) (L.grpOf v) :=
    holds_frame fr (st.grpOf v) (by rw [sv]; omega) (offS _ (by rw [sv]; omega)
      (by rw [sv]; omega))
  have rb : Holds m (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v) :=
    holds_frame fr (st.bdIdx v) (by rw [sv]; omega) (offS _ (by rw [sv]; omega)
      (by rw [sv]; omega))
  have srcM : RowList74 m S src := rowList_frame fr H.src fun a l _ ↦ offH a (by omega)
  have srcFit := srcM.2.1
  unfold Holds at c47 c48 c50 c24 c43 c44 c45 c59 c4 c5 c16 c17 c18 rm rsel rg rb
  unfold slBody38
  mstep derefWordCell_spec (off := 0) (dst := 54)
    (p := regionBase n .staticData + stVec n 3 + (ps + d)) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 55) (p := lay36W n + (ps + d)) (by cell_read)
    (by cell_read)
  refine MemSpec.bind (slTest38_spec (gb := regionBase n .staticData + stVec n 5)
    (bb := regionBase n .staticData + stVec n 2) (g := g) (gv := L.grpOf v)
    (bv := L.bdIndexSucc v) (v := v) (by omega) (by omega) (by omega) hvn
    ⟨by rw [sv]; omega, by rw [sv]; omega⟩ (by rw [sv]; omega) (by rw [sv]; omega)
    (by vr_read c43) (by vr_read c44) (by vr_read c45) (by vr_read c59) (by vr_val)
    (by vr_read rg) (by vr_read rb)) ?_
  rintro k₂ m₂ ⟨t56, F₂, hk₂⟩
  simp only [Fin.val_inj] at t56
  rw [slTest38_val hvP, ← hSG] at t56
  have R2 : ∀ a x, a < 54 ∨ 58 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₂ a x :=
    fun a x h fa hh ↦ holds_frame F₂ (by
      simp (disch := omega) only [Holds, cellUpdate_other]; exact hh) fa (by omega)
  have F02 : FrameOn (fun a ↦ 54 ≤ a ∧ a < 58) m m₂ :=
    (FrameOn.update (FrameOn.update (FrameOn.refl _ m) (by omega) (by omega)) (by omega)
      (by omega)).trans (F₂.mono fun a h ↦ by omega)

  refine MemSpec.bind (Q₁ := fun k m₃ ↦ ∃ s : ℕ, Holds m₃ 19 s ∧
      Holds m₃ 20 (rows[d]'(by omega)).length ∧ RunPairWords m₃ s (rows[d]'(by omega)) ∧
      S ≤ s ∧ s + 3 * (rows[d]'(by omega)).length < 2 ^ wordWidth 96 n ∧
      FrameOn (fun a ↦ a < 2 ∨ a = 6 ∨ (9 ≤ a ∧ a < 12) ∨ a = 19 ∨ a = 20) m₂ m₃ ∧
      k ≤ 69) ?_ ?_
  · have r55 : Holds m₂ 55 (if v ∈ I then 1 else 0) := holds_frame F₂ (by vr_val) (by omega)
      (by omega)
    by_cases hI : v ∈ I
    · rw [ite_eq_left hI] at r55
      have hvS : v ∈ SG := H.hIS hI
      obtain ⟨hKl, hget⟩ := cs33_get_cnt L SG ii hvS
      have eG := cs33_groupSites_getElem38 st.valid p g _ hKl
      have hK : ss31Cnt L SG (ps + d) < src.length := by
        rw [hsrc, List.length_map, ← cs33_groupSites_eq_groupRows38 st.valid p g]; exact hKl
      have erow : src[ss31Cnt L SG (ps + d)]'hK = rows[d]'(by omega) := by
        rw [rowd]
        unfold restr36
        rw [ite_eq_left hI]
        simp only [hsrc, List.getElem_map]
        rw [← eG]
        exact congrArg U hget
      refine MemSpec.iteCell_nonzero r55 (one_ne_zero_word (by omega)) ?_
      refine MemSpec.mono (slCopy38_spec (m := m₂) (S := S) (K := ss31Cnt L SG (ps + d))
        (rows := src) (rowList_frame F02 srcM fun a l _ w ↦ by omega) hK (by omega)
        (R2 4 S (by omega) (by omega) c4) (by rw [List.length_map]; exact R2 5 _ (by omega) (by omega) c5) (R2 24 _ (by omega) (by omega) c24)) ?_
      rintro k₃ m₃ ⟨d19, d20, F₃, hk₃⟩
      have rbK := runsBefore_succ (rows := src) (i := ss31Cnt L SG (ps + d)) hK
      have rbK2 := runsBefore_mono (rows := src)
        (show ss31Cnt L SG (ps + d) + 1 ≤ src.length by omega)
      have wordsK := srcM.row hK
      refine ⟨_, d19, by rw [← erow]; exact d20, ?_, by omega, ?_, F₃, by omega⟩
      · rw [← erow]
        refine runPairWords_of_same wordsK (fun i fi l u ↦ ?_) (by omega)
        have F23 : FrameOn (fun a ↦ a < 60) m m₃ :=
          (F02.mono fun a h ↦ by omega).trans (F₃.mono fun a h ↦ by omega)
        exact F23 i fi (by omega)
      · rw [← erow]; omega
    · rw [ite_eq_right hI] at r55
      have erow : rows[d]'(by omega) = [] := by rw [rowd]; unfold restr36; rw [ite_eq_right hI]
      refine MemSpec.iteCell_zero r55 ?_
      refine MemSpec.mono (slEmpty38_spec (R2 4 S (by omega) (by omega) c4)) ?_
      rintro k₃ m₃ ⟨d19, d20, F₃, hk₃⟩
      refine ⟨S, d19, by rw [erow]; exact d20, by rw [erow]; trivial, le_rfl,
        by rw [erow, List.length_nil]; omega, F₃.mono fun a h ↦ by omega, by omega⟩
  rintro k₃ m₃ ⟨s, d19, d20, words, hsS, sFit, F₃, hk₃⟩
  have F03 : FrameOn (fun a ↦ a < 60) m m₃ := (F02.mono fun a h ↦ by omega).trans
    (F₃.mono fun a h ↦ by omega)
  have R3 : ∀ a x, (12 ≤ a ∧ a < 19) ∨ (21 ≤ a ∧ a < 54) ∨ 58 ≤ a →
      a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₃ a x :=
    fun a x h fa hh ↦ holds_frame F₃ (R2 a x (by omega) fa hh) fa (by omega)
  have list₃ : RowListBuild74 m₃ b P (rows.take d) :=
    list.of_same (F03.same fun a l u w ↦ by omega)
  refine MemSpec.bind (rowListAppend_spec_above (C := 12) (b := b) (k := P) (s := s)
    (rows := rows.take d) (row := rows[d]'(by omega)) (by omega)
    (by rw [rbT]; omega) (by omega) sFit list₃ words
    (R3 16 b (by omega) (by omega) c16) (R3 17 P (by omega) (by omega) c17)
    (by rw [tlen]; exact R3 18 d (by omega) (by omega) c18) d19 d20) ?_
  rintro k₄ m₄ ⟨list₄, -, a16, a17, a18, -, -, keep₄, same₄, hk₄⟩
  rw [rbT] at keep₄
  rw [tlen] at a18 keep₄
  have F34 : FrameOn (fun a ↦ (12 ≤ a ∧ a < 24) ∨
      (b + d + 1 ≤ a ∧ a < b + P + 1 + 3 * (runsBefore rows d + (rows[d]'(by omega)).length)))
      m₃ m₄ := acc36_frame_of keep₄ same₄ fun i h ↦ h
  have R4 : ∀ a x, a < 12 ∨ (24 ≤ a ∧ a < 60) → Holds m₃ a x → Holds m₄ a x :=
    fun a x h hh ↦ holds_frame F34 hh (by omega) (by omega)
  have g24 := R4 24 _ (by omega) (R3 24 _ (by omega) (by omega) c24)
  have g56 := R4 56 _ (by omega) (holds_frame F₃ t56 (by omega) (by omega))
  have g48 := R4 48 _ (by omega) (R3 48 _ (by omega) (by omega) c48)
  have g50 := R4 50 _ (by omega) (R3 50 _ (by omega) (by omega) c50)
  have g47 := R4 47 _ (by omega) (R3 47 _ (by omega) (by omega) c47)
  have g43 := R4 43 _ (by omega) (R3 43 _ (by omega) (by omega) c43)
  have g44 := R4 44 _ (by omega) (R3 44 _ (by omega) (by omega) c44)
  have g45 := R4 45 _ (by omega) (R3 45 _ (by omega) (by omega) c45)
  have g59 := R4 59 _ (by omega) (R3 59 _ (by omega) (by omega) c59)
  have g4 := R4 4 _ (by omega) (holds_frame F₃ (R2 4 _ (by omega) (by omega) c4) (by omega)
    (by omega))
  have g5 := R4 5 _ (by omega) (holds_frame F₃ (R2 5 _ (by omega) (by omega) c5) (by omega)
    (by omega))
  have hsel1 : (if v ∈ SG then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have ecnt : ss31Cnt L SG (ps + (d + 1)) =
      ss31Cnt L SG (ps + d) + (if v ∈ SG then 1 else 0) := by
    rw [show ps + (d + 1) = ps + d + 1 by omega, ss31Cnt_succ L SG (ps + d) hpos]
  have cntLe : ss31Cnt L SG (ps + (d + 1)) ≤ n := by
    unfold ss31Cnt
    exact (Finset.card_filter_le _ _).trans ((Finset.card_le_univ _).trans (by simp))
  unfold Holds at g24 g56 g48 g50 g47 g43 g44 g45 g59 g4 g5
  mstep wordOpCells_spec (dst := 24) (a := BitVec.ofNat _ (ss31Cnt L SG (ps + d)))
    (b := BitVec.ofNat _ (if v ∈ SG then 1 else 0))
    (r := BitVec.ofNat _ (ss31Cnt L SG (ps + (d + 1)))) g24 g56
    (by rw [evalWordBinary, ecnt]; simp [BitVec.ofNat_add])
  mstep addConstCell_spec (dst := 48) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 50) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 47) (k := 1) (by cell_read)) ?_
  rintro c m' ⟨rfl, hm'⟩
  have F4' : FrameOn (fun a ↦ a = 24 ∨ a = 48 ∨ a = 50 ∨ a = 47) m₄ m' := by rw [hm']; vr_frame
  subst hm'
  have takeS : rows.take (d + 1) = rows.take d ++ [rows[d]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  refine ⟨⟨by omega, by vr_val, ?_, ?_, by vr_read, by vr_read g43, by vr_read g44,
    by vr_read g45, by vr_read g59, by vr_read g4, by vr_read g5, by vr_read a16,
    by vr_read a17, by vr_read a18, ?_, ?_⟩, ?_⟩
  · vr_val
  · vr_val
  · rw [takeS]
    exact list₄.of_same (F4'.same fun a l u w ↦ by omega)
  · refine fr.trans ((F03.mono fun a h ↦ ?_).trans ((F34.mono fun a h ↦ ?_).trans
      (F4'.mono fun a h ↦ ?_))) <;> (unfold slW38; omega)
  · rw [getd]
    omega

set_option maxHeartbeats 4000000 in

public theorem slSetup38_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {g : Fin L.G} {I : Finset (Fin n)} {U : Fin n → List (ℕ × ℕ)} {S : ℕ}
    {m : Mem (wordWidth 96 n)} (H : SlHyp38 ctx L p g I U S m) (dx : Dir31Extra m n)
    (c178 : Holds m 178 p) (c181 : Holds m 181 g) (c4 : Holds m 4 S)
    (c5 : Holds m 5 (groupRows L p g).length) :
    MemSpec slSetup38 m fun k m' ↦ SlInv38 L p g I U S m 0 m' ∧ k ≤ 220 := by
  have st := H.st
  obtain ⟨e8, e9, -, quad, low, fit, eS⟩ := acc36_lay n
  have hbig := word_big n
  obtain ⟨-, -, c245, -, -, -, Pn⟩ := acc36_cells st p
  have PS := L.pieceStart_add_card_le p
  have e2 : stVec n 2 = 16 + 2 * (n + 1) := rfl
  have e5 : stVec n 5 = 16 + 5 * (n + 1) := rfl
  set P := (L.piece p).card with hP
  set b := slotBase74 n 8 with hb
  have hg := g.isLt
  obtain ⟨-, -, gN⟩ := st.sizes
  have z0 := (ss33Cnt_block L st.valid (groupSites_sub_piece38 L p g)).1
  unfold slSetup38
  refine MemSpec.bind (sc36Setup_spec st dx c178) ?_
  rintro k₁ m₁ ⟨a40, a41, a47, a48, -, a50, -, -, -, F₁, hk₁⟩
  have R1 : ∀ a x, a < 40 ∨ 60 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₁ a x :=
    fun a x h fa hh ↦ holds_frame F₁ hh fa (by omega)
  have b181 := R1 181 _ (by omega) (by omega) c181
  have b245 := R1 245 _ (by omega) (by omega) c245
  have b4 := R1 4 _ (by omega) (by omega) c4
  have b5 := R1 5 _ (by omega) (by omega) c5
  unfold Holds at a40 a41 a47 a48 a50 b181 b245 b4 b5
  mstep bumpCell_spec (mult := 5) (dst := 43) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 44) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 45) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 59)
  mstep copyWordCell_spec (dst := 16) (by cell_read)
  mstep copyWordCell_spec (dst := 17) (by cell_read)
  refine MemSpec.bind (rowListInit_spec (C := 12) (b := b) (k := P) (by omega) (by omega)
    (by cell_read) (by cell_read)) ?_
  rintro k₂ m₂ ⟨l₂, a16, a17, a18, keep₂, same₂, hk₂⟩
  have F₂ : FrameOn (fun a ↦ (12 ≤ a ∧ a < 24) ∨ (b ≤ a ∧ a < b + 1)) _ m₂ :=
    acc36_frame_of keep₂ same₂ fun i h ↦ h
  have R2 : ∀ a x, a < 12 ∨ (24 ≤ a ∧ a < 60) → Holds _ a x → Holds m₂ a x :=
    fun a x h hh ↦ holds_frame F₂ hh (by omega) (by omega)
  have g43 := R2 43 (regionBase n .staticData + stVec n 5) (by omega) (by rw [e5]; vr_val)
  have g44 := R2 44 (regionBase n .staticData + stVec n 2) (by omega) (by rw [e2]; vr_val)
  have g45 := R2 45 g (by omega) (by vr_read b181)
  have g59 := R2 59 0 (by omega) (by vr_val)
  have g47 := R2 47 P (by omega) (by vr_read a47)
  have g48 := R2 48 _ (by omega) (by vr_read a48)
  have g50 := R2 50 _ (by omega) (by vr_read a50)
  have g4 := R2 4 S (by omega) (by vr_read b4)
  have g5 := R2 5 _ (by omega) (by vr_read b5)
  unfold Holds at g43 g44 g45 g59 g47 g48 g50 g4 g5
  simp only [Nat.reduceAdd] at a16 a17 a18
  refine MemSpec.mono (storeConstCell_spec (k := 0) (dst := 24)) ?_
  rintro c m' ⟨rfl, hm'⟩
  have F₃ : FrameOn (fun a ↦ a = 24) m₂ m' := by rw [hm']; vr_frame
  subst hm'
  refine ⟨⟨by omega, by vr_read g47, by vr_read g48, by vr_read g50, ?_, by vr_read g43,
    by vr_read g44, by vr_read g45, by vr_read g59, by vr_read g4, by vr_read g5,
    by vr_read a16, by vr_read a17, by vr_read a18, ?_, ?_⟩, by omega⟩
  · rw [Nat.add_zero, z0]; vr_val
  · rw [List.take_zero]
    exact l₂.of_same (F₃.same fun a l u w ↦ by omega)
  · refine (F₁.mono fun a h ↦ ?_).trans ((FrameOn.refl (slW38 n) _).trans ?_)
    · unfold slW38; omega
    · refine FrameOn.trans ?_ ((F₂.mono fun a h ↦ ?_).trans (F₃.mono fun a h ↦ ?_))
      · refine FrameOn.mono (W := fun a ↦ a < 60) ?_ fun a h ↦ Or.inl h
        vr_frame
      · unfold slW38; omega
      · unfold slW38; omega

set_option maxHeartbeats 4000000 in

public theorem slotOut38_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {g : Fin L.G} {I : Finset (Fin n)} {U : Fin n → List (ℕ × ℕ)} {S : ℕ}
    {m : Mem (wordWidth 96 n)} (H : SlHyp38 ctx L p g I U S m) (dx : Dir31Extra m n)
    (c178 : Holds m 178 p) (c181 : Holds m 181 g) (c4 : Holds m 4 S)
    (c5 : Holds m 5 (groupRows L p g).length) :
    MemSpec slotOut38 m fun k m' ↦
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p (restr36 I U)) ∧
      FrameOn (slW38 n) m m' ∧
      k ≤ 50 * ∑ v ∈ I, (U v).length + 250 * (L.piece p).card + 223 := by
  have st := H.st
  have hbig := word_big n
  have hIP : I ⊆ L.piece p := H.hIS.trans (groupSites_sub_piece38 L p g)
  have hT := slRows38_total st.valid p hIP U
  set rows := slRows38 L p I U with hrows
  set P := (L.piece p).card with hP
  set T := ∑ v ∈ I, (U v).length with hTdef
  have hlen : rows.length = P := L.pieceRows74_length p _
  have Pn : P ≤ n := (Finset.card_le_univ _).trans (by simp)
  unfold slotOut38
  refine MemSpec.bind (slSetup38_spec H dx c178 c181 c4 c5) ?_
  rintro k₁ m₁ ⟨inv₀, hk₁⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) (SlInv38 L p g I U S m)
    (fun d ↦ P - d) (fun d ↦ 50 * (T - runsBefore rows d) + 250 * (P - d)) (by omega)
    (fun d m' h ↦ ⟨_, h.c47⟩) ?_ inv₀) ?_
  · intro d m' v hI hv hz
    have hd : d < P := by
      by_contra hc
      have e : P - d = 0 := by omega
      have := hI.c47
      unfold Holds at this
      rw [e, hv] at this
      exact hz (by simpa using (Value.word.inj (Option.some.inj this)))
    refine MemSpec.mono (slBody38_spec H hI hd) ?_
    rintro k m'' ⟨inv', hk⟩
    have rbS := runsBefore_succ (rows := rows) (i := d) (by omega)
    have rbM := runsBefore_mono (rows := rows) (show d + 1 ≤ rows.length by omega)
    have getd : rows.getD d [] = rows[d]'(by omega) := by rw [List.getD_eq_getElem]
    rw [getd] at hk
    refine ⟨d + 1, inv', by omega, ?_⟩
    rw [hlen] at rbM
    have : runsBefore rows P = T := by rw [← hlen]; exact hT
    omega
  · rintro k m' ⟨d, inv, h0, hk⟩
    have hdP : d = P := by
      have hd := inv.hd
      have := inv.c47
      unfold Holds at this
      rw [this] at h0
      have e := Value.word.inj (Option.some.inj h0)
      by_contra hne
      exact ofNat_word_ne_zero (show 0 < P - d by omega) (by omega) e
    have list := inv.list
    rw [hdP, ← hlen, List.take_length] at list
    refine ⟨show RowListBuild74 m' _ rows.length rows from by rw [hlen]; exact list, inv.fr, ?_⟩
    rw [runsBefore_zero] at hk
    omega

public theorem slW38_batch36 {a : ℕ} (h : slW38 n a) : batch36Writes n a := by
  obtain ⟨e8, e9, -⟩ := acc36_lay n
  rcases h with h | h
  · exact Or.inr (Or.inl (by unfold build33Writes; exact Or.inl (by omega)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    unfold conv31Writes
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))

public theorem slW38_dense {t g a : ℕ} (h : slW38 n a) : denseUnionWrites38 n t g a :=
  Or.inl (slW38_batch36 h)

public theorem slCap38_cum (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n)) :
    (L.piece p).card + 1 + 3 * ∑ v ∈ I, (cumRows36 ctx L u j t p v).length ≤ seg n := by
  obtain ⟨-, -, -, quad, low, -, -⟩ := acc36_lay n
  have hN : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hP : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hI : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have row : ∀ v ∈ I, (cumRows36 ctx L u j t p v).length ≤ n := fun v _ ↦ by
    have c := cumRows36_canon38 ctx L u j t p v
    have := canonicalRuns_length_le c.1 c.2
    omega
  have hs : ∑ v ∈ I, (cumRows36 ctx L u j t p v).length ≤ n * n := by
    calc ∑ v ∈ I, (cumRows36 ctx L u j t p v).length ≤ ∑ _v ∈ I, n := Finset.sum_le_sum row
      _ = I.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ hI
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  omega

set_option maxHeartbeats 1000000 in

public theorem slotOut38_target_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {g : Fin L.G}
    {H S : ℕ} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (c178 : Holds m 178 p) (c181 : Holds m 181 g)
    (scan : ScanOut36 L p (hB38 ctx L j t p g) m)
    (hm : (groupRows L p g).length ≤ 2 ^ H)
    (src : RowList74 m S (tRows (gR38 ctx L u j t p g) H
      (List.range (pieceGround74 ctx L p).card) (groupRows L p g).length))
    (hS : slotBase74 n 9 ≤ S) (c4 : Holds m 4 S) (c5 : Holds m 5 (groupRows L p g).length) :
    MemSpec slotOut38 m fun k m' ↦
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hB38 ctx L j t p g) (cumRows36 ctx L u j t p))) ∧
      FrameOn (slW38 n) m m' ∧ FrameOn (denseUnionWrites38 n t g) m m' ∧
      k ≤ 50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
        250 * (L.piece p).card + 223 := by
  rw [tRows_gR38 ctx L u j t p g hm] at src
  refine MemSpec.mono (slotOut38_spec ⟨st, scan.1, hB38_sub_groupSites ctx L j t p g, src, hS,
    slCap38_cum ctx L u j t p _⟩ dx c178 c181 c4 c5) ?_
  rintro k m' ⟨l8, F, hk⟩
  exact ⟨l8, F, F.mono fun a h ↦ slW38_dense h, hk⟩

public theorem slOut38_length (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (U : Fin n → List (ℕ × ℕ)) : (L.pieceRows74 p (restr36 I U)).length = (L.piece p).card :=
  L.pieceRows74_length p _

public theorem slOut38_huOff (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n)) :
    ∀ v ∈ L.piece p, v ∉ I → restr36 I (cumRows36 ctx L u j t p) v = [] := fun v _ hv ↦ by
  unfold restr36; simp [hv]

public theorem slOut38_huCanon (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n)) :
    ∀ v ∈ L.piece p, CanonicalRuns (restr36 I (cumRows36 ctx L u j t p) v) ∧
      ∀ x ∈ restr36 I (cumRows36 ctx L u j t p) v, x.2 ≤ (pieceGround74 ctx L p).card := by
  intro v _
  unfold restr36
  split_ifs
  · exact cumRows36_canon38 ctx L u j t p v
  · exact ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩

public theorem slOut38_hu (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n))
    (ex : ∀ v ∈ I, ∃ r, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) r) :
    ∀ v ∈ I, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
      (restr36 I (cumRows36 ctx L u j t p) v) := by
  intro v hv
  obtain ⟨r, hr⟩ := ex v hv
  unfold restr36
  rw [ite_eq_left hv]
  unfold cumRows36
  rw [canonRow36_eq hr]
  exact hr

public theorem slotOut38_realFree : slotOut38.RealFree = true := by decide

public theorem slotOut38_safe (Ucat : Catalogue (wordWidth 96 n)) {ctx : Section74Context n}
    {L : StaticData74 n} {p : Fin L.count} {g : Fin L.G} {I : Finset (Fin n)}
    {U : Fin n → List (ℕ × ℕ)} {S : ℕ} {m : Mem (wordWidth 96 n)}
    (H : SlHyp38 ctx L p g I U S m) (dx : Dir31Extra m n) (c178 : Holds m 178 p)
    (c181 : Holds m 181 g) (c4 : Holds m 4 S) (c5 : Holds m 5 (groupRows L p g).length) :
    SafeAtG Ucat slotOut38 m :=
  SafeAtG.of_realFree_memSpec slotOut38_realFree (slotOut38_spec H dx c178 c181 c4 c5)

public theorem targetRuns_range38_example :
    targetRuns (fun i ↦ if i = 0 then [(1, 3)] else []) 1 (List.range 4) 0 = [(1, 3)] := by
  have hR : ∀ i, CanonicalRuns ((fun i ↦ if i = 0 then [(1, 3)] else []) i) := by
    intro i
    by_cases h : i = 0
    · simp only [h, ite_true]
      exact ⟨by simp, by simp⟩
    · simp only [h, ite_false]
      exact ⟨by simp, List.Pairwise.nil⟩
  rw [targetRuns_range38 hR (by norm_num) (by simp)]
  rfl

end BeyondImp038SlotOut

#print axioms BeyondImp038SlotOut.cumRows36_canon38
#print axioms BeyondImp038SlotOut.targetRuns_range38
#print axioms BeyondImp038SlotOut.tRows_gR38
#print axioms BeyondImp038SlotOut.gR38_canon
#print axioms BeyondImp038SlotOut.gR38_pad
#print axioms BeyondImp038SlotOut.slTest38_spec
#print axioms BeyondImp038SlotOut.slEmpty38_spec
#print axioms BeyondImp038SlotOut.slCopy38_spec
#print axioms BeyondImp038SlotOut.slBody38_spec
#print axioms BeyondImp038SlotOut.slSetup38_spec
#print axioms BeyondImp038SlotOut.slotOut38_spec
#print axioms BeyondImp038SlotOut.slW38_batch36
#print axioms BeyondImp038SlotOut.slW38_dense
#print axioms BeyondImp038SlotOut.slCap38_cum
#print axioms BeyondImp038SlotOut.slotOut38_target_spec
#print axioms BeyondImp038SlotOut.slOut38_length
#print axioms BeyondImp038SlotOut.slOut38_huOff
#print axioms BeyondImp038SlotOut.slOut38_huCanon
#print axioms BeyondImp038SlotOut.slOut38_hu
#print axioms BeyondImp038SlotOut.slotOut38_realFree
#print axioms BeyondImp038SlotOut.slotOut38_safe
#print axioms BeyondImp038SlotOut.targetRuns_range38_example
