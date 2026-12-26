module

public import BeyondImp035SelAudit
public import BeyondImp035Conv31Audit
public import Imp12ConvInvRamAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Select

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp033Sel BeyondImp035Partition BeyondImp035Conv31

section Addr

variable {n : ℕ}

@[expose] public def sd37 (n : ℕ) : ℕ := cwTb n

public theorem sd37_facts (n : ℕ) :
    sd37 n = segBase n 31 + 73 * (2 * n + 1) ∧ sd37 n = 31 * seg n + 73 * (2 * n + 1) ∧
    sd37 n = repIdBase31 n 73 ∧ segBase n 29 ≤ sd37 n ∧ sd37 n + 2 * n + 2 ≤ segBase n 32 ∧
    sd37 n + 2 * n + 2 < 2 ^ wordWidth 96 n := by
  obtain ⟨-, -, -, -, -, lR, lTb, -, l32, -, -, -, -, -, big, room⟩ := c31_lay n 0
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have eS : sd37 n = cwTb n := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

public theorem sd37_writes (n : ℕ) (dst : Fin 10) {a : ℕ} (h1 : sd37 n ≤ a)
    (h2 : a < sd37 n + 2 * n + 2) :
    conv31Writes n dst a ∧ c31SelW n a ∧ ¬ (segBase n 31 ≤ a ∧ a < cwTb n) := by
  obtain ⟨-, -, eR, -, l1, l2⟩ := sd37_facts n
  have eS : sd37 n = cwTb n := rfl
  refine ⟨?_, ?_, by omega⟩
  · unfold conv31Writes; omega
  · unfold c31SelW; omega

public theorem c31SelW_repid (n : ℕ) {a : ℕ} (h : c31SelW n a) :
    ¬ (segBase n 31 ≤ a ∧ a < cwTb n) := by
  obtain ⟨-, lL, -, -, -, lR, lTb, -, -, -, -, -, -, -, -, room⟩ := c31_lay n 0
  have e31 : segBase n 31 = 31 * seg n := rfl
  have q := low_le_seg n
  unfold c31SelW cstackBase at h
  omega

end Addr

section SelAddr

variable {n : ℕ}

private theorem s37_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

@[expose] public def ss37SelAddr : Stmt :=
  .seq (storeConstCell 31 86) (.seq (mulCells 80 86 195) (.seq (wordOpCells .add 81 193 193)
  (.seq (addConstCell 81 81 1) (.seq (storeConstCell 73 86) (.seq (mulCells 85 86 81)
  (.seq (wordOpCells .add 89 80 85)
  (.seq (copyWordCell 236 31) (.seq (copyWordCell 47 256) (.seq (copyWordCell 175 264)
  (.seq (bumpCell 265 235 193 3) (.seq (addConstCell 265 265 1) (.seq (copyWordCell 175 270)
  (.seq (bumpCell 271 235 193 2) (.seq (copyWordCell 44 48)
  (.seq (copyWordCell 45 49) (.seq (copyWordCell 187 67) (.seq (copyWordCell 236 65)
  (.seq (copyWordCell 89 73) (.seq (wordOpCells .add 71 187 44)
    (addConstCell 71 71 1))))))))))))))))))))

public theorem ss37SelAddr_spec {M K PS N S0 P LG : ℕ} {m : Mem (wordWidth 96 n)}
    (c47 : Holds m 47 M) (c44 : Holds m 44 K) (c45 : Holds m 45 PS) (c175 : Holds m 175 N)
    (c187 : Holds m 187 S0) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 P) (c236 : Holds m 236 LG) :
    MemSpec ss37SelAddr m fun k m' ↦
      Holds m' 31 LG ∧ Holds m' 256 M ∧ Holds m' (256 + 8) N ∧
      Holds m' (256 + 9) (P + 3 * n + 1) ∧ Holds m' (256 + 14) N ∧
      Holds m' (256 + 15) (P + 2 * n) ∧
      Holds m' 48 K ∧ Holds m' 49 PS ∧ Holds m' 67 S0 ∧ Holds m' 65 LG ∧
      Holds m' 73 (sd37 n) ∧ Holds m' 71 (S0 + K + 1) ∧
      FrameOn (fun a ↦ a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) m m' ∧ k ≤ 200 := by
  have hb := word_big n
  have q512 := quadratic_le_seg n
  have hb2 : 2048 < 2 ^ wordWidth 96 n := by
    have := regionBase_lt n .input
    have e : regionBase n .input = 1 * seg n := by simp [regionBase, segBase, Region74.index]
    nlinarith
  unfold Holds at c47 c44 c45 c175 c187 c193 c195 c235 c236
  unfold ss37SelAddr
  mstep storeConstCell_spec (k := 31) (dst := 86)
  mstep mulCells_spec (dst := 80) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 81) (by cell_read) (by cell_read) s37_eval_add
  mstep addConstCell_spec (dst := 81) (k := 1) (by cell_read)
  mstep storeConstCell_spec (k := 73) (dst := 86)
  mstep mulCells_spec (dst := 85) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 89) (by cell_read) (by cell_read) s37_eval_add
  mstep copyWordCell_spec (dst := 31) (by cell_read)
  mstep copyWordCell_spec (dst := 256) (by cell_read)
  mstep copyWordCell_spec (dst := 264) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 265) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 265) (k := 1) (by cell_read)
  mstep copyWordCell_spec (dst := 270) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 271) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 48) (by cell_read)
  mstep copyWordCell_spec (dst := 49) (by cell_read)
  mstep copyWordCell_spec (dst := 67) (by cell_read)
  mstep copyWordCell_spec (dst := 65) (by cell_read)
  mstep copyWordCell_spec (dst := 73) (by cell_read)
  mstep wordOpCells_spec (dst := 71) (by cell_read) (by cell_read) s37_eval_add
  mlast addConstCell_spec (dst := 71) (k := 1) (by cell_read)
  have eSD : 31 * seg n + 73 * (n + n + 1) = sd37 n := by
    rw [(sd37_facts n).2.1]; ring
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by rw [← eSD]; cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

end SelAddr

section Sel

variable {n : ℕ}

@[expose] public def select37 : Stmt :=
  .seq ss31SelSetup (.seq ss33Count (.seq ss37SelAddr (whileCell 48 ss33SelBody)))

@[expose] public def Select37Out (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (Ssrc N : ℕ) (m' : Mem (wordWidth 96 n)) : Prop :=
  Holds m' 31 (regionBase n .leg) ∧
  (∀ t (ht : t < (cs33 L I).length),
    Holds m' (regionBase n .leg + t) ((cs33 L I)[t] : ℕ) ∧
    Holds m' (sd37 n + 2 * t) (ss31Ptr L p rowIn Ssrc (cs33 L I)[t]) ∧
    Holds m' (sd37 n + 2 * t + 1) (rowIn (cs33 L I)[t]).length ∧
    RunPairWords m' (ss31Ptr L p rowIn Ssrc (cs33 L I)[t]) (rowIn (cs33 L I)[t]) ∧
    256 + 213 ≤ ss31Ptr L p rowIn Ssrc (cs33 L I)[t] ∧
    ss31Ptr L p rowIn Ssrc (cs33 L I)[t] + 3 * (rowIn (cs33 L I)[t]).length ≤
      Ssrc + rowListCells (L.pieceRows74 p rowIn) ∧
    ss31Ptr L p rowIn Ssrc (cs33 L I)[t] + 3 * (rowIn (cs33 L I)[t]).length ≤ cwTb n) ∧
  Holds m' 256 (cs33 L I).length ∧
  Holds m' (256 + 8) N ∧ Holds m' (256 + 9) (regionBase n .piece + 3 * n + 1) ∧
  Holds m' (256 + 14) N ∧ Holds m' (256 + 15) (regionBase n .piece + 2 * n)

public theorem select37_spec {ctx : Section74Context n} {L : StaticData74 n}
    {I : Finset (Fin n)} {p : Fin L.count} {src : Region74} {Ssrc : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hIP : I ⊆ L.piece p) (st : Static74 m ctx L)
    (hsv : regionBase n .views + seg n ≤ regionBase n src)
    (srcTop : regionBase n src + seg n ≤ segBase n 27)
    (srcLeg : regionBase n src + seg n ≤ regionBase n .leg ∨
      regionBase n .leg + seg n ≤ regionBase n src)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn)) (sel : selWords33 n ctx L p I m)
    (c178 : Holds m ctl74Piece p) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card) :
    MemSpec select37 m fun k m' ↦
      Select37Out L p I rowIn Ssrc (pieceGround74 ctx L p).card m' ∧
      FrameOn (c31SelW n) m m' ∧ k ≤ 308 * n + 400 := by
  obtain ⟨B, c, sw⟩ := sel
  have hv := st.valid
  have hM : (cs33 L I).length ≤ n := by
    simpa using (cs33_nodup L I).length_le_card
  obtain ⟨lP, lL, -, -, -, lR, lTb, -, l32, -, l27, lV, lB, -, big, room⟩ := c31_lay n 0
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have hlen := L.pieceRows74_length p rowIn
  have hcells : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowIn) := by
    unfold rowListCells; rw [hlen]; omega
  have eSD : sd37 n = 31 * seg n + 73 * (2 * n + 1) := (sd37_facts n).2.1
  obtain ⟨dN0, -, dS0, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 195 (seg n) := dS0
  have dP : Holds m 235 (regionBase n .piece) := dB .piece
  have dL : Holds m 236 (regionBase n .leg) := dB .leg
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have sdv : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]

  unfold select37
  refine MemSpec.bind (ss31SelSetup_spec st c178) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, F₁, hk₁⟩
  have stat₁ : Ss33Stat L p I B c m₁ := by
    refine ⟨c40, fun j ↦ ?_, sw.frame F₁ fun a h ↦ by omega⟩
    have := j.isLt
    exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
      (by unfold stVec; omega)

  refine MemSpec.bind (ss33Count_spec hv hIP stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t12 : ∀ {a v : ℕ}, Holds m a v → ¬ (40 ≤ a ∧ a < 60) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦
    holds_frame F₂ (holds_frame F₁ h fa wa) fa (by omega)

  refine MemSpec.bind (ss37SelAddr_spec c47 (holds_frame F₂ c44 (by omega) (by omega))
    (holds_frame F₂ c45 (by omega) (by omega)) (t12 c175 (by decide) (by omega))
    (t12 c187 (by decide) (by omega))
    (t12 dN (by decide) (by omega)) (t12 dS (by decide) (by omega))
    (t12 dP (by decide) (by omega)) (t12 dL (by decide) (by omega))) ?_
  rintro k₃ m₃ ⟨c31, p256, p264, p265, p270, p271, c48, c49, c67, c65, c73, c71, F₃, hk₃⟩
  have st₃ : Ss33Stat L p I B c m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega
  have offSrc : ∀ i, regionBase n src ≤ i → i < regionBase n src + seg n →
      ¬ (40 ≤ i ∧ i < 60) ∧ ¬ (47 ≤ i ∧ i < 58) ∧
      ¬ (i = 31 ∨ (48 ≤ i ∧ i < 90) ∨ (256 ≤ i ∧ i < 277)) ∧
      ¬ ss31SelW n (regionBase n .leg) (sd37 n) i := by
    intro i h1 h2
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold ss31SelW
    rw [eSD]
    rcases srcLeg with h | h <;> omega
  have list₃ : RowList74 m₃ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₃ (rowList_frame F₂ (rowList_frame F₁ list fun i a b ↦ (offSrc i (by omega)
      (by omega)).1) fun i a b ↦ (offSrc i (by omega) (by omega)).2.1)
      fun i a b ↦ (offSrc i (by omega) (by omega)).2.2.1

  refine MemSpec.mono (ss33SelScan_spec (LG := regionBase n .leg) (SD := sd37 n) hv hIP st₃ c71
    list₃ (by omega) (by rw [eSD]; omega) (by omega) (by rw [eSD]; omega) (by omega)
    (by rw [eSD]; omega) (by omega) (by omega) (by rw [eSD]; omega)
    (fun i hi ↦ (offSrc (Ssrc + i) (by omega) (by omega)).2.2.2) c48 c49 c67 c65 c73) ?_
  rintro k₄ m₄ ⟨ent, F₄, hk₄⟩
  have Fall : FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (47 ≤ a ∧ a < 58) ∨
      (a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) ∨
      ss31SelW n (regionBase n .leg) (sd37 n) a) m m₄ :=
    (((F₁.mono fun i h ↦ Or.inl h).trans (F₂.mono fun i h ↦ Or.inr (Or.inl h))).trans
      (F₃.mono fun i h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun i h ↦ Or.inr (Or.inr (Or.inr h)))
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → ¬ ss31SelW n (regionBase n .leg) (sd37 n) a →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h wa fa ↦ holds_frame F₄ h fa wa
  have sw4 : ∀ a, (a = 31 ∨ (256 ≤ a ∧ a < 277)) →
      ¬ ss31SelW n (regionBase n .leg) (sd37 n) a := by
    intro a h; unfold ss31SelW; rw [eSD]; omega
  refine ⟨⟨t4 c31 (sw4 _ (by omega)) (by omega), fun t ht ↦ ?_,
    t4 p256 (sw4 _ (by omega)) (by omega), t4 p264 (sw4 _ (by omega)) (by omega),
    t4 p265 (sw4 _ (by omega)) (by omega), t4 p270 (sw4 _ (by omega)) (by omega),
    t4 p271 (sw4 _ (by omega)) (by omega)⟩, ?_, by omega⟩
  · obtain ⟨e1, e2, e3⟩ := ent t ht
    obtain ⟨rp, rb⟩ := ss33_src_row hv hIP list ht
    have plo : Ssrc ≤ ss31Ptr L p rowIn Ssrc (cs33 L I)[t] := by unfold ss31Ptr; omega
    refine ⟨e1, e2, e3, cw_rpw_frame Fall rp (fun i a b ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := offSrc i (by omega) (by omega)
        rintro (h | h | h | h)
        exacts [n1 h, n2 h, n3 h, n4 h]) (by omega), by omega, rb, by omega⟩
  · refine Fall.mono fun i h ↦ ?_
    unfold c31SelW
    unfold ss31SelW at h
    rw [eSD] at h
    rw [lR]
    unfold cstackBase
    omega

end Sel

section Controls

variable {n : ℕ}

public theorem select37_repid_free {ctx : Section74Context n} {L : StaticData74 n}
    {I : Finset (Fin n)} {p : Fin L.count} {src : Region74} {Ssrc : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {m m₂ : Mem (wordWidth 96 n)}
    (hIP : I ⊆ L.piece p) (st : Static74 m ctx L)
    (hsv : regionBase n .views + seg n ≤ regionBase n src)
    (srcTop : regionBase n src + seg n ≤ segBase n 27)
    (srcLeg : regionBase n src + seg n ≤ regionBase n .leg ∨
      regionBase n .leg + seg n ≤ regionBase n src)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn)) (sel : selWords33 n ctx L p I m)
    (c178 : Holds m ctl74Piece p) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (hR : FrameOn (fun a ↦ segBase n 31 ≤ a ∧ a < cwTb n) m m₂) :
    MemSpec select37 m₂ fun k m' ↦
      Select37Out L p I rowIn Ssrc (pieceGround74 ctx L p).card m' ∧
      FrameOn (c31SelW n) m₂ m' ∧
      (∀ a, segBase n 31 ≤ a → a < cwTb n → m' (BitVec.ofNat _ a) = m₂ (BitVec.ofNat _ a)) ∧
      k ≤ 308 * n + 400 := by
  obtain ⟨-, -, -, -, -, -, lTb, -, -, -, l27, lV, lB, lI, big, room⟩ := c31_lay n 0
  have e31 : segBase n 31 = 31 * seg n := rfl
  have hb := word_big n
  have sl := low_le_seg n
  obtain ⟨B, c, sw⟩ := sel
  have st₂ : Static74 m₂ ctx L := c31_static_frame st hR fun i h ↦ Or.inr (Or.inr (by omega))
  have list₂ : RowList74 m₂ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame hR list fun i a b ↦ by omega
  have sel₂ : selWords33 n ctx L p I m₂ := by
    obtain ⟨s28, s29, -, -⟩ := seg28_facts n
    exact ⟨B, c, sw.frame hR fun a h ↦ ⟨by omega, by omega, Or.inr (by omega)⟩⟩
  have tr : ∀ {a v : ℕ}, Holds m a v → a < 256 → Holds m₂ a v := fun h ha ↦
    holds_frame hR h (by omega) (by omega)
  refine MemSpec.mono (select37_spec hIP st₂ hsv srcTop srcLeg srcLo srcHi list₂ sel₂
    (tr c178 (by unfold ctl74Piece; omega)) (tr c187 (by unfold ctl31ConvSrcRow; omega))
    (tr c175 (by unfold convRCell74; omega))) ?_
  rintro k m' ⟨out, F, hk⟩
  exact ⟨out, F, fun a h1 h2 ↦ F a (by omega) fun h ↦ c31SelW_repid n h ⟨h1, h2⟩, hk⟩

public theorem select37_unselected_free {ctx : Section74Context n} {L : StaticData74 n}
    {I : Finset (Fin n)} {p : Fin L.count} {src : Region74} {Ssrc : ℕ}
    {rowIn rowIn' : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hIP : I ⊆ L.piece p) (st : Static74 m ctx L)
    (hsv : regionBase n .views + seg n ≤ regionBase n src)
    (srcTop : regionBase n src + seg n ≤ segBase n 27)
    (srcLeg : regionBase n src + seg n ≤ regionBase n .leg ∨
      regionBase n .leg + seg n ≤ regionBase n src)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn)) (sel : selWords33 n ctx L p I m)
    (c178 : Holds m ctl74Piece p) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (agree : ∀ v ∈ I, rowIn' v = rowIn v) :
    MemSpec select37 m fun k m' ↦
      (∀ t (ht : t < (cs33 L I).length), ∃ ptr : ℕ,
        Holds m' (regionBase n .leg + t) ((cs33 L I)[t] : ℕ) ∧
        Holds m' (sd37 n + 2 * t) ptr ∧
        Holds m' (sd37 n + 2 * t + 1) (rowIn' (cs33 L I)[t]).length ∧
        RunPairWords m' ptr (rowIn' (cs33 L I)[t])) ∧
      Holds m' 256 (cs33 L I).length ∧ k ≤ 308 * n + 400 := by
  refine MemSpec.mono (select37_spec hIP st hsv srcTop srcLeg srcLo srcHi list sel c178 c187
    c175) ?_
  rintro k m' ⟨⟨-, ent, c256, -⟩, -, hk⟩
  refine ⟨fun t ht ↦ ?_, c256, hk⟩
  have hS : (cs33 L I)[t] ∈ I := (mem_cs33 L I _).mp (List.getElem_mem ht)
  obtain ⟨e1, e2, e3, e4, -⟩ := ent t ht
  rw [agree _ hS]
  exact ⟨_, e1, e2, e3, e4⟩

end Controls

section Ground

variable {n : ℕ}

@[expose] public def gm37Setup : Stmt :=
  .seq (copyWordCell 175 360) (.seq (bumpCell 361 235 193 2) (.seq (storeConstCell 0 362)
  (.seq (storeConstCell 32 363) (mulCells 365 363 195))))

@[expose] public def gm37ClearSetup : Stmt :=
  .seq (copyWordCell 175 360) (.seq (bumpCell 361 235 193 2) (.seq (copyWordCell 193 362)
  (.seq (storeConstCell 32 363) (mulCells 365 363 195))))

@[expose] public def gm37Inv : Stmt := .seq gm37Setup (invPosProgram 360)

@[expose] public def groundMap37 : Stmt := .seq c31Prep gm37Inv

@[expose] public def groundMap37Clear : Stmt := .seq gm37ClearSetup (invPosClearProgram 360)

@[expose] public def gm37Ids (xs : List ℕ) (j : ℕ) : ℕ := xs.getD j 0

private theorem gm37_setup_gen {v N P : ℕ} {m : Mem (wordWidth 96 n)} (s : Stmt)
    (hs : s = gm37Setup ∧ v = 0 ∨ s = gm37ClearSetup ∧ v = n)
    (c175 : Holds m 175 N) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 P) :
    MemSpec s m fun k m' ↦
      Holds m' 360 N ∧ Holds m' 361 (P + 2 * n) ∧ Holds m' 362 v ∧
      Holds m' 365 (lay31Pos n) ∧ FrameOn (fun a ↦ 360 ≤ a ∧ a < 366) m m' ∧ k ≤ 40 := by
  have hb := word_big n
  have q512 := quadratic_le_seg n
  have hb2 : 2048 < 2 ^ wordWidth 96 n := by
    have := regionBase_lt n .input
    have e : regionBase n .input = 1 * seg n := by simp [regionBase, segBase, Region74.index]
    nlinarith
  have eP : lay31Pos n = 32 * seg n := rfl
  unfold Holds at c175 c193 c195 c235
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold gm37Setup
    mstep copyWordCell_spec (dst := 360) (by cell_read)
    mstep bumpCell_spec (mult := 2) (dst := 361) (by cell_read) (by cell_read)
    mstep storeConstCell_spec (k := 0) (dst := 362)
    mstep storeConstCell_spec (k := 32) (dst := 363)
    mlast mulCells_spec (dst := 365) (by cell_read) (by cell_read)
    refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by rw [eP]; cell_read [Holds], by vr_frame, by omega⟩
  · unfold gm37ClearSetup
    mstep copyWordCell_spec (dst := 360) (by cell_read)
    mstep bumpCell_spec (mult := 2) (dst := 361) (by cell_read) (by cell_read)
    mstep copyWordCell_spec (dst := 362) (by cell_read)
    mstep storeConstCell_spec (k := 32) (dst := 363)
    mlast mulCells_spec (dst := 365) (by cell_read) (by cell_read)
    refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by rw [eP]; cell_read [Holds], by vr_frame, by omega⟩

private theorem gm37_ids_facts (so : Fin n ≃ Fin n) (G : Finset (Fin n)) :
    ((restrictOrder so G).map Fin.val).length = G.card ∧
    (∀ j, j < G.card → gm37Ids ((restrictOrder so G).map Fin.val) j < n) ∧
    (∀ i j, i < G.card → j < G.card → gm37Ids ((restrictOrder so G).map Fin.val) i =
      gm37Ids ((restrictOrder so G).map Fin.val) j → i = j) ∧
    (∀ j (hj : j < G.card), gm37Ids ((restrictOrder so G).map Fin.val) j =
      ((restrictOrder so G).map Fin.val)[j]'(by simpa [restrictOrder_length] using hj)) ∧
    (∀ x ∈ G, gm37Ids ((restrictOrder so G).map Fin.val) (localRank so G x) = x.val) := by
  have hl : ((restrictOrder so G).map Fin.val).length = G.card := by
    simp [restrictOrder_length]
  have nd0 : (restrictOrder so G).Nodup :=
    (restrictOrder_sorted so G).imp (fun h ↦ fun eq ↦ by subst eq; exact lt_irrefl _ h)
  have nd : ((restrictOrder so G).map Fin.val).Nodup := List.Nodup.map Fin.val_injective nd0
  have get : ∀ j (hj : j < G.card), gm37Ids ((restrictOrder so G).map Fin.val) j =
      ((restrictOrder so G).map Fin.val)[j]'(by rw [hl]; exact hj) := by
    intro j hj
    unfold gm37Ids
    exact List.getD_eq_getElem _ _ _
  refine ⟨hl, fun j hj ↦ ?_, fun i j hi hj e ↦ ?_, get, fun x hx ↦ ?_⟩
  · rw [get j hj]; simp
  · rw [get i hi, get j hj] at e
    exact (List.Nodup.getElem_inj_iff nd).mp e
  · have h := restrictOrder_getElem?_localRank so G hx
    unfold gm37Ids
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rfl

public theorem gm37Inv_spec {so : Fin n ≃ Fin n} {G : Finset (Fin n)} {m : Mem (wordWidth 96 n)}
    (srcW : PositionWords (regionBase n .piece + 2 * n) ((restrictOrder so G).map Fin.val) m)
    (clean : CleanWords (lay31Pos n) n n m)
    (c175 : Holds m 175 G.card) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 (regionBase n .piece)) :
    MemSpec gm37Inv m fun k m' ↦
      InvPosWords (lay31Pos n) n n G.card (gm37Ids ((restrictOrder so G).map Fin.val)) m' ∧
      (∀ x ∈ G, Holds m' (lay31Pos n + x) (localRank so G x)) ∧
      FrameOn (fun a ↦ (360 ≤ a ∧ a < 366) ∨ (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) m m' ∧
      k ≤ 44 * G.card + 43 := by
  obtain ⟨lP, -, -, -, -, -, -, ePos, -, -, -, -, -, -, big, room⟩ := c31_lay n 0
  have hb := word_big n
  have cardG : G.card ≤ n := by simpa using Finset.card_le_univ G
  obtain ⟨hl, idsLt, distinct, get, -⟩ := gm37_ids_facts so G
  unfold gm37Inv
  refine MemSpec.bind (gm37_setup_gen (v := 0) _ (Or.inl ⟨rfl, rfl⟩) c175 c193 c195 c235) ?_
  rintro k₁ m₁ ⟨c360, c361, c362, c365, F₁, hk₁⟩
  have clean₁ : CleanWords (lay31Pos n) n n m₁ := fun q hq ↦
    (F₁ _ (by omega) (by omega)).trans (clean q hq)
  have ids₁ : ∀ j, j < G.card → m₁ (BitVec.ofNat _ (regionBase n .piece + 2 * n + j)) =
      some (.word (BitVec.ofNat _ (gm37Ids ((restrictOrder so G).map Fin.val) j))) := by
    intro j hj
    rw [get j hj]
    exact (F₁ _ (by omega) (by omega)).trans (srcW j (by omega))
  refine MemSpec.mono (invPosProgram_spec (C := 360) (A := regionBase n .piece + 2 * n)
    (P := lay31Pos n) (N := G.card) (n := n) (z := n)
    (ids := gm37Ids ((restrictOrder so G).map Fin.val)) (by omega) (by omega) (by omega)
    idsLt distinct clean₁ c360 c361 c362 c365 ids₁) ?_
  rintro k m' ⟨inv, keeps, same, hk⟩
  refine ⟨inv, fun x hx ↦ ?_, ?_, by omega⟩
  · obtain ⟨-, -, -, -, hat⟩ := gm37_ids_facts so G
    have hj := localRank_lt_card so G hx
    have e := invPosFn_hit (z := n) hj distinct
    rw [hat x hx] at e
    have := inv x.val x.isLt
    rw [e] at this
    exact this
  · refine (F₁.mono fun i h ↦ Or.inl h).trans fun i hi hW ↦ ?_
    by_cases h : i < 360
    · exact same i hi (by omega) h
    · exact keeps i hi (by omega) (by omega)

public theorem groundMap37_spec {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {m : Mem (wordWidth 96 n)} {k₁ k₂ : ℕ} {so ta : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (hk₁ : k₁ ≤ 72) (hk₂ : k₂ ≤ 72) (c185 : Holds m 185 k₁)
    (c186 : Holds m 186 k₂) (w₁ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₁ + r) (so.symm r))
    (w₂ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₂ + r) (ta.symm r))
    (clean : CleanWords (lay31Pos n) n n m) :
    MemSpec groundMap37 m fun k m' ↦
      PieceScratch74 ctx L p ta m' ∧
      PositionWords (regionBase n .piece + 2 * n)
        ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val) m' ∧
      PositionWords (regionBase n .piece + 3 * n + 1)
        ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) m' ∧
      Holds m' 175 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      InvPosWords (lay31Pos n) n n (pieceGround74 ctx L p).card
        (gm37Ids ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val)) m' ∧
      (∀ x ∈ pieceGround74 ctx L p,
        Holds m' (lay31Pos n + x) (localRank so (pieceGround74 ctx L p) x)) ∧
      FrameOn (fun a ↦ c31PrepW n a ∨ (360 ≤ a ∧ a < 366) ∨
        (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) m m' ∧
      k ≤ 300 * n + 450 + (44 * (pieceGround74 ctx L p).card + 43) := by
  obtain ⟨lP, -, -, -, -, -, -, ePos, -, -, -, -, lB, lI, big, room⟩ := c31_lay n 0
  have hb := word_big n
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  unfold groundMap37
  refine MemSpec.bind (c31Prep_spec35 st hp cp dir hk₁ hk₂ c185 c186 w₁ w₂) ?_
  rintro c₁ m₁ ⟨ps, pwA, pwB, c175, st₁, F₁, hc₁⟩
  have clean₁ : CleanWords (lay31Pos n) n n m₁ := fun q hq ↦
    (F₁ _ (by omega) (by unfold c31PrepW; omega)).trans (clean q hq)
  obtain ⟨dN0, -, dS0, -, dB⟩ := st₁.dirs.dir
  have dN : Holds m₁ 193 n := dN0
  have dS : Holds m₁ 195 (seg n) := dS0
  have dP : Holds m₁ 235 (regionBase n .piece) := dB .piece
  refine MemSpec.mono (gm37Inv_spec pwA clean₁ c175 dN dS dP) ?_
  rintro k m' ⟨inv, loc, F₂, hk⟩
  have lenA := (gm37_ids_facts so (pieceGround74 ctx L p)).1
  have lenB := (gm37_ids_facts ta (pieceGround74 ctx L p)).1
  refine ⟨⟨fun t ↦ holds_frame F₂ (ps.1 t) (by have := t.isLt; unfold pieceMem74; omega)
      (by have := t.isLt; unfold pieceMem74; omega),
    fun x ↦ holds_frame F₂ (ps.2 x) (by have := x.isLt; unfold pieceRankB74 pieceMem74; omega)
      (by have := x.isLt; unfold pieceRankB74 pieceMem74; omega)⟩,
    fun j hj ↦ (F₂ _ (by omega) (by omega)).trans (pwA j hj),
    fun j hj ↦ (F₂ _ (by omega) (by omega)).trans (pwB j hj),
    holds_frame F₂ c175 (by omega) (by omega),
    c31_static_frame st₁ F₂ fun i h ↦ by omega, inv, loc,
    (F₁.mono fun i h ↦ Or.inl h).trans (F₂.mono fun i h ↦ Or.inr h), by omega⟩

public theorem groundMap37Clear_spec {so : Fin n ≃ Fin n} {G : Finset (Fin n)}
    {m : Mem (wordWidth 96 n)}
    (srcW : PositionWords (regionBase n .piece + 2 * n) ((restrictOrder so G).map Fin.val) m)
    (inv : InvPosWords (lay31Pos n) n n G.card (gm37Ids ((restrictOrder so G).map Fin.val)) m)
    (c175 : Holds m 175 G.card) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 (regionBase n .piece)) :
    MemSpec groundMap37Clear m fun k m' ↦
      CleanWords (lay31Pos n) n n m' ∧
      FrameOn (fun a ↦ (360 ≤ a ∧ a < 366) ∨ (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) m m' ∧
      k ≤ 44 * G.card + 43 := by
  obtain ⟨lP, -, -, -, -, -, -, ePos, -, -, -, -, -, -, big, room⟩ := c31_lay n 0
  have hb := word_big n
  have cardG : G.card ≤ n := by simpa using Finset.card_le_univ G
  obtain ⟨hl, idsLt, distinct, get, -⟩ := gm37_ids_facts so G
  unfold groundMap37Clear
  refine MemSpec.bind (gm37_setup_gen (v := n) _ (Or.inr ⟨rfl, rfl⟩) c175 c193 c195 c235) ?_
  rintro k₁ m₁ ⟨c360, c361, c362, c365, F₁, hk₁⟩
  have others : ∀ q, q < n → (∀ j, j < G.card → gm37Ids ((restrictOrder so G).map Fin.val) j ≠ q) →
      m₁ (BitVec.ofNat _ (lay31Pos n + q)) = some (.word (BitVec.ofNat _ n)) := by
    intro q hq miss
    rw [F₁ _ (by omega) (by omega), inv q hq, invPosFn_miss miss]
  have ids₁ : ∀ j, j < G.card → m₁ (BitVec.ofNat _ (regionBase n .piece + 2 * n + j)) =
      some (.word (BitVec.ofNat _ (gm37Ids ((restrictOrder so G).map Fin.val) j))) := by
    intro j hj
    rw [get j hj]
    exact (F₁ _ (by omega) (by omega)).trans (srcW j (by omega))
  refine MemSpec.mono (invPosClearProgram_spec (C := 360) (A := regionBase n .piece + 2 * n)
    (P := lay31Pos n) (N := G.card) (n := n) (z := n)
    (ids := gm37Ids ((restrictOrder so G).map Fin.val)) (by omega) (by omega) (by omega)
    idsLt distinct others c360 c361 c362 c365 ids₁) ?_
  rintro k m' ⟨cl, keeps, same, hk⟩
  refine ⟨cl, ?_, by omega⟩
  refine (F₁.mono fun i h ↦ Or.inl h).trans fun i hi hW ↦ ?_
  by_cases h : i < 360
  · exact same i hi (by omega) h
  · exact keeps i hi (by omega) (by omega)

end Ground

end BeyondImp037Select

#print axioms BeyondImp037Select.sd37_facts
#print axioms BeyondImp037Select.sd37_writes
#print axioms BeyondImp037Select.c31SelW_repid
#print axioms BeyondImp037Select.ss37SelAddr_spec
#print axioms BeyondImp037Select.select37_spec
#print axioms BeyondImp037Select.select37_repid_free
#print axioms BeyondImp037Select.select37_unselected_free
#print axioms BeyondImp037Select.gm37Inv_spec
#print axioms BeyondImp037Select.groundMap37_spec
#print axioms BeyondImp037Select.groundMap37Clear_spec
