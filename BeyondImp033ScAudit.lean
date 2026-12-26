module

public import BeyondImp033ConvAudit
public import Imp13ConvSelScAudit

namespace BeyondImp033Sc

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv

section Rep

variable {n : ℕ}

@[expose] public def ctl33SelBase : ℕ := 191

public theorem ctl33SelBase_eq : ctl33SelBase = ctl31Leg := rfl

@[expose] public def SelWordsAt33 (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (B c : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m ctl31ConvCenter c ∧ Holds m ctl33SelBase B ∧ segBase n 28 ≤ B ∧
    B + n ≤ segBase n 29 ∧ c < 2 ^ wordWidth 96 n ∧
    ∀ i : Fin n, L.member i ∈ L.piece p →
      ∃ w : ℕ, w < 2 ^ wordWidth 96 n ∧ Holds m (B + i) w ∧ (L.member i ∈ I ↔ w = c)

@[expose] public def selWords33 : SelRep33 := fun _ _ L p I m ↦ ∃ B c, SelWordsAt33 L p I B c m

public theorem seg28_facts (n : ℕ) :
    segBase n 28 = 28 * seg n ∧ segBase n 29 = 29 * seg n ∧ 256 + n ≤ seg n ∧
      29 * seg n < 2 ^ wordWidth 96 n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, big, -⟩ := c31_lay n 0
  exact ⟨rfl, rfl, low_le_seg n, by omega⟩

public theorem SelWordsAt33.frame {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {B c : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SelWordsAt33 L p I B c m)
    (f : FrameOn W m m')
    (hW : ∀ a, W a → a ≠ 190 ∧ a ≠ 191 ∧ (a < segBase n 28 ∨ segBase n 29 ≤ a)) :
    SelWordsAt33 L p I B c m' := by
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨holds_frame f h1 (by unfold ctl31ConvCenter; omega)
      (fun w ↦ (hW _ w).1 rfl),
    holds_frame f h2 (by unfold ctl33SelBase; omega) (fun w ↦ (hW _ w).2.1 rfl), h3, h4, h5,
    fun i hi ↦ ?_⟩
  obtain ⟨w, hw, hh, hiff⟩ := h6 i hi
  have := i.isLt
  exact ⟨w, hw, holds_frame f hh (by omega) (fun hw' ↦ by have := hW _ hw'; omega), hiff⟩

end Rep

section Bit

variable {n : ℕ}

private theorem ss33_eval_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha hb, ss31_bitWord]
  simp

private theorem ss33_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

@[expose] public def ss33Bit : Stmt :=
  .seq (bumpCell 51 191 49 1) (.seq (derefWordCell 51 0 52) (wordOpCells .eq 50 52 190))

public theorem ss33Bit_spec {B c i w : ℕ} {m : Mem (wordWidth 96 n)} (hB : 256 ≤ B)
    (fitB : B + i < 2 ^ wordWidth 96 n) (hw : w < 2 ^ wordWidth 96 n)
    (hc : c < 2 ^ wordWidth 96 n) (c49 : Holds m 49 i) (c191 : Holds m 191 B)
    (c190 : Holds m 190 c) (cw : Holds m (B + i) w) :
    MemSpec ss33Bit m fun k m' ↦
      Holds m' 50 (if w = c then 1 else 0) ∧ FrameOn (fun a ↦ 50 ≤ a ∧ a < 58) m m' ∧
        k ≤ 70 := by
  have hb := word_big n
  unfold Holds at c49 c191 c190 cw
  unfold ss33Bit
  mstep bumpCell_spec (mult := 1) (dst := 51) c191 c49
  mstep derefWordCell_spec (off := 0) (dst := 52) (p := B + i) (by cell_read) (by cell_read)
  mlast wordOpCells_spec (dst := 50) (by cell_read) (by cell_read) (ss33_eval_eq hw hc)
  exact ⟨by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def Ss33Stat (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (B c : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m 40 (regionBase n .staticData + stVec n 3) ∧
  (∀ j : Fin n, Holds m (regionBase n .staticData + stVec n 3 + j) (L.member j)) ∧
  SelWordsAt33 L p I B c m

public theorem Ss33Stat.frame {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {B c : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Ss33Stat L p I B c m)
    (f : FrameOn W m m')
    (hW : ∀ a, W a → (a < 40 ∨ 44 ≤ a) ∧ a ≠ 190 ∧ a ≠ 191 ∧
      (a < regionBase n .staticData ∨ regionBase n .bfsWork ≤ a) ∧
      (a < segBase n 28 ∨ segBase n 29 ≤ a)) : Ss33Stat L p I B c m' := by
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  unfold stVec at sd2
  obtain ⟨a1, a6, sw⟩ := h
  have hb := word_big n
  obtain ⟨s28, -, sl, -⟩ := seg28_facts n
  have q := quadratic_le_seg n
  have sbig : 16 + 13 * (n + 1) + n < seg n := by nlinarith
  have e4 : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
  refine ⟨holds_frame f a1 (by omega) (fun w ↦ by have := hW _ w; omega), fun j ↦ ?_,
    sw.frame f fun a h ↦ by have := hW _ h; omega⟩
  have := j.isLt
  exact holds_frame f (a6 j) (by unfold stVec; omega)
    (fun w ↦ by have := hW _ w; unfold stVec at this; omega)

public theorem ss33Bit_stat {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} {B c : ℕ}
    {m : Mem (wordWidth 96 n)} {i : ℕ} (st : Ss33Stat L p I B c m) (c49 : Holds m 49 i)
    (h1 : L.pieceStart p ≤ i) (h2 : i < L.pieceStart p + (L.piece p).card) (hi : i < n) :
    MemSpec ss33Bit m fun k m' ↦
      Holds m' 50 (if L.member ⟨i, hi⟩ ∈ I then 1 else 0) ∧
      FrameOn (fun a ↦ 50 ≤ a ∧ a < 58) m m' ∧ k ≤ 70 := by
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  have hP : L.member ⟨i, hi⟩ ∈ L.piece p := by
    have := (ss31_block L hv p ⟨i, hi⟩).mpr ⟨h1, h2⟩
    simpa [StaticData74.piece] using this
  obtain ⟨-, -, c190, c191, b1, b2, hc, words⟩ := st
  obtain ⟨w, hw, cw, hiff⟩ := words ⟨i, hi⟩ hP
  refine MemSpec.mono (ss33Bit_spec (by omega) (by omega) hw hc c49 c191 c190 cw) ?_
  rintro k m' ⟨h50, F, hk⟩
  refine ⟨?_, F, hk⟩
  have e : (if L.member ⟨i, hi⟩ ∈ I then 1 else 0) = (if w = c then 1 else 0) := by
    by_cases h : w = c
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' ↦ h (hiff.mp h')), if_neg h]
  rw [e]
  exact h50

end Bit

section Block

variable {n : ℕ}

public theorem ss33_cs_sorted (L : StaticData74 n) (I : Finset (Fin n)) :
    (cs33 L I).Pairwise fun a b ↦ (L.member.symm a : ℕ) < L.member.symm b := by
  unfold cs33
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_ofFn]
  intro i j h
  simpa using h

public theorem ss33_idxOf (L : StaticData74 n) (I : Finset (Fin n)) {v : Fin n}
    (hv : v ∈ cs33 L I) : (cs33 L I).idxOf v = ss31Cnt L I (L.member.symm v) := by
  rw [ss31_idxOf_sorted _ _ (ss33_cs_sorted L I) v hv, ss31Cnt]
  have nd := (cs33_nodup L I).filter (fun u ↦ decide ((L.member.symm u : ℕ) <
    L.member.symm v))
  rw [← List.toFinset_card_of_nodup nd, List.toFinset_filter]
  congr 1
  ext u
  simp [mem_cs33]

public theorem ss33Cnt_block {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) :
    ss31Cnt L I (L.pieceStart p) = 0 ∧
    ss31Cnt L I (L.pieceStart p + (L.piece p).card) = I.card := by
  have inP : ∀ u ∈ I, L.pieceStart p ≤ L.member.symm u ∧
      (L.member.symm u : ℕ) < L.pieceStart p + (L.piece p).card := by
    intro u hu
    have hp : u ∈ L.piece p := hI hu
    have := (ss31_block L hv p (L.member.symm u)).mp (by
      simpa [StaticData74.piece] using hp)
    exact this
  unfold ss31Cnt
  constructor
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu h
    have := (inP u hu).1
    omega
  · congr 1
    rw [filter_eq_self]
    intro u hu
    exact (inP u hu).2

public theorem ss33_newRow (L : StaticData74 n) (I : Finset (Fin n)) (p : Fin L.count)
    (row : ℕ → List (ℕ × ℕ)) {k : ℕ} (hk : k < (L.piece p).card)
    (h : k < (L.pieceRows74 p (c31Out (cs33 L I) row)).length) :
    (L.pieceRows74 p (c31Out (cs33 L I) row))[k] =
      if L.member ⟨L.pieceStart p + k, ss31_pos_lt L p hk⟩ ∈ I then
        row (ss31Cnt L I (L.pieceStart p + k)) else [] := by
  rw [StaticData74.pieceRows74_getElem]
  unfold c31Out
  by_cases hm : L.member ⟨L.pieceStart p + k, ss31_pos_lt L p hk⟩ ∈ I
  · have hc := (mem_cs33 L I _).mpr hm
    rw [if_pos hc, if_pos hm, ss33_idxOf L I hc]
    simp
  · rw [if_neg (fun hc ↦ hm ((mem_cs33 L I _).mp hc)), if_neg hm]

public theorem ss33_newRunsBefore {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p)
    (row : ℕ → List (ℕ × ℕ)) :
    ∀ k, k ≤ (L.piece p).card →
      runsBefore (L.pieceRows74 p (c31Out (cs33 L I) row)) k =
        glTot row (ss31Cnt L I (L.pieceStart p + k))
  | 0, _ => by
    rw [Nat.add_zero, (ss33Cnt_block L hv hI).1]
    simp [runsBefore, glTot]
  | k + 1, h => by
    have hl : k < (L.pieceRows74 p (c31Out (cs33 L I) row)).length := by
      rw [StaticData74.pieceRows74_length]; omega
    rw [runsBefore_succ hl, ss33_newRunsBefore L hv hI row k (by omega),
      ss33_newRow L I p row (by omega) hl, ← Nat.add_assoc,
      ss31Cnt_succ L _ _ (ss31_pos_lt L p (show k < (L.piece p).card by omega))]
    split_ifs
    · rw [glTot_succ]
    · simp

public theorem ss33Cnt_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) :
    ∀ k, k ≤ (L.piece p).card → ss31Cnt L I (L.pieceStart p + k) ≤ k
  | 0, _ => by rw [Nat.add_zero, (ss33Cnt_block L hv hI).1]
  | k + 1, h => by
    have := ss33Cnt_le L hv hI k (by omega)
    rw [← Nat.add_assoc, ss31Cnt_succ L _ _ (ss31_pos_lt L p (show k < (L.piece p).card by omega))]
    split_ifs <;> omega

end Block

section Scatter

variable {n : ℕ}

@[expose] public def ss33CountBody : Stmt :=
  .seq ss33Bit (.seq (wordOpCells .add 47 47 50) (.seq (addConstCell 49 49 1)
    (subConstCell 48 48 1)))

@[expose] public def ss33Count : Stmt :=
  .seq (storeConstCell 0 47) (.seq (copyWordCell 44 48) (.seq (copyWordCell 45 49)
    (whileCell 48 ss33CountBody)))

@[expose] public def Ss33CntInv (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧
    Holds m 49 (L.pieceStart p + ((L.piece p).card - r)) ∧
    Holds m 47 (ss31Cnt L I (L.pieceStart p + ((L.piece p).card - r))) ∧
    FrameOn (fun a ↦ 47 ≤ a ∧ a < 58) m₀ m

public theorem ss33CountBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} {B c : ℕ}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ} (st₀ : Ss33Stat L p I B c m₀)
    (inv : Ss33CntInv L p I m₀ (r + 1) m) :
    MemSpec ss33CountBody m fun k m' ↦ Ss33CntInv L p I m₀ r m' ∧ k ≤ 100 := by
  obtain ⟨hr, c48, c49, c47, F⟩ := inv
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have sdf := ss31_sd_facts n
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  have st := st₀.frame F (fun a h ↦ by omega)
  have ha : L.pieceStart p + ((L.piece p).card - (r + 1)) < n := by omega
  unfold ss33CountBody
  refine MemSpec.bind (ss33Bit_stat hv st c49
    (show L.pieceStart p ≤ L.pieceStart p + ((L.piece p).card - (r + 1)) by omega)
    (show L.pieceStart p + ((L.piece p).card - (r + 1)) < L.pieceStart p + (L.piece p).card by omega)
    ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have c47' := holds_frame F₁ c47 (by omega) (by omega)
  have c48' := holds_frame F₁ c48 (by omega) (by omega)
  have c49' := holds_frame F₁ c49 (by omega) (by omega)
  unfold Holds at b c47' c48' c49'
  mstep wordOpCells_spec (dst := 47) c47' b ss33_eval_add
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mlast subConstCell_spec (dst := 48) (k := 1) (by cell_read)
  have e1 : L.pieceStart p + ((L.piece p).card - (r + 1)) + 1 =
      L.pieceStart p + ((L.piece p).card - r) := by omega
  have ecnt := ss31Cnt_succ L I _ ha
  rw [e1] at ecnt
  refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds, e1], ?_, ?_⟩, by omega⟩
  · unfold Holds
    rw [ecnt]
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
  · intro i hi hW
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
    exact F i hi hW

public theorem ss33Count_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) {B c : ℕ}
    {m : Mem (wordWidth 96 n)} (st : Ss33Stat L p I B c m) (c44 : Holds m 44 (L.piece p).card)
    (c45 : Holds m 45 (L.pieceStart p)) :
    MemSpec ss33Count m fun k m' ↦
      Holds m' 47 (cs33 L I).length ∧ FrameOn (fun a ↦ 47 ≤ a ∧ a < 58) m m' ∧
      k ≤ 104 * n + 20 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  unfold Holds at c44 c45
  unfold ss33Count
  mstep storeConstCell_spec (k := 0) (dst := 47)
  mstep copyWordCell_spec (dst := 48) (by cell_read)
  mstep copyWordCell_spec (dst := 49) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 100) (Ss33CntInv L p I m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss33CountBody_spec hv st h) (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, by cell_read [Holds], by cell_read [Holds, Nat.sub_self, Nat.add_zero],
      ?_, by vr_frame⟩
    rw [Nat.sub_self, Nat.add_zero, (ss33Cnt_block L hv hI).1]
    cell_read [Holds]
  · rintro k m' ⟨⟨-, -, -, c47, F⟩, hk⟩
    rw [Nat.sub_zero, (ss33Cnt_block L hv hI).2, ← cs33_length] at c47
    refine ⟨c47, ?_, by omega⟩
    intro i hi hW
    rw [F i hi hW]

@[expose] public def ss33HdrBody : Stmt :=
  .seq (subConstCell 49 49 1) (.seq (subConstCell 58 58 1) (.seq ss33Bit (.seq (subCells 60 60 50)
  (.seq (wordOpCells .add 59 46 60) (.seq (derefWordCell 59 0 61) (.seq (storeWordDeref 61 58 0)
    (subConstCell 48 48 1)))))))

@[expose] public def ss33Hdr : Stmt :=
  .seq (wordOpCells .add 58 46 44) (.seq (wordOpCells .add 59 46 47) (.seq (derefWordCell 59 0 61)
  (.seq (storeWordDeref 61 58 0) (.seq (copyWordCell 47 60) (.seq (wordOpCells .add 49 45 44)
    (.seq (copyWordCell 44 48) (whileCell 48 ss33HdrBody)))))))

@[expose] public def Ss33HdrInv (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (D : ℕ) (row : ℕ → List (ℕ × ℕ)) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧ Holds m 49 (L.pieceStart p + r) ∧ Holds m 58 (D + r) ∧
  Holds m 60 (ss31Cnt L I (L.pieceStart p + r)) ∧
  (∀ k, r ≤ k → k ≤ (L.piece p).card →
    Holds m (D + k) (glTot row (ss31Cnt L I (L.pieceStart p + k)))) ∧
  (∀ t, t ≤ ss31Cnt L I (L.pieceStart p + r) → Holds m (D + t) (glTot row t)) ∧
  FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ (D ≤ a ∧ a ≤ D + (L.piece p).card)) m₀ m

public theorem ss33HdrBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) {B c : ℕ}
    {D : ℕ} {row : ℕ → List (ℕ × ℕ)} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hD : regionBase n .bfsWork ≤ D) (hD28 : D + n + 1 ≤ segBase n 28)
    (fitD : D + n + 1 < 2 ^ wordWidth 96 n)
    (st₀ : Ss33Stat L p I B c m₀) (c46 : Holds m₀ 46 D)
    (inv : Ss33HdrInv L p I D row m₀ (r + 1) m) :
    MemSpec ss33HdrBody m fun k m' ↦ Ss33HdrInv L p I D row m₀ r m' ∧ k ≤ 130 := by
  obtain ⟨hr, c48, c49, c58, c60, hdr, old, F⟩ := inv
  have sdf := ss31_sd_facts n
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  have st := st₀.frame F (fun a h ↦ by omega)
  have c46' : Holds m 46 D := holds_frame F c46 (by omega) (by omega)
  have ha : L.pieceStart p + r < n := by omega
  have ecnt := ss31Cnt_succ L I _ ha
  rw [show L.pieceStart p + r + 1 = L.pieceStart p + (r + 1) by omega] at ecnt
  have tle := ss33Cnt_le L hv hI r (by omega)
  have oldT := old (ss31Cnt L I (L.pieceStart p + r)) (by rw [ecnt]; omega)
  unfold Holds at c48 c49 c58 c60 c46' oldT
  unfold ss33HdrBody
  mstep subConstCell_spec (dst := 49) (k := 1) c49
  mstep subConstCell_spec (dst := 58) (k := 1) (by cell_read)
  refine MemSpec.bind (ss33Bit_stat hv
    (st.frame (W := fun a ↦ a = 49 ∨ a = 58) (by vr_frame) (fun a h ↦ by omega))
    (p := p) (i := L.pieceStart p + r)
    (by cell_read [Holds, show L.pieceStart p + (r + 1) - 1 = L.pieceStart p + r by omega])
    (by omega) (by omega) ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have r60 := holds_frame F₁ (show Holds _ 60 _ by unfold Holds; cell_read) (by omega) (by omega)
  have r46 := holds_frame F₁ (show Holds _ 46 D by unfold Holds; cell_read) (by omega) (by omega)
  have r58 := holds_frame F₁ (show Holds _ 58 (D + r) by
    unfold Holds; cell_read [show D + (r + 1) - 1 = D + r by omega]) (by omega) (by omega)
  have r48 := holds_frame F₁ (show Holds _ 48 (r + 1) by unfold Holds; cell_read) (by omega)
    (by omega)
  have r49 := holds_frame F₁ (show Holds _ 49 (L.pieceStart p + r) by
    unfold Holds; cell_read [show L.pieceStart p + (r + 1) - 1 = L.pieceStart p + r by omega])
    (by omega) (by omega)
  have rT := holds_frame F₁ (show Holds _ (D + ss31Cnt L I (L.pieceStart p + r))
    (glTot row (ss31Cnt L I (L.pieceStart p + r))) by
      unfold Holds; cell_read) (by omega) (by omega)
  rw [ecnt] at r60
  unfold Holds at b r60 r46 r58 r48 r49 rT
  mstep subCells_spec (dst := 60) r60 b (bLt := by split_ifs <;> omega) (le := by split_ifs <;> omega)
  mstep wordOpCells_spec (dst := 59) (by cell_read) (by cell_read [Nat.add_sub_cancel]) ss33_eval_add
  mstep derefWordCell_spec (off := 0) (dst := 61)
    (p := D + ss31Cnt L I (L.pieceStart p + r)) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := D + r) (by cell_read) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 48) (k := 1) (by cell_read)) ?_
  intro k m' h
  obtain ⟨hk, hm⟩ := h
  subst hk
  have Fb : FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ a = D + r) m m' := by
    intro i hi hW
    rw [hm]
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  refine ⟨⟨by omega, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel], by rw [hm]; unfold Holds; cell_read,
    by rw [hm]; unfold Holds; cell_read, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel], fun k hk1 hk2 ↦ ?_,
    fun t ht ↦ ?_, F.trans (Fb.mono fun i h ↦ by omega)⟩, by omega⟩
  · by_cases e : k = r
    · subst e
      rw [hm]
      unfold Holds
      cell_read
    · exact holds_frame Fb (hdr k (by omega) hk2) (by omega) (by omega)
  · by_cases e : t = r
    · subst e
      have : ss31Cnt L I (L.pieceStart p + t) = t := by omega
      have h' : Holds m' (D + t) (glTot row (ss31Cnt L I (L.pieceStart p + t))) := by
        rw [hm]; unfold Holds; cell_read
      rwa [this] at h'
    · exact holds_frame Fb (old t (by rw [ecnt]; omega)) (by omega) (by omega)

public theorem ss33Hdr_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) {B c : ℕ}
    {D : ℕ} {row : ℕ → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hD : regionBase n .bfsWork ≤ D) (hD28 : D + n + 1 ≤ segBase n 28)
    (fitD : D + n + 1 < 2 ^ wordWidth 96 n)
    (st : Ss33Stat L p I B c m) (c46 : Holds m 46 D) (c47 : Holds m 47 (cs33 L I).length)
    (c44 : Holds m 44 (L.piece p).card) (c45 : Holds m 45 (L.pieceStart p))
    (old : ∀ t, t ≤ (cs33 L I).length → Holds m (D + t) (glTot row t)) :
    MemSpec ss33Hdr m fun k m' ↦
      (∀ k, k ≤ (L.piece p).card →
        Holds m' (D + k) (glTot row (ss31Cnt L I (L.pieceStart p + k)))) ∧
      FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ (D ≤ a ∧ a ≤ D + (L.piece p).card)) m m' ∧
      k ≤ 134 * n + 60 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  have eM : (cs33 L I).length = ss31Cnt L I (L.pieceStart p + (L.piece p).card) := by
    rw [(ss33Cnt_block L hv hI).2, cs33_length]
  have hMK : (cs33 L I).length ≤ (L.piece p).card := by
    have := ss33Cnt_le L hv hI (L.piece p).card le_rfl
    omega
  have oM := old _ le_rfl
  unfold Holds at c46 c47 c44 c45 oM
  unfold ss33Hdr
  mstep wordOpCells_spec (dst := 58) c46 c44 ss33_eval_add
  mstep wordOpCells_spec (dst := 59) (by cell_read) (by cell_read) ss33_eval_add
  mstep derefWordCell_spec (off := 0) (dst := 61) (p := D + (cs33 L I).length) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := D + (L.piece p).card) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 60) (by cell_read)
  mstep wordOpCells_spec (dst := 49) (by cell_read) (by cell_read) ss33_eval_add
  refine MemSpec.bind (copyWordCell_spec (dst := 48) (by cell_read)) ?_
  intro k₀ m₀ h
  obtain ⟨hk₀, hm₀⟩ := h
  have F₀ : FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ a = D + (L.piece p).card) m m₀ := by
    rw [hm₀]; vr_frame
  refine MemSpec.mono (MemSpec.countdown_const (c := 130) (Ss33HdrInv L p I D row m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss33HdrBody_spec hv hI hD hD28 fitD st (by unfold Holds; exact c46) h)
    (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, by rw [hm₀]; cell_read [Holds], by rw [hm₀]; cell_read [Holds],
      by rw [hm₀]; cell_read [Holds], by rw [hm₀, ← eM]; cell_read [Holds], fun k h1 h2 ↦ ?_,
      fun t ht ↦ ?_, F₀.mono fun i h ↦ by omega⟩
    · obtain rfl : k = (L.piece p).card := by omega
      rw [hm₀, ← eM]
      unfold Holds
      cell_read
    · rw [← eM] at ht
      by_cases e : t = (L.piece p).card
      · subst e
        obtain e2 : (cs33 L I).length = (L.piece p).card := by omega
        have h' : Holds m₀ (D + (L.piece p).card) (glTot row (cs33 L I).length) := by
          rw [hm₀]; unfold Holds; cell_read
        rwa [e2] at h'
      · exact holds_frame F₀ (old t ht) (by omega) (by omega)
  · rintro k m' ⟨⟨-, -, -, -, -, hdr, -, F⟩, hk⟩
    exact ⟨fun k hk ↦ hdr k (Nat.zero_le _) hk, F, by subst hk₀; omega⟩

@[expose] public def c33Sc : Stmt :=
  .seq ss31ScSetup (.seq ss33Count (.seq ss31ScMove ss33Hdr))

public theorem scatter33_spec : Scatter33Spec selWords33 c33Sc 300 := by
  intro n ctx L I p dst row m hn hp st hd0 hIP sel c178 c188 rl cells
  obtain ⟨B, c, sw⟩ := sel
  have hv := st.valid
  obtain ⟨-, -, sl1, sl2, -, -, -, -, -, -, -, -, lB, -, big, room⟩ := c31_lay n dst
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have eM : (cs33 L I).length = ss31Cnt L I (L.pieceStart p + (L.piece p).card) := by
    rw [(ss33Cnt_block L hv hIP).2, cs33_length]
  have hMK : (cs33 L I).length ≤ (L.piece p).card := by
    have := ss33Cnt_le L hv hIP (L.piece p).card le_rfl
    omega
  rw [glRows_cells] at cells
  have hD : regionBase n .bfsWork ≤ slotBase74 n dst := by omega
  have hD28 : slotBase74 n dst + n + 1 ≤ segBase n 28 := by omega
  have fitD : slotBase74 n dst + n + 1 < 2 ^ wordWidth 96 n := by omega

  unfold c33Sc
  refine MemSpec.bind (ss31ScSetup_spec (D := slotBase74 n dst) st c178 c188) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, c46, F₁, hk₁⟩
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have stat₁ : Ss33Stat L p I B c m₁ := by
    refine ⟨c40, fun j ↦ ?_, sw.frame F₁ fun a h ↦ by omega⟩
    have := j.isLt
    exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
      (by unfold stVec; omega)

  refine MemSpec.bind (ss33Count_spec hv hIP stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → ¬ (47 ≤ a ∧ a < 58) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦ holds_frame F₂ h fa wa
  have hdr0 : ∀ t, t ≤ (cs33 L I).length →
      Holds m₂ (slotBase74 n dst + t) (glTot row t) := by
    intro t ht
    have h := rl.2.2.1 t (by rw [glRows_length]; exact ht)
    rw [ss31_runsBefore_gl row t ht] at h
    exact t2 (holds_frame F₁ h (by omega) (by omega)) (by omega) (by omega)

  refine MemSpec.bind (ss31ScMove_spec (D := slotBase74 n dst) (M := (cs33 L I).length)
    (K := (L.piece p).card) (T := glTot row (cs33 L I).length)
    (lo := fun g ↦ ((ss31Flat row (cs33 L I).length).getD g (0, 0)).1)
    (hi := fun g ↦ ((ss31Flat row (cs33 L I).length).getD g (0, 0)).2)
    (by omega) hMK (by omega) (t2 c46 (by omega) (by omega)) c47
    (t2 c44 (by omega) (by omega)) (hdr0 _ le_rfl) (fun g hg ↦ ?_)) ?_
  · obtain ⟨-, -, w1, w2⟩ := ss31_oldWords rl g hg
    exact ⟨t2 (holds_frame F₁ w1 (by omega) (by omega)) (by omega) (by omega),
      t2 (holds_frame F₁ w2 (by omega) (by omega)) (by omega) (by omega)⟩
  rintro k₃ m₃ ⟨moved, F₃, hk₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → (a < 59 ∨ 63 ≤ a) → (a < 100 ∨ 105 ≤ a) →
      (a < slotBase74 n dst + (L.piece p).card + 1 ∨
        slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row (cs33 L I).length ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₃ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₃ h fa (by omega)
  have stat₃ : Ss33Stat L p I B c m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega

  refine MemSpec.mono (ss33Hdr_spec (D := slotBase74 n dst) (row := row) hv hIP hD hD28 fitD stat₃
    (t3 (t2 c46 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 c47 (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c44 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c45 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (fun t ht ↦ t3 (hdr0 t ht) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨hdr, F₄, hk₄⟩
  have eR := ss33_newRunsBefore L hv hIP row
  have hlen := L.pieceRows74_length p (c31Out (cs33 L I) row)
  have eRK : runsBefore (L.pieceRows74 p (c31Out (cs33 L I) row)) (L.piece p).card =
      glTot row (cs33 L I).length := by rw [eR _ le_rfl, ← eM]
  have cntMono : ∀ a b, a ≤ b → ss31Cnt L I a ≤ ss31Cnt L I b := fun a b h ↦
    card_le_card fun u hu ↦ by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩
  refine ⟨⟨by rw [hlen], by rw [hlen, eRK]; omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · rw [hlen] at hi
    rw [eR i hi]
    exact hdr i hi
  · have hi' : i < (L.piece p).card := by rwa [hlen] at hi
    rw [hlen, eR i hi'.le, ss33_newRow L I p row hi' hi]
    split_ifs with hm
    · have hsucc := ss31Cnt_succ L I _ (ss31_pos_lt L p hi')
      rw [if_pos hm] at hsucc
      have tlt : ss31Cnt L I (L.pieceStart p + i) < (cs33 L I).length := by
        have := cntMono (L.pieceStart p + i + 1) (L.pieceStart p + (L.piece p).card) (by omega)
        omega
      set t := ss31Cnt L I (L.pieceStart p + i) with ht
      have gm := glTot_mono row (show t + 1 ≤ (cs33 L I).length by omega)
      rw [glTot_succ] at gm
      refine runPairWords_iff.mpr fun j hj ↦ ?_
      have hg : glTot row t + j < glTot row (cs33 L I).length := by omega
      obtain ⟨b1, b2, -, -⟩ := ss31_oldWords rl _ hg
      obtain ⟨w1, w2⟩ := moved _ hg
      have ef := ss31Flat_get row (cs33 L I).length t j tlt hj
      rw [getElem!_pos (row t) j hj] at ef
      rw [ef] at b1 b2 w1 w2
      refine ⟨b1, b2, ?_, ?_⟩
      · have := holds_frame F₄ w1 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j by ring] at this
        exact this
      · have := holds_frame F₄ w2 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) + 1 =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j + 1 by ring] at this
        exact this
    · trivial
  · intro i hi hW
    unfold c31ScW at hW
    rw [F₄ i hi (by omega), F₃ i hi (by omega), F₂ i hi (by omega), F₁ i hi (by omega)]
  · omega

end Scatter

#print axioms ctl33SelBase_eq
#print axioms seg28_facts
#print axioms SelWordsAt33.frame
#print axioms ss33Bit_spec
#print axioms Ss33Stat.frame
#print axioms ss33Bit_stat
#print axioms ss33_cs_sorted
#print axioms ss33_idxOf
#print axioms ss33Cnt_block
#print axioms ss33_newRow
#print axioms ss33_newRunsBefore
#print axioms ss33Cnt_le
#print axioms ss33CountBody_spec
#print axioms ss33Count_spec
#print axioms ss33HdrBody_spec
#print axioms ss33Hdr_spec
#print axioms scatter33_spec

end BeyondImp033Sc
