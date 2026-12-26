module

public import BeyondImp033ScAudit
public import BeyondImp033RouteAudit

namespace BeyondImp033Sel

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp033Route

section Sel

variable {n : ℕ}

@[expose] public def ss33SelBody : Stmt :=
  .seq ss33Bit (.seq (bumpCell 63 40 49 1) (.seq (derefWordCell 63 0 64)
  (.seq (storeWordDeref 64 65 0) (.seq (derefWordCell 67 0 68) (.seq (derefWordCell 67 1 69)
  (.seq (subCells 70 69 68) (.seq (bumpCell 72 71 68 3) (.seq (storeWordDeref 72 73 0)
  (.seq (storeWordDeref 70 73 1) (.seq (bumpCell 65 65 50 1) (.seq (bumpCell 73 73 50 2)
  (.seq (addConstCell 49 49 1) (.seq (addConstCell 67 67 1) (subConstCell 48 48 1))))))))))))))

@[expose] public def Ss33SelInv (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (S0 LG SD : ℕ) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧
  Holds m 49 (L.pieceStart p + ((L.piece p).card - r)) ∧
  Holds m 67 (S0 + ((L.piece p).card - r)) ∧
  Holds m 65 (LG + ss31Cnt L I (L.pieceStart p + ((L.piece p).card - r))) ∧
  Holds m 73 (SD + 2 * ss31Cnt L I (L.pieceStart p + ((L.piece p).card - r))) ∧
  (∀ t (ht : t < (cs33 L I).length),
    t < ss31Cnt L I (L.pieceStart p + ((L.piece p).card - r)) →
    Holds m (LG + t) ((cs33 L I)[t] : ℕ) ∧
    Holds m (SD + 2 * t) (ss31Ptr L p rowIn S0 (cs33 L I)[t]) ∧
    Holds m (SD + 2 * t + 1) (rowIn (cs33 L I)[t]).length) ∧
  FrameOn (ss31SelW n LG SD) m₀ m

public theorem ss33_cs_at (L : StaticData74 n) (I : Finset (Fin n))
    {i : ℕ} (hi : i < n) (hm : L.member ⟨i, hi⟩ ∈ I) :
    ∃ h : ss31Cnt L I i < (cs33 L I).length,
      (cs33 L I)[ss31Cnt L I i] = L.member ⟨i, hi⟩ := by
  have hc := (mem_cs33 L I _).mpr hm
  have e := ss33_idxOf L I hc
  simp only [Equiv.symm_apply_apply] at e
  have hl := List.idxOf_lt_length_of_mem hc
  rw [e] at hl
  refine ⟨hl, ?_⟩
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)
  simp only [e] at this
  exact this

public theorem ss33SelBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) {B c : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 LG SD : ℕ} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (st₀ : Ss33Stat L p I B c m₀) (c71 : Holds m₀ 71 (S0 + (L.piece p).card + 1))
    (list : RowList74 m₀ S0 (L.pieceRows74 p rowIn))
    (hLG : regionBase n .bfsWork ≤ LG) (hSD : regionBase n .bfsWork ≤ SD)
    (hLG28 : LG + n ≤ segBase n 28) (hSD29 : segBase n 29 ≤ SD)
    (fitLG : LG + n < 2 ^ wordWidth 96 n) (fitSD : SD + 2 * n + 2 < 2 ^ wordWidth 96 n)
    (hS0 : 74 ≤ S0) (fitS0 : S0 + (L.piece p).card + 1 < 2 ^ wordWidth 96 n) (hLS : LG + n ≤ SD)
    (offS0 : ∀ i, i ≤ (L.piece p).card → ¬ ss31SelW n LG SD (S0 + i))
    (inv : Ss33SelInv L p I rowIn S0 LG SD m₀ (r + 1) m) :
    MemSpec ss33SelBody m fun k m' ↦ Ss33SelInv L p I rowIn S0 LG SD m₀ r m' ∧ k ≤ 200 := by
  obtain ⟨hr, c48, c49, c67, c65, c73, ent, F⟩ := inv
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  unfold stVec at sd2
  set K := (L.piece p).card with hKdef
  set k := K - (r + 1) with hkdef
  have hkK : k < K := by omega
  have ha : L.pieceStart p + k < n := by omega
  have st := st₀.frame F (fun a h ↦ by unfold ss31SelW at h; omega)
  obtain ⟨a40, a6, -⟩ := st
  have hlen := L.pieceRows74_length p rowIn
  have h0 := holds_frame F (list.2.2.1 k (by omega)) (by omega) (offS0 k (by omega))
  have h1 := holds_frame F (list.2.2.1 (k + 1) (by omega)) (by omega) (offS0 (k + 1) (by omega))
  have c71' := holds_frame F c71 (by omega) (by unfold ss31SelW; omega)
  have mv := a6 ⟨L.pieceStart p + k, ha⟩
  unfold stVec at mv
  simp only at mv
  have tle := ss33Cnt_le L hv hI k (by omega)
  have ecnt := ss31Cnt_succ L I _ ha
  have e1 : L.pieceStart p + k + 1 = L.pieceStart p + (K - r) := by omega
  rw [e1] at ecnt
  have erb := runsBefore_succ (rows := L.pieceRows74 p rowIn) (i := k) (by omega)
  rw [StaticData74.pieceRows74_getElem] at erb
  unfold ss33SelBody
  refine MemSpec.bind (ss33Bit_stat hv (st₀.frame F (fun a h ↦ by unfold ss31SelW at h; omega))
    (p := p) c49 (by omega) (by omega) ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have g : ∀ {a v : ℕ}, Holds m a v → (a < 50 ∨ 58 ≤ a) → a < 2 ^ wordWidth 96 n →
      Holds m₁ a v := fun h a1 fa ↦ holds_frame F₁ h fa (by omega)
  have c48' := g c48 (by omega) (by omega)
  have c49' := g c49 (by omega) (by omega)
  have c67' := g c67 (by omega) (by omega)
  have c65' := g c65 (by omega) (by omega)
  have c73' := g c73 (by omega) (by omega)
  have c71'' := g c71' (by omega) (by omega)
  have a40' := g a40 (by omega) (by omega)
  have h0' := g h0 (by omega) (by omega)
  have h1' := g h1 (by omega) (by omega)
  have mv' := g mv (by omega) (by omega)
  have mono := runsBefore_mono (rows := L.pieceRows74 p rowIn) (show k ≤ k + 1 by omega)
  unfold Holds at b c48' c49' c67' c65' c73' c71'' a40' h0' h1' mv'
  unfold stVec at a40'
  rw [← Nat.add_assoc] at h1'
  have offk := offS0 k (by omega)
  have offk1 := offS0 (k + 1) (by omega)
  unfold ss31SelW at offk offk1
  mstep bumpCell_spec (mult := 1) (dst := 63) a40' c49'
  mstep derefWordCell_spec (off := 0) (dst := 64) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 68) (p := S0 + k) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := 69) (p := S0 + k) (by cell_read) (by cell_read)
  have rbk : runsBefore (L.pieceRows74 p rowIn) k < 2 ^ wordWidth 96 n := by
    have := list.2.1
    have := runsBefore_mono (rows := L.pieceRows74 p rowIn)
      (show k ≤ (L.pieceRows74 p rowIn).length by omega)
    omega
  mstep subCells_spec (dst := 70) (by cell_read) (by cell_read) (bLt := rbk) (le := mono)
  mstep bumpCell_spec (mult := 3) (dst := 72) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 65) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 73) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 67) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 48) (k := 1) (by cell_read)) ?_
  intro c m' h
  obtain ⟨hc, hm⟩ := h
  subst hc
  set t := ss31Cnt L I (L.pieceStart p + k) with htdef
  have Fb : FrameOn (fun a ↦ (48 ≤ a ∧ a < 71) ∨ a = 72 ∨ a = 73 ∨ a = LG + t ∨ a = SD + 2 * t ∨
      a = SD + 2 * t + 1) m m' := by
    intro i hi hW
    rw [hm]
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
  have e2 : S0 + k + 1 = S0 + (K - r) := by omega
  refine ⟨⟨by omega, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel],
    by rw [hm]; unfold Holds; rw [← e1]; cell_read,
    by rw [hm]; unfold Holds; rw [← e2]; cell_read,
    by rw [hm]; unfold Holds; rw [ecnt]
       simp (disch := omega) only [cellUpdate_other, cellUpdate_same, one_mul, Nat.add_assoc],
    by rw [hm]; unfold Holds; rw [ecnt]
       simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.mul_add, Nat.add_assoc],
    fun t' ht' hlt ↦ ?_, F.trans (Fb.mono fun i h ↦ by unfold ss31SelW; omega)⟩, by omega⟩
  rw [ecnt] at hlt
  by_cases hlt2 : t' < t
  · obtain ⟨x1, x2, x3⟩ := ent t' ht' hlt2
    exact ⟨holds_frame Fb x1 (by omega) (by omega), holds_frame Fb x2 (by omega) (by omega),
      holds_frame Fb x3 (by omega) (by omega)⟩
  · by_cases hmv : L.member ⟨L.pieceStart p + k, ha⟩ ∈ I
    · obtain ⟨hl3, hcs⟩ := ss33_cs_at L I ha hmv
      have et : t' = t := by
        rw [if_pos hmv] at hlt
        omega
      subst et
      have hcs' : (cs33 L I)[t] = L.member ⟨L.pieceStart p + k, ha⟩ := hcs
      have eptr : ss31Ptr L p rowIn S0 (cs33 L I)[t] =
          S0 + K + 1 + 3 * runsBefore (L.pieceRows74 p rowIn) k := by
        rw [hcs']
        simp [ss31Ptr, hKdef]
      have elen : (rowIn (cs33 L I)[t]).length =
          runsBefore (L.pieceRows74 p rowIn) (k + 1) - runsBefore (L.pieceRows74 p rowIn) k := by
        rw [hcs', erb]
        simp
      rw [eptr, elen, hcs']
      refine ⟨by rw [hm]; unfold Holds; cell_read, by rw [hm]; unfold Holds; cell_read,
        by rw [hm]; unfold Holds; cell_read⟩
    · rw [if_neg hmv] at hlt
      omega

public theorem ss33SelScan_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p) {B c : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 LG SD : ℕ} {m₀ : Mem (wordWidth 96 n)}
    (st₀ : Ss33Stat L p I B c m₀) (c71 : Holds m₀ 71 (S0 + (L.piece p).card + 1))
    (list : RowList74 m₀ S0 (L.pieceRows74 p rowIn))
    (hLG : regionBase n .bfsWork ≤ LG) (hSD : regionBase n .bfsWork ≤ SD)
    (hLG28 : LG + n ≤ segBase n 28) (hSD29 : segBase n 29 ≤ SD)
    (fitLG : LG + n < 2 ^ wordWidth 96 n) (fitSD : SD + 2 * n + 2 < 2 ^ wordWidth 96 n)
    (hS0 : 74 ≤ S0) (fitS0 : S0 + (L.piece p).card + 1 < 2 ^ wordWidth 96 n) (hLS : LG + n ≤ SD)
    (offS0 : ∀ i, i ≤ (L.piece p).card → ¬ ss31SelW n LG SD (S0 + i))
    (c48 : Holds m₀ 48 (L.piece p).card) (c49 : Holds m₀ 49 (L.pieceStart p))
    (c67 : Holds m₀ 67 S0) (c65 : Holds m₀ 65 LG) (c73 : Holds m₀ 73 SD) :
    MemSpec (whileCell 48 ss33SelBody) m₀ fun k m' ↦
      (∀ t (ht : t < (cs33 L I).length),
        Holds m' (LG + t) ((cs33 L I)[t] : ℕ) ∧
        Holds m' (SD + 2 * t) (ss31Ptr L p rowIn S0 (cs33 L I)[t]) ∧
        Holds m' (SD + 2 * t + 1) (rowIn (cs33 L I)[t]).length) ∧
      FrameOn (ss31SelW n LG SD) m₀ m' ∧ k ≤ 204 * n + 3 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have z := (ss33Cnt_block L hv hI).1
  refine MemSpec.mono (MemSpec.countdown_const (c := 200) (Ss33SelInv L p I rowIn S0 LG SD m₀)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss33SelBody_spec hv hI st₀ c71 list hLG hSD hLG28 hSD29 fitLG fitSD hS0 fitS0
      hLS offS0 h)
    (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, c48, ?_, ?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact c49
    · rw [Nat.sub_self, Nat.add_zero]; exact c67
    · rw [Nat.sub_self, Nat.add_zero, z, Nat.add_zero]; exact c65
    · rw [Nat.sub_self, Nat.add_zero, z, Nat.mul_zero, Nat.add_zero]; exact c73
    · intro t ht hlt
      rw [Nat.sub_self, Nat.add_zero, z] at hlt
      omega
  · rintro k m' ⟨⟨-, -, -, -, -, -, ent, F⟩, hk⟩
    refine ⟨fun t ht ↦ ent t ht ?_, F, ?_⟩
    · rw [Nat.sub_zero, (ss33Cnt_block L hv hI).2, ← cs33_length]; exact ht
    · have : (L.piece p).card ≤ n := by omega
      nlinarith

public theorem ss33_src_row {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {I : Finset (Fin n)} (hI : I ⊆ L.piece p)
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 : ℕ} {w : ℕ} {m : Mem w}
    (list : RowList74 m S0 (L.pieceRows74 p rowIn)) {t : ℕ} (ht : t < (cs33 L I).length) :
    RunPairWords m (ss31Ptr L p rowIn S0 (cs33 L I)[t]) (rowIn (cs33 L I)[t]) ∧
    ss31Ptr L p rowIn S0 (cs33 L I)[t] + 3 * (rowIn (cs33 L I)[t]).length ≤
      S0 + rowListCells (L.pieceRows74 p rowIn) := by
  set v := (cs33 L I)[t] with hvdef
  have hS : v ∈ I := (mem_cs33 L I v).mp (List.getElem_mem ht)
  have hP : v ∈ L.piece p := hI hS
  have hb := (ss31_block L hv p (L.member.symm v)).mp (by simpa [StaticData74.piece] using hP)
  have hlen := L.pieceRows74_length p rowIn
  set k := (L.member.symm v : ℕ) - L.pieceStart p with hkdef
  have hk : k < (L.pieceRows74 p rowIn).length := by rw [hlen]; omega
  have er : (L.pieceRows74 p rowIn)[k] = rowIn v := by
    rw [StaticData74.pieceRows74_getElem]
    congr 1
    rw [← Equiv.apply_symm_apply L.member v]
    congr 1
    exact Fin.ext (by simp only; omega)
  have r := list.2.2.2 k hk
  rw [er, hlen] at r
  have erb := runsBefore_succ hk
  rw [er] at erb
  have mono := runsBefore_mono (rows := L.pieceRows74 p rowIn)
    (show k + 1 ≤ (L.pieceRows74 p rowIn).length by omega)
  refine ⟨r, ?_⟩
  unfold ss31Ptr rowListCells
  rw [← hkdef]
  rw [hlen] at mono ⊢
  omega

@[expose] public def c33Sel : Stmt :=
  .seq ss31SelSetup (.seq ss33Count (.seq ss31SelAddr (whileCell 48 ss33SelBody)))

public theorem select33_spec : Select33Spec selWords33 c33Sel 450 := by
  intro n ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP hp st dir rep hsv srcTop srcLeg srcLo
    srcHi list sel c178 c187 c189 c175
  obtain ⟨B, c, sw⟩ := sel
  have hv := st.valid
  have hq : repQ31 ctx raw j f ≤ n := by
    unfold repQ31; simpa using Finset.card_le_univ (univ.image (rep31 ctx raw j f))
  have hM : (cs33 L I).length ≤ n := by
    simpa using (cs33_nodup L I).length_le_card
  have hqM : repQ31 ctx raw j f * (cs33 L I).length ≤ n * n := Nat.mul_le_mul hq hM
  obtain ⟨lP, lL, -, -, -, lR, lTb, -, l32, -, l27, lV, lB, -, big, room⟩ := c31_lay n 0
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have hlen := L.pieceRows74_length p rowIn
  have hcells : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowIn) := by
    unfold rowListCells; rw [hlen]; omega
  have eSD : cwSD n (repQ31 ctx raw j f) (cs33 L I).length =
      cwTb n + repQ31 ctx raw j f * (cs33 L I).length := rfl
  have hfb : fi * (2 * n + 1) ≤ 72 * (2 * n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have cqfit : repIdBase31 n fi + 2 * n < 2 ^ wordWidth 96 n := by
    unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega
  obtain ⟨dN0, -, dS0, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 195 (seg n) := dS0
  have dP : Holds m 235 (regionBase n .piece) := dB .piece
  have dL : Holds m 236 (regionBase n .leg) := dB .leg
  have d214 : Holds m 214 (lay31RepTab n) := dir.2.2.2.1
  have cq := rep.2.2.1
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have sdv : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]

  unfold c33Sel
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

  refine MemSpec.bind (ss31SelAddr_spec hfi hq hM c47 (holds_frame F₂ c44 (by omega) (by omega))
    (holds_frame F₂ c45 (by omega) (by omega)) (t12 c175 (by decide) (by omega))
    (t12 c187 (by decide) (by omega)) (t12 c189 (by decide) (by omega))
    (t12 dN (by decide) (by omega)) (t12 dS (by decide) (by omega))
    (t12 d214 (by decide) (by omega)) (t12 dP (by decide) (by omega))
    (t12 dL (by decide) (by omega))
    (t12 cq (by unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega) cqfit)) ?_
  rintro k₃ m₃ ⟨c31, p256, p264, p265, p270, p271, p276, c48, c49, c67, c65, c73, c71, F₃, hk₃⟩
  have st₃ : Ss33Stat L p I B c m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega
  have offSrc : ∀ i, regionBase n src ≤ i → i < regionBase n src + seg n →
      ¬ (40 ≤ i ∧ i < 60) ∧ ¬ (47 ≤ i ∧ i < 58) ∧
      ¬ (i = 31 ∨ (48 ≤ i ∧ i < 90) ∨ (256 ≤ i ∧ i < 277)) ∧
      ¬ ss31SelW n (regionBase n .leg) (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) i := by
    intro i h1 h2
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold ss31SelW
    rw [eSD, lTb]
    rcases srcLeg with h | h <;> omega
  have list₃ : RowList74 m₃ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₃ (rowList_frame F₂ (rowList_frame F₁ list fun i a b ↦ (offSrc i (by omega)
      (by omega)).1) fun i a b ↦ (offSrc i (by omega) (by omega)).2.1)
      fun i a b ↦ (offSrc i (by omega) (by omega)).2.2.1

  refine MemSpec.mono (ss33SelScan_spec (LG := regionBase n .leg)
    (SD := cwSD n (repQ31 ctx raw j f) (cs33 L I).length) hv hIP st₃ c71 list₃
    (by omega) (by rw [eSD, lTb]; omega) (by omega) (by rw [eSD, lTb]; omega) (by omega)
    (by rw [eSD, lTb]; omega) (by omega) (by omega) (by rw [eSD, lTb]; omega)
    (fun i hi ↦ (offSrc (Ssrc + i) (by omega) (by omega)).2.2.2) c48 c49 c67 c65 c73) ?_
  rintro k₄ m₄ ⟨ent, F₄, hk₄⟩
  have Fall : FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (47 ≤ a ∧ a < 58) ∨
      (a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) ∨
      ss31SelW n (regionBase n .leg) (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a)
      m m₄ :=
    (((F₁.mono fun i h ↦ Or.inl h).trans (F₂.mono fun i h ↦ Or.inr (Or.inl h))).trans
      (F₃.mono fun i h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun i h ↦ Or.inr (Or.inr (Or.inr h)))
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h wa fa ↦ holds_frame F₄ h fa wa
  have sw4 : ∀ a, (a = 31 ∨ (256 ≤ a ∧ a < 277)) → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a := by
    intro a h; unfold ss31SelW; rw [eSD, lTb]; omega
  refine ⟨fun t ↦ if h : t < (cs33 L I).length then
      ss31Ptr L p rowIn Ssrc (cs33 L I)[t] else 0,
    t4 c31 (sw4 _ (by omega)) (by omega), fun t ht ↦ (ent t ht).1, fun t ht ↦ ?_,
    t4 p256 (sw4 _ (by omega)) (by omega), t4 p264 (sw4 _ (by omega)) (by omega),
    t4 p265 (sw4 _ (by omega)) (by omega), t4 p270 (sw4 _ (by omega)) (by omega),
    t4 p271 (sw4 _ (by omega)) (by omega), t4 p276 (sw4 _ (by omega)) (by omega), ?_, by omega⟩
  · obtain ⟨-, e2, e3⟩ := ent t ht
    obtain ⟨rp, rb⟩ := ss33_src_row hv hIP list ht
    simp only [ht, ↓reduceDIte]
    have plo : Ssrc ≤ ss31Ptr L p rowIn Ssrc (cs33 L I)[t] := by unfold ss31Ptr; omega
    refine ⟨e2, e3, cw_rpw_frame Fall rp (fun i a b ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := offSrc i (by omega) (by omega)
        rintro (h | h | h | h)
        exacts [n1 h, n2 h, n3 h, n4 h]) (by omega), by omega, by omega⟩
  · refine Fall.mono fun i h ↦ ?_
    unfold c31SelW
    unfold ss31SelW at h
    rw [eSD, lTb] at h
    rw [lR]
    unfold cstackBase segBase
    omega

end Sel

section Route

variable {n : ℕ}

@[expose] public def routeCode33 : RouteClass33 → ℕ
  | .zero => 0
  | .x => 1
  | .y => 2
  | .h => 3

public theorem routeCode33_injective : Function.Injective routeCode33 := by
  intro a b h
  cases a <;> cases b <;> simp_all [routeCode33]

public theorem routeCode33_le (c : RouteClass33) : routeCode33 c ≤ 3 := by
  cases c <;> simp [routeCode33]

@[expose] public def RouteWords33 (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ)
    (p : Fin L.count) (B : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ i : Fin n, L.member i ∈ L.piece p →
    Holds m (B + i) (routeCode33 (route33 ctx L j t p (L.member i)))

@[expose] public def selRoute33 : SelRep33 := fun n ctx L p I m ↦
  ∃ (j t : ℕ) (c : RouteClass33) (B : ℕ), c ≠ .zero ∧ I = routeSet33 ctx L j t p c ∧
    Holds m ctl31ConvCenter (routeCode33 c) ∧ Holds m ctl33SelBase B ∧
    segBase n 28 ≤ B ∧ B + n ≤ segBase n 29 ∧ RouteWords33 ctx L j t p B m

public theorem selRoute33_words {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {I : Finset (Fin n)} {m : Mem (wordWidth 96 n)}
    (h : selRoute33 n ctx L p I m) : selWords33 n ctx L p I m := by
  obtain ⟨j, t, c, B, hc, rfl, c190, c191, b1, b2, words⟩ := h
  have hb := word_big n
  have lt : ∀ c' : RouteClass33, routeCode33 c' < 2 ^ wordWidth 96 n := fun c' ↦ by
    have := routeCode33_le c'; omega
  refine ⟨B, routeCode33 c, c190, c191, b1, b2, lt c, fun i hi ↦
    ⟨routeCode33 (route33 ctx L j t p (L.member i)), lt _, words i hi, ?_⟩⟩
  rw [mem_routeSet33 ctx L j t p]
  constructor
  · rintro ⟨-, -, e⟩
    rw [e]
  · intro e
    have e' := routeCode33_injective e
    exact ⟨hi, route33_not_bd ctx L j t p hc e', e'⟩

public theorem selRoute33_sub {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {I : Finset (Fin n)} {m : Mem (wordWidth 96 n)}
    (h : selRoute33 n ctx L p I m) : I ⊆ L.piece p := by
  obtain ⟨j, t, c, B, -, rfl, -⟩ := h
  intro v hv
  exact ((mem_routeSet33 ctx L j t p).mp hv).1

end Route

section Mono

public theorem select33_mono {Sel Sel' : SelRep33}
    (h : ∀ n ctx L p I m, Sel' n ctx L p I m → Sel n ctx L p I m) {sel : Stmt} {cS : ℕ}
    (hs : Select33Spec Sel sel cS) : Select33Spec Sel' sel cS := by
  intro n ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP hp st dir rep a1 a2 a3 a4 a5 list
    hsel c178 c187 c189 c175
  exact hs ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP hp st dir rep a1 a2 a3 a4 a5 list
    (h _ _ _ _ _ _ hsel) c178 c187 c189 c175

public theorem scatter33_mono {Sel Sel' : SelRep33}
    (h : ∀ n ctx L p I m, Sel' n ctx L p I m → Sel n ctx L p I m) {sc : Stmt} {cC : ℕ}
    (hs : Scatter33Spec Sel sc cC) : Scatter33Spec Sel' sc cC := by
  intro n ctx L I p dst row m hn hp st hd0 hIP hsel c178 c188 rl cells
  exact hs ctx L I p dst row m hn hp st hd0 hIP (h _ _ _ _ _ _ hsel) c178 c188 rl cells

public theorem maskedConv33_mono {Sel Sel' : SelRep33}
    (h : ∀ n ctx L p I m, Sel' n ctx L p I m → Sel n ctx L p I m) {prog : Stmt} {cg : ℕ}
    (hs : MaskedConvSpec Sel prog cg) : MaskedConvSpec Sel' prog cg := by
  intro n ctx L raw j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP hp st dir
    ordS ordT rep clean hcs srcLo srcHi list canon lr selOk c178 c185 c186 c187 c188 c189
  exact hs ctx L raw j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP hp st dir
    ordS ordT rep clean hcs srcLo srcHi list canon lr (fun m' F ↦ h _ _ _ _ _ _ (selOk m' F))
    c178 c185 c186 c187 c188 c189

end Mono

section Closed

public theorem maskedConv33_words :
    MaskedConvSpec selWords33 (conv31Full c33Sel c33Sc) (c31Const 450 300) :=
  maskedConv33_spec_of select33_spec scatter33_spec

public theorem select33_route : Select33Spec selRoute33 c33Sel 450 :=
  select33_mono (fun _ _ _ _ _ _ h ↦ selRoute33_words h) select33_spec

public theorem scatter33_route : Scatter33Spec selRoute33 c33Sc 300 :=
  scatter33_mono (fun _ _ _ _ _ _ h ↦ selRoute33_words h) scatter33_spec

public theorem maskedConv33_route :
    MaskedConvSpec selRoute33 (conv31Full c33Sel c33Sc) (c31Const 450 300) :=
  maskedConv33_mono (fun _ _ _ _ _ _ h ↦ selRoute33_words h) maskedConv33_words

end Closed

section Frame

variable {n : ℕ}

private theorem conv31Writes_off {dst : Fin 10} {a : ℕ} (h : conv31Writes n dst a) :
    a ≠ 190 ∧ a ≠ 191 ∧ (a < segBase n 28 ∨ segBase n 29 ≤ a) := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, -, -, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  obtain ⟨s28, s29, sl, -⟩ := seg28_facts n
  unfold conv31Writes at h
  rw [lE, lR] at h
  unfold cstackBase at h
  omega

public theorem selWords33_frame {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {I : Finset (Fin n)} {m m' : Mem (wordWidth 96 n)} {dst : Fin 10}
    (h : selWords33 n ctx L p I m) (F : FrameOn (conv31Writes n dst) m m') :
    selWords33 n ctx L p I m' := by
  obtain ⟨B, c, sw⟩ := h
  exact ⟨B, c, sw.frame F fun a ha ↦ conv31Writes_off ha⟩

public theorem selRoute33_frame {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {I : Finset (Fin n)} {m m' : Mem (wordWidth 96 n)} {dst : Fin 10}
    (h : selRoute33 n ctx L p I m) (F : FrameOn (conv31Writes n dst) m m') :
    selRoute33 n ctx L p I m' := by
  obtain ⟨j, t, c, B, hc, hI, c190, c191, b1, b2, words⟩ := h
  obtain ⟨s28, s29, sl, big⟩ := seg28_facts n
  refine ⟨j, t, c, B, hc, hI,
    holds_frame F c190 (by unfold ctl31ConvCenter; omega)
      (fun w ↦ (conv31Writes_off w).1 rfl),
    holds_frame F c191 (by unfold ctl33SelBase; omega) (fun w ↦ (conv31Writes_off w).2.1 rfl),
    b1, b2, fun i hi ↦ ?_⟩
  have := i.isLt
  exact holds_frame F (words i hi) (by omega)
    (fun w ↦ by have := (conv31Writes_off w).2.2; omega)

end Frame

#print axioms ss33_cs_at
#print axioms ss33SelBody_spec
#print axioms ss33SelScan_spec
#print axioms ss33_src_row
#print axioms select33_spec
#print axioms routeCode33_injective
#print axioms routeCode33_le
#print axioms selRoute33_words
#print axioms selRoute33_sub
#print axioms select33_mono
#print axioms scatter33_mono
#print axioms maskedConv33_mono
#print axioms maskedConv33_words
#print axioms select33_route
#print axioms scatter33_route
#print axioms maskedConv33_route
#print axioms selWords33_frame
#print axioms selRoute33_frame

end BeyondImp033Sel
