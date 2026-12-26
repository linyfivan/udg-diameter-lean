module

public import BeyondImp036TwoBatchAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp036Loop

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch

section Ctl

variable {n : ℕ}

@[expose] public def sv36 (n : ℕ) : ℕ := lay31OrdRec n + 8 * n + 64

public theorem sv36_eq (n : ℕ) : sv36 n = 28 * seg n + 8 * n + 64 ∧ sv36 n = lay36Mem n + n := by
  obtain ⟨-, -, -, -, -, eM, -, -, eO, -, -⟩ := lay36_facts n
  unfold sv36; omega

@[expose] public def svCtl36 : Stmt :=
  .seq (bumpCell 66 212 193 8) (.seq (addConstCell 66 66 64) (.seq (storeWordDeref 175 66 0)
    (.seq (storeWordDeref 181 66 1) (storeWordDeref 183 66 2))))

@[expose] public def rsCtl36 : Stmt :=
  .seq (bumpCell 66 212 193 8) (.seq (addConstCell 66 66 64) (.seq (derefWordCell 66 0 175)
    (.seq (derefWordCell 66 1 181) (.seq (derefWordCell 66 2 183) (.seq (bumpCell 191 212 193 3)
    (addConstCell 191 191 64))))))

@[expose] public def ldG36 : Stmt :=
  .seq (addConstCell 40 227 16) (.seq (addConstCell 41 193 1) (.seq (bumpCell 67 40 41 15)
  (.seq (wordOpCells .add 67 67 178) (.seq (derefWordCell 67 0 181) (.seq (bumpCell 68 40 41 16)
  (.seq (wordOpCells .add 68 68 178) (derefWordCell 68 0 183)))))))

@[expose] public def flag36 : Stmt :=
  .seq (addConstCell 40 227 16) (.seq (addConstCell 41 193 1) (.seq (bumpCell 69 40 41 18)
  (.seq (wordOpCells .add 69 69 181) (.seq (derefWordCell 69 0 69) (.seq (mulCells 69 69 198)
    (wordOpCells .le 69 69 193))))))

public theorem svCtl36_spec {m : Mem (wordWidth 96 n)} (dx : Dir31Extra m n) (c193 : Holds m 193 n)
    {x₁ x₂ x₃ : ℕ} (h175 : Holds m 175 x₁) (h181 : Holds m 181 x₂) (h183 : Holds m 183 x₃) :
    MemSpec svCtl36 m fun k m' ↦
      Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
      FrameOn (fun a ↦ a = 66 ∨ (sv36 n ≤ a ∧ a < sv36 n + 3)) m m' ∧ k ≤ 50 := by
  have hbig := word_big n
  have LF := lay36_facts n
  have eS := (sv36_eq n).1
  have dO : Holds m 212 (lay31OrdRec n) := dx.2.1
  unfold Holds at dO c193 h175 h181 h183
  unfold svCtl36
  mstep bumpCell_spec (mult := 8) (dst := 66) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 66) (k := 64) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := lay31OrdRec n + 8 * n + 64) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := lay31OrdRec n + 8 * n + 64) (by cell_read)
    (by cell_read)
  mlast storeWordDeref_spec (off := 2) (p := lay31OrdRec n + 8 * n + 64) (by cell_read)
    (by cell_read)
  unfold sv36
  refine ⟨?_, ?_, ?_, by vr_frame, by omega⟩
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]

public theorem rsCtl36_spec {m : Mem (wordWidth 96 n)} (dx : Dir31Extra m n) (c193 : Holds m 193 n)
    {x₁ x₂ x₃ : ℕ} (h₁ : Holds m (sv36 n) x₁) (h₂ : Holds m (sv36 n + 1) x₂)
    (h₃ : Holds m (sv36 n + 2) x₃) :
    MemSpec rsCtl36 m fun k m' ↦
      Holds m' 175 x₁ ∧ Holds m' 181 x₂ ∧ Holds m' 183 x₃ ∧ Holds m' 191 (lay33Route n) ∧
      FrameOn (fun a ↦ a = 66 ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191) m m' ∧ k ≤ 70 := by
  have hbig := word_big n
  have LF := lay36_facts n
  have Fa := lay33_facts n
  have eS := (sv36_eq n).1
  have dO : Holds m 212 (lay31OrdRec n) := dx.2.1
  unfold sv36 at h₁ h₂ h₃
  unfold Holds at dO c193 h₁ h₂ h₃
  unfold rsCtl36
  mstep bumpCell_spec (mult := 8) (dst := 66) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 66) (k := 64) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 175) (p := lay31OrdRec n + 8 * n + 64)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := 181) (p := lay31OrdRec n + 8 * n + 64)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 2) (dst := 183) (p := lay31OrdRec n + 8 * n + 64)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 191) (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 191) (k := 64) (by cell_read)
  refine ⟨by vr_val, by vr_val, by vr_val, ?_, by vr_frame, by omega⟩
  unfold lay33Route; vr_val

set_option maxHeartbeats 4000000 in
public theorem ldG36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count} (c178 : Holds m 178 p) :
    MemSpec ldG36 m fun k m' ↦
      Holds m' 181 (L.pieceGrpStart p) ∧ Holds m' 183 (L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) m m' ∧ k ≤ 120 := by
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have hbig := word_big n
  have fit := static74_fits n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have a15 : regionBase n .staticData + 16 + 15 * (n + 1) + (p : ℕ) =
      regionBase n .staticData + stVec n 15 + p := by rw [sv]; ring
  have a16 : regionBase n .staticData + 16 + 16 * (n + 1) + (p : ℕ) =
      regionBase n .staticData + stVec n 16 + p := by rw [sv]; ring
  have r15 := st.pGrpStart p
  have r16 := st.pGrpCount p
  rw [← a15] at r15
  rw [← a16] at r16
  unfold Holds at dN dS c178 r15 r16
  unfold ldG36
  mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 15) (dst := 67) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 67)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 15 * (n + 1) + (p : ℕ)))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 181) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 16) (dst := 68) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 68)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 16 * (n + 1) + (p : ℕ)))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mlast derefWordCell_spec (off := 0) (dst := 183) (by cell_read) (by cell_read)
  exact ⟨by vr_val, by vr_val, by vr_frame, by omega⟩

set_option maxHeartbeats 4000000 in
public theorem flag36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (hΔ : ctx.Δ ^ 2 ≤ n) {g : Fin L.G}
    (c181 : Holds m 181 g) :
    MemSpec flag36 m fun k m' ↦
      Holds m' 69 (if L.groupSize g * ctx.Δ ^ 2 ≤ n then 1 else 0) ∧
      FrameOn (fun a ↦ 40 ≤ a ∧ a < 70) m m' ∧ k ≤ 80 := by
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have hbig := word_big n
  have fit := static74_fits n
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hG⟩ := st.sizes
  have hgg := g.isLt
  have hgs : L.groupSize g ≤ n := by
    unfold StaticData74.groupSize
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hprod : L.groupSize g * ctx.Δ ^ 2 ≤ n * n := Nat.mul_le_mul hgs hΔ
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have c198 : Holds m 198 (ctx.Δ ^ 2) := st.dirs.rho
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have a18 : regionBase n .staticData + 16 + 18 * (n + 1) + (g : ℕ) =
      regionBase n .staticData + stVec n 18 + g := by rw [sv]; ring
  have r18 := st.grpSize g
  rw [← a18] at r18
  unfold Holds at dN dS c181 c198 r18
  unfold flag36
  mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 18) (dst := 69) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 69)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 18 * (n + 1) + (g : ℕ)))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 69) (by cell_read) (by cell_read)
  mstep mulCells_spec (dst := 69) (by cell_read) (by cell_read)
  mlast wordOpCells_spec (dst := 69) (by cell_read) (by cell_read)
    (eval_le_ofNat (a := L.groupSize g * ctx.Δ ^ 2) (b := n) (by omega) (by omega))
  exact ⟨by vr_val, by vr_frame, by omega⟩

end Ctl

section Frame

variable {n : ℕ}

@[expose] public def misc36W (n a : ℕ) : Prop :=
  (a < 192 ∧ a ≠ 176 ∧ a ≠ 178 ∧ a ≠ 182) ∨ local36Writes n a ∨ (sv36 n ≤ a ∧ a < sv36 n + 3)

public theorem misc36_num (n a : ℕ) (h : misc36W n a) :
    (a < 192 ∧ a ≠ 176 ∧ a ≠ 178 ∧ a ≠ 182) ∨ (28 * seg n + 64 ≤ a ∧ a < 28 * seg n + n + 64) ∨
      (28 * seg n + 6 * n + 64 ≤ a ∧ a < 28 * seg n + 8 * n + 67) := by
  have := (sv36_eq n).1
  rcases h with h | h | h
  · exact Or.inl h
  · rcases local36_num n a h with h | h | h | h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

set_option maxHeartbeats 4000000 in

public theorem cur36_misc_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur36 Ready ctx L raw padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → misc36W n a) : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have top := repIdTop31 n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := fun a w ↦ misc36_num n a (hW a w)
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    have := off a h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    omega
  refine ⟨?_, keep33_of_off c.keep F st' (fun a l u w ↦ by have := off a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)
      (fun a l u w ↦ by have := off a w; have LF := lay36_facts n; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by have := off a w; omega⟩
  · have off' : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a :=
      fun a ha w ↦ by have := off a w; omega
    refine hbfs.ready_frame ctx m m' c.ready (F.same fun i l u ↦ off' i ?_)
      (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_)
    all_goals (try simp only [low74Dir, cstackBase] at l u)
    all_goals omega
  · have := t.isLt
    obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
    exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦ slotOff _ a (by omega) l u

public theorem batchPre36_misc
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → misc36W n a) :
    BatchPre36 Ready ctx L raw padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have off := fun a w ↦ misc36_num n a (hW a w)
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e]; unfold slot33StageDst; ring
  refine h.frame F (cur36_misc_frame hbfs h.cur F hW) (fun a w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)

public theorem acc36_misc {B M cur : ℕ} {a : ℕ → List (ℕ × ℕ)} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : AccAt36 m B M a cur) (F : FrameOn W m m') (hB : acc36Base n = B)
    (cap : cur ≤ B + seg n) (hW : ∀ a, W a → misc36W n a) : AccAt36 m' B M a cur := by
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  exact h.of_frame F (by omega) fun x l u w ↦ by have := misc36_num n x (hW x w); omega

public theorem sv36_off (n a : ℕ) (h : batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨ a < 256) :
    ¬ (sv36 n ≤ a ∧ a < sv36 n + 3) := by
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have eS := (sv36_eq n).1
  have S := ty33_slots n
  have top := repIdTop31 n
  have le := legEnd74_le n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  obtain ⟨bI, bT, bSt, bB, bL⟩ := static74_bases n
  have h1 : ∀ s, s ≤ 180 → lay31OrdSlot n s = 29 * seg n + s * (2 * n) ∧
      s * (2 * n) + 2 * n ≤ 362 * n := fun s hs ↦ slot33_bounds n hs
  obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
  have e1 : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
    rw [e]; unfold slot33StageSrc; ring
  rcases h with h | h | h | h
  · rcases h with h | h | h | h
    · have := local36_num n a h; omega
    · unfold build33Writes at h
      have pv : regionBase n .piece = 11 * seg n := rfl
      rcases h with h | h | h | h | h | h
      all_goals (try unfold cstackBase at h)
      all_goals (try unfold lay33BitA at h)
      all_goals omega
    · omega
    · unfold bt36CW ty31CW conv31Writes ty33S11W ctl31ConvSrcOrd ctl31Leg cstackBase at h
      have pv : regionBase n .piece = 11 * seg n := rfl
      have e5 : slotBase74 n 5 = 18 * seg n := rfl
      have e6 : slotBase74 n 6 = 19 * seg n := rfl
      have e7 : slotBase74 n 7 = 20 * seg n := rfl
      have eLg : regionBase n .leg = 12 * seg n := rfl
      omega
  · unfold acc36W acc36W9 acc36W8 acc36Low at h; omega
  · unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h
    have pv : regionBase n .piece = 11 * seg n := rfl
    have e1' : slotBase74 n 1 = 14 * seg n := rfl
    omega
  · omega

end Frame

section Sem

variable {n : ℕ}

public theorem grp_mem_interval {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {v : Fin n} (h : v ∈ L.piece p) :
    L.pieceGrpStart p ≤ L.grpOf v ∧ (L.grpOf v : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p :=
  (hv.group_piece_iff p (L.grpOf v)).1 ⟨v, rfl, L.mem_piece.1 h⟩

@[expose] public noncomputable def done36 (ctx : Section74Context n) (L : StaticData74 n)
    (j τ : ℕ) (p : Fin L.count) (x : ℕ) : Finset (Fin n) :=
  (routeSet33 ctx L j τ p .h).filter fun v ↦
    ∀ g : Fin L.G, batchOf L ctx.Δ v = some g → (g : ℕ) < L.pieceGrpStart p + x

public theorem done36_sub (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (x : ℕ) : done36 ctx L j τ p x ⊆ routeSet33 ctx L j τ p .h :=
  Finset.filter_subset _ _

public theorem done36_zero {point : Fin n → ℝ × ℝ} {ctx : Section74Context n}
    {L : StaticData74 n} (hv : L.Valid point ctx.Δ) (j τ : ℕ) (p : Fin L.count) :
    done36 ctx L j τ p 0 = hBatch ctx L ctx.Δ j τ p none := by
  ext v
  simp only [done36, hBatch, Finset.mem_filter, Nat.add_zero]
  refine ⟨fun ⟨hH, hg⟩ ↦ ⟨hH, ?_⟩, fun ⟨hH, hb⟩ ↦ ⟨hH, fun g e ↦ by simp [hb] at e⟩⟩
  rcases hb : batchOf L ctx.Δ v with _ | g
  · rfl
  · have e := (batchOf_eq_some_iff.1 hb).2
    have := hg g hb
    have hP := routeSet33_sub ctx L j τ p _ hH
    have := grp_mem_interval hv hP
    rw [e] at this
    omega

public theorem done36_succ (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (x : ℕ) (h : L.pieceGrpStart p + x < L.G) :
    done36 ctx L j τ p (x + 1) =
      done36 ctx L j τ p x ∪ hBatch ctx L ctx.Δ j τ p (some ⟨L.pieceGrpStart p + x, h⟩) := by
  ext v
  simp only [done36, hBatch, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hH, hg⟩
    rcases hb : batchOf L ctx.Δ v with _ | g
    · exact Or.inl ⟨hH, fun g e ↦ by simp [hb] at e⟩
    · have := hg g hb
      by_cases hx : (g : ℕ) = L.pieceGrpStart p + x
      · refine Or.inr ⟨hH, ?_⟩
        congr 1
        exact Fin.ext hx
      · exact Or.inl ⟨hH, fun g' e ↦ by cases e; omega⟩
  · rintro (⟨hH, hg⟩ | ⟨hH, hb⟩)
    · exact ⟨hH, fun g e ↦ by have := hg g e; omega⟩
    · exact ⟨hH, fun g e ↦ by rw [hb] at e; cases e; simp⟩

public theorem done36_disj (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (x : ℕ) (h : L.pieceGrpStart p + x < L.G) :
    Disjoint (done36 ctx L j τ p x) (hBatch ctx L ctx.Δ j τ p (some ⟨L.pieceGrpStart p + x, h⟩)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [done36, hBatch, Finset.mem_filter] at h1 h2
  have := h1.2 _ h2.2
  simp at this

public theorem done36_all {point : Fin n → ℝ × ℝ} {ctx : Section74Context n}
    {L : StaticData74 n} (hv : L.Valid point ctx.Δ) (j τ : ℕ) (p : Fin L.count) :
    done36 ctx L j τ p (L.pieceGrpCount p) = routeSet33 ctx L j τ p .h := by
  refine Finset.filter_true_of_mem fun v hH g e ↦ ?_
  have e' := (batchOf_eq_some_iff.1 e).2
  have := grp_mem_interval hv (routeSet33_sub ctx L j τ p _ hH)
  rw [e'] at this
  exact this.2

public theorem hBatch_some_empty (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) {g : Fin L.G} (hg : ¬ DenseGrp L ctx.Δ g) :
    hBatch ctx L ctx.Δ j τ p (some g) = ∅ := by
  ext v
  simp only [hBatch, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ e
  exact hg (batchOf_eq_some_iff.1 e).1

public theorem owned_of_nonempty {point : Fin n → ℝ × ℝ} {ctx : Section74Context n}
    {L : StaticData74 n} (hv : L.Valid point ctx.Δ) (j τ : ℕ) (p : Fin L.count) {g : Fin L.G}
    (hne : (hBatch ctx L ctx.Δ j τ p (some g)).Nonempty) :
    L.pieceGrpStart p ≤ g ∧ (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p := by
  obtain ⟨v, hv'⟩ := hne
  simp only [hBatch, Finset.mem_filter] at hv'
  have e := (batchOf_eq_some_iff.1 hv'.2).2
  have := grp_mem_interval hv (routeSet33_sub ctx L j τ p _ hv'.1)
  rw [e] at this
  exact this

@[expose] public def BRec36 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n))
    (π : Fin n ≃ Fin n) : Prop :=
  ∃ oA oB uu oU : Fin n → List (ℕ × ℕ), Batch36Ok ctx L u j t p I π oA oB uu oU

@[expose] public noncomputable def chg36 (c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (b : Option (Fin L.G)) : ℕ :=
  conv33Charge c ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) +
    conv33Charge c ctx L raw j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) +
    conv33Charge c ctx L raw j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j t)

@[expose] public noncomputable def candCost36 (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (y : ℕ) : ℕ :=
  if h : y < L.G then
    if DenseGrp L ctx.Δ ⟨y, h⟩ then
      if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨y, h⟩)).Nonempty then
        chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some ⟨y, h⟩) + ordCost33 T n ctx.Δ
      else 144 * (L.piece p).card + 198
    else 0
  else 0

@[expose] public noncomputable def spCost36 (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty then
    chg36 (cg + 3400) ctx L raw Ps padS padD u j t p none
  else 36 * n + 144 * (L.piece p).card + 278

public theorem conv33Charge_lin (a b : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    conv33Charge (a + b) ctx L raw j p f I so ta =
      conv33Charge a ctx L raw j p f I so ta + conv33Charge b ctx L raw j p f I so ta := by
  unfold conv33Charge; ring

public theorem chg36_lin (a b : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (bb : Option (Fin L.G)) :
    chg36 (a + b) ctx L raw Ps padS padD u j t p bb =
      chg36 a ctx L raw Ps padS padD u j t p bb + chg36 b ctx L raw Ps padS padD u j t p bb := by
  unfold chg36; simp only [conv33Charge_lin]; ring

public theorem conv33Charge_ge_leg (K : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    K * (legPieceCost33 ctx L raw j p f I so ta + n + 1) ≤ conv33Charge K ctx L raw j p f I so ta :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right K (Nat.succ_pos _))

public theorem s11_le_conv {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) {j : Fin ctx.rounds}
    {t : Fin ctx.σ} {p : Fin L.count} {I : Finset (Fin n)} {π : Fin n ≃ Fin n}
    {oA oB uu oU : Fin n → List (ℕ × ℕ)} (ok : Batch36Ok ctx L u j t p I π oA oB uu oU)
    (hI : I ⊆ L.piece p) (soA soB : Fin n ≃ Fin n) {uc : Fin n → ℕ}
    (huc : ∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) :
    ∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1) ≤
      conv33Charge 2000 ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π +
        conv33Charge 1000 ctx L raw j p (.typed ((t : ℕ) + 1)) I soB π := by
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sA : ∑ v ∈ L.piece p, (oA v).length =
      ∑ v ∈ I, ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) π v := by
    rw [← Finset.sum_subset hI fun v hP hn ↦ by rw [ok.haOff v hP hn]; rfl]
    exact Finset.sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ π v (ok.ha v hv)
  have sB : ∑ v ∈ L.piece p, (oB v).length =
      ∑ v ∈ I, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) π v := by
    rw [← Finset.sum_subset hI fun v hP hn ↦ by rw [ok.hbOff v hP hn]; rfl]
    exact Finset.sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ π v (ok.hb v hv)
  have hA : ∑ v ∈ I, ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) π v ≤
      legPieceCost33 ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π := by
    unfold legPieceCost33; omega
  have hB : ∑ v ∈ I, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) π v ≤
      legPieceCost33 ctx L raw j p (.typed ((t : ℕ) + 1)) I soB π := by
    unfold legPieceCost33; omega
  have s1 : ∑ v ∈ L.piece p \ L.bd, uc v ≤
      ∑ v ∈ L.piece p \ L.bd, 1000 * ((oA v).length + (oB v).length + 1) :=
    Finset.sum_le_sum huc
  have s2 : ∑ v ∈ L.piece p \ L.bd, 1000 * ((oA v).length + (oB v).length + 1) ≤
      ∑ v ∈ L.piece p, 1000 * ((oA v).length + (oB v).length + 1) :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have s3 : ∑ v ∈ L.piece p, 1000 * ((oA v).length + (oB v).length + 1) =
      1000 * ∑ v ∈ L.piece p, (oA v).length + 1000 * ∑ v ∈ L.piece p, (oB v).length +
        1000 * (L.piece p).card := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have cA := conv33Charge_ge_leg 2000 ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π
  have cB := conv33Charge_ge_leg 1000 ctx L raw j p (.typed ((t : ℕ) + 1)) I soB π
  linarith

public theorem conv33Charge_ge (K : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    K * (n + 1) ≤ conv33Charge K ctx L raw j p f I so ta := by
  have := conv33Charge_add 0 K ctx L raw j p f I so ta
  rw [Nat.zero_add] at this
  omega

end Sem

section Cand

variable {n : ℕ}

@[expose] public def dCand36 (bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq (scan36 (setTD 181) tstD) (iteCell 52 skipStmt
    (.seq (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD 181) tstD) bt36Calls)))) acc36Append))

@[expose] public def sCand36 : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS)
    (iteCell 52 skipStmt (.seq bt36Calls acc36Append)))

public theorem cumRows36_len {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} (v : Fin n) :
    (cumRows36 ctx L u j t p v).length ≤ n + 1 := by
  have Gn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  unfold cumRows36 canonRow36
  split_ifs with h
  · have := h.choose_spec
    have := canonicalRuns_length_le this.1 this.2.1
    omega
  · simp

public theorem cap36 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {S : Finset (Fin n)}
    (hS : S ⊆ L.piece p) :
    acc36Start n (L.piece p).card + 3 * ∑ v ∈ S, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n := by
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Sn : S.card ≤ n := (Finset.card_le_card hS).trans Pn
  have s1 : ∑ v ∈ S, (cumRows36 ctx L u j t p v).length ≤ S.card * (n + 1) := by
    calc ∑ v ∈ S, (cumRows36 ctx L u j t p v).length ≤ ∑ _v ∈ S, (n + 1) :=
          Finset.sum_le_sum fun v _ ↦ cumRows36_len v
      _ = S.card * (n + 1) := by simp
  have s2 : S.card * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ Sn
  obtain ⟨-, -, -, quad, -, -, -⟩ := acc36_lay n
  have e1 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have e2 : n * (n + 1) = n * n + n := by ring
  unfold acc36Start
  omega

public theorem sum_union36 {J I : Finset (Fin n)} (h : Disjoint J I) (f : Fin n → ℕ) :
    ∑ v ∈ J ∪ I, f v = ∑ v ∈ J, f v + ∑ v ∈ I, f v := Finset.sum_union h

public theorem cand36_cost_absorb {k k₁ k₂ k₃ A B C S11 O P D Lb A' B' C' A14 A20 B10 C104 : ℕ}
    (hk : k = k₁ + (k₂ + k₃ + 3))
    (h₁ : k₁ ≤ 144 * P + 193)
    (h₂ : k₂ ≤ A + B + C + 3 * cv33SetCost + S11 + O + 144 * P + 57 * D + 603)
    (h₃ : k₃ ≤ Lb) (hS11 : S11 ≤ A20 + B10) (hLb : Lb ≤ C104)
    (hA14 : 1400 * (n + 1) ≤ A14) (hP : P ≤ n) (hD : D ≤ n) (hn : 1 ≤ n)
    (hA' : A' ≥ A + A14 + A20) (hB' : B' ≥ B + B10) (hC' : C' ≥ C + C104) :
    k ≤ A' + B' + C' + O := by
  unfold cv33SetCost at h₂
  omega

public theorem sp36_cost_absorb {k k₁ k₂ k₃ k₄ A B C S11 P Lb A' B' C' A14 A20 B10 C104 : ℕ}
    (hk : k = k₁ + (k₂ + (k₃ + k₄ + 3)))
    (h₁ : k₁ ≤ 36 * n + 60) (h₂ : k₂ ≤ 144 * P + 213)
    (h₃ : k₃ ≤ A + B + C + 3 * cv33SetCost + S11)
    (h₄ : k₄ ≤ Lb) (hS11 : S11 ≤ A20 + B10) (hLb : Lb ≤ C104)
    (hA14 : 1400 * (n + 1) ≤ A14) (hP : P ≤ n) (hn : 1 ≤ n)
    (hA' : A' ≥ A + A14 + A20) (hB' : B' ≥ B + B10) (hC' : C' ≥ C + C104) :
    k ≤ A' + B' + C' := by
  unfold cv33SetCost at h₃
  omega

set_option maxHeartbeats 32000000 in

public theorem cand36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (c181 : Holds m 181 g) (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : padD j g u = []) :
    MemSpec (dCand36 bfs (symPar33 (.auxiliary t))) m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 g ∧ FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m' ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
      k ≤ (if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty then
          chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ
        else 144 * (L.piece p).card + 198) := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) with hIdef
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hcur : cur ≤ acc36Base n + seg n := by omega
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  unfold dCand36
  refine MemSpec.bind (scanD36_spec st pre.cur.keep.dir pre.c178 pre.words (j := (j : ℕ))
    (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181 (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by
    have := local36_num n x (scan36Writes_local n x h); omega
  have c52 := so.2.2
  unfold Holds at c52
  by_cases hne : I.Nonempty
  · have hc : 0 < I.card := Finset.card_pos.2 hne
    have hcn : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    refine MemSpec.iteCell_nonzero c52 (ofNat_word_ne_zero hc (lt_of_le_of_lt hcn (by omega))) ?_
    refine MemSpec.bind (bt36DenseRest_spec hcg hbfs pre₁ hp hpP ht (gC := 181)
      ⟨by omega, by omega, by omega, by omega⟩ g₁ hg hΔ hd hpad hne so) ?_
    rintro k₂ m₂ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₂, -, g₂, F₂, hk₂⟩
    have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u h ↦
      (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
    have on := batch36Ok_hu_cum ok
    have hIP := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
    have sl := sum_len_batch36 hIP ok.huOff on
    have rb := runsBefore_pieceRows74 hv p oU
    have len := L.pieceRows74_length p oU
    refine MemSpec.mono (acc36Append_spec pre₂.cur.keep.static p pre₂.c178 len l8 acc₂
      (by rw [rb, sl]; omega)) ?_
    rintro k₃ m₃ ⟨acc₃, -, -, -, F₃, hk₃⟩
    have a1 := acc36Append_le_conv hv raw j p (.cumulative ((t : ℕ) + 1))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) hIP ok.huOff ok.hu
    rw [rb, sl] at acc₃
    have pre₃ := batchPre36_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
    have acc₃' := acc₃.congr fun s hs ↦ accUpd36_batch hv p ok.huOff on hs
    refine ⟨pre₃, acc₃', holds_frame F₃ g₂ (by omega) (by unfold acc36W9 acc36Low; omega),
      ((F₁.mono fun a h ↦ Or.inl (Or.inl (scan36Writes_local n a h))).trans
        (F₂.mono fun a h ↦ Or.inl h)).trans (F₃.mono fun a h ↦ Or.inr (Or.inl h)),
      fun _ ↦ ⟨oA, oB, uu, oU, ok⟩, ?_⟩
    simp only [hne, ↓reduceIte]
    have a2 := s11_le_conv raw ok hIP (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) huc
    have a3 := conv33Charge_ge 1400 ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I
      (ordC33 ctx u j (prevType31 t)) (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)
    have hn : 1 ≤ n := by
      obtain ⟨v, -⟩ := hne
      exact Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact v.elim0
    have hDD : ctx.Δ ≤ ctx.Δ ^ 2 := by
      rcases Nat.eq_zero_or_pos ctx.Δ with h | h
      · simp [h]
      · nlinarith
    unfold chg36
    exact cand36_cost_absorb (by omega) hk₁ hk₂ hk₃ a2 a1 a3 Pn (hDD.trans hΔ) hn
      (by rw [show cg + 3400 = cg + 1400 + 2000 by ring, conv33Charge_lin, conv33Charge_lin])
      (by rw [show cg + 3400 = cg + 1000 + 2400 by ring, conv33Charge_lin, conv33Charge_lin]
          omega)
      (by rw [show cg + 3400 = cg + 104 + 3296 by ring, conv33Charge_lin, conv33Charge_lin]
          omega)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card = 0 := by
      rw [← hIdef, he]; rfl
    rw [h0] at c52
    refine MemSpec.iteCell_zero c52 ?_
    refine MemSpec.mono (skipStmt_spec m₁) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨pre₁, ?_, g₁, F₁.mono fun a h ↦ Or.inl (Or.inl (scan36Writes_local n a h)),
      fun h ↦ absurd h hne, ?_⟩
    · rw [he, Finset.union_empty, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      exact acc₁
    · simp only [hne, ↓reduceIte]; omega

set_option maxHeartbeats 32000000 in

public theorem sCand36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec sCand36 m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
          (cumRows36 ctx L u j t p v).length) ∧
      FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m' ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      k ≤ spCost36 cg ctx L raw Ps padS padD u j t p := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none with hIdef
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hcur : cur ≤ acc36Base n + seg n := by omega
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have σ36 := st.sigma_eq
  have c193 : Holds m 193 n := st.dirs.dir.1
  unfold sCand36
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep33_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur36_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦
    (batch36Writes_off n x (Or.inr (Or.inr (Or.inl h)))).2.1 ⟨by omega, by omega⟩
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have pre₂ := pre₁.local hbfs F₂ off₂
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u h ↦ by
    have := local36_num n x (off₂ x h); omega
  have F₁₂ : FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m₂ :=
    (F₁.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inl h)))).trans
      (F₂.mono fun a h ↦ Or.inl (Or.inl (off₂ a h)))
  have c52 := so.2.2
  unfold Holds at c52
  by_cases hne : I.Nonempty
  · have hc : 0 < I.card := Finset.card_pos.2 hne
    have hcn : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    refine MemSpec.iteCell_nonzero c52 (ofNat_word_ne_zero hc (lt_of_le_of_lt hcn (by omega))) ?_
    refine MemSpec.bind (calls36_post hcg hbfs pre₂ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₂
      so.1) ?_
    rintro k₃ m₃ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₃, -, F₃, hk₃⟩
    have acc₃ := acc₂.of_frame F₃ (by omega) fun x l u h ↦
      (batch36Writes_off n x (Or.inr (Or.inr (Or.inr h)))).2.1 ⟨by omega, by omega⟩
    have on := batch36Ok_hu_cum ok
    have hIP := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none
    have sl := sum_len_batch36 hIP ok.huOff on
    have rb := runsBefore_pieceRows74 hv p oU
    have len := L.pieceRows74_length p oU
    refine MemSpec.mono (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len l8 acc₃
      (by rw [rb, sl]; omega)) ?_
    rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
    have a1 := acc36Append_le_conv hv raw j p (.cumulative ((t : ℕ) + 1))
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) hIP ok.huOff ok.hu
    rw [rb, sl] at acc₄
    have pre₄ := batchPre36_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)
    have acc₄' := acc₄.congr fun s hs ↦ accUpd36_batch hv p ok.huOff on hs
    refine ⟨pre₄, acc₄', (F₁₂.trans (F₃.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inr h))))).trans
      (F₄.mono fun a h ↦ Or.inr (Or.inl h)), fun _ ↦ ⟨oA, oB, uu, oU, ok⟩, ?_⟩
    have a2 := s11_le_conv raw ok hIP (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) huc
    have a3 := conv33Charge_ge 1400 ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I
      (ordC33 ctx u j (prevType31 t)) (pi36 ctx L ctx.Δ t Ps padS padD j none u)
    have hn : 1 ≤ n := by
      obtain ⟨v, -⟩ := hne
      exact Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact v.elim0
    unfold spCost36
    simp only [← hIdef, hne, ↓reduceIte]
    unfold chg36
    exact sp36_cost_absorb (by omega) hk₁ hk₂ hk₃ hk₄ a2 a1 a3 Pn hn
      (by rw [show cg + 3400 = cg + 1400 + 2000 by ring, conv33Charge_lin, conv33Charge_lin])
      (by rw [show cg + 3400 = cg + 1000 + 2400 by ring, conv33Charge_lin, conv33Charge_lin]
          omega)
      (by rw [show cg + 3400 = cg + 104 + 3296 by ring, conv33Charge_lin, conv33Charge_lin]
          omega)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card = 0 := by
      rw [← hIdef, he]; rfl
    rw [h0] at c52
    refine MemSpec.iteCell_zero c52 ?_
    refine MemSpec.mono (skipStmt_spec m₂) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨pre₂, ?_, F₁₂, fun h ↦ absurd h hne, ?_⟩
    · rw [he, Finset.union_empty, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      exact acc₂
    · unfold spCost36
      simp only [← hIdef, hne, ↓reduceIte]
      omega

end Cand

section Body

variable {n : ℕ}

@[expose] public def body36 (bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq flag36 (.seq (iteCell 69 (dCand36 bfs sp) skipStmt)
    (.seq (addConstCell 181 181 1) (subConstCell 183 183 1)))

public theorem ctl36_off (n a : ℕ) (h1 : 176 ≤ a) (h2 : a < 185) :
    ¬ batch36Writes n a ∧ ¬ acc36W n a := by
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have S := ty33_slots n
  have top := repIdTop31 n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  obtain ⟨bI, bT, bSt, bB, bL⟩ := static74_bases n
  obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
  have e1 : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
    rw [e]; unfold slot33StageSrc; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · have := local36_num n a h; omega
    · unfold build33Writes at h
      rcases h with h | h | h | h | h | h
      all_goals (try unfold cstackBase at h)
      all_goals (try unfold lay33BitA at h)
      all_goals (try (obtain ⟨e', -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)))
      all_goals omega
    · omega
    · unfold bt36CW ty31CW conv31Writes ty33S11W ctl31ConvSrcOrd ctl31Leg cstackBase at h
      have pv : regionBase n .piece = 11 * seg n := rfl
      have eLg : regionBase n .leg = 12 * seg n := rfl
      omega
  · unfold acc36W acc36W9 acc36W8 acc36Low at h; omega

set_option maxHeartbeats 64000000 in

public theorem body36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x i : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p x) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p + x)) (c183 : Holds m 183 (i + 1))
    (hx : x < L.pieceGrpCount p)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (body36 bfs (symPar33 (.auxiliary t))) m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1))
          (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 (L.pieceGrpStart p + (x + 1)) ∧ Holds m' 183 i ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183 ∨ batch36Writes n a ∨ acc36W n a)
        m m' ∧
      (∀ h : L.pieceGrpStart p + x < L.G,
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨L.pieceGrpStart p + x, h⟩)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
          (some ⟨L.pieceGrpStart p + x, h⟩))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some ⟨L.pieceGrpStart p + x, h⟩) u)) ∧
      k ≤ 96 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + x) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hGle := hv.pieceGrp_le p
  have hG : L.pieceGrpStart p + x < L.G := by omega
  have Gn := st.sizes.2.2
  set g : Fin L.G := ⟨L.pieceGrpStart p + x, hG⟩ with hgdef
  set D := done36 ctx L j ((t : ℕ) + 1) p x with hD
  have hsucc := done36_succ ctx L j ((t : ℕ) + 1) p x hG
  have hdisj := done36_disj ctx L j ((t : ℕ) + 1) p x hG
  have hDH := done36_sub ctx L j ((t : ℕ) + 1) p x
  have hIH := hBatch_sub_H ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
  have hHP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have capU : acc36Start n (L.piece p).card + 3 * (∑ v ∈ D, (cumRows36 ctx L u j t p v).length +
      ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g), (cumRows36 ctx L u j t p v).length) ≤
      acc36Base n + seg n := by
    have := cap36 (u := u) (j := j) (t := t) (S := D ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
      (some g)) (Finset.union_subset (hDH.trans hHP) (hIH.trans hHP))
    rwa [sum_union36 hdisj] at this
  have capD : acc36Start n (L.piece p).card + 3 * ∑ v ∈ D, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n := cap36 (hDH.trans hHP)
  have c181' : Holds m 181 g := c181
  unfold body36
  refine MemSpec.bind (flag36_spec st hΔ c181') ?_
  rintro k₁ m₁ ⟨fl, F₁, hk₁⟩
  have W₁ : ∀ a, 40 ≤ a ∧ a < 70 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega, by omega,
    by omega⟩
  have pre₁ := batchPre36_misc hbfs pre F₁ W₁
  have acc₁ := acc36_misc acc F₁ rfl capD W₁
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181' (by omega) (by omega)
  have i₁ : Holds m₁ 183 (i + 1) := holds_frame F₁ c183 (by omega) (by omega)

  have mid : MemSpec (iteCell 69 (dCand36 bfs (symPar33 (.auxiliary t))) skipStmt) m₁
      fun k m' ↦
        BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
        AccAt36 m' (acc36Base n) (L.piece p).card
          (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1)) (cumRows36 ctx L u j t p)))
          (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
            (cumRows36 ctx L u j t p v).length) ∧
        Holds m' 181 g ∧ Holds m' 183 (i + 1) ∧
        FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m₁ m' ∧
        ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
          BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
            (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
        k ≤ 4 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + x) := by
    unfold Holds at fl
    rw [hsucc, sum_union36 hdisj]
    by_cases hdg : DenseGrp L ctx.Δ g
    · have hle : ¬ L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      refine MemSpec.iteCell_zero fl ?_
      refine MemSpec.mono (cand36_spec (Ps := Ps) (padD := padD) (T := T) hcg hbfs pre₁ acc₁
        (by omega) hp hpP ht g₁ hdg hΔ hd (hpad g)) ?_
      rintro k m' ⟨pre', acc', g', F', rec, hk⟩
      have i' : Holds m' 183 (i + 1) := holds_frame F' i₁ (by omega) fun w ↦ by
        have := ctl36_off n 183 (by omega) (by omega); tauto
      refine ⟨pre', ?_, g', i', F', rec, ?_⟩
      · rw [Nat.mul_add, ← Nat.add_assoc]; exact acc'
      · unfold candCost36
        simp only [hG, ↓reduceDIte]
        rw [← hgdef]
        simp only [hdg, ↓reduceIte]
        omega
    · have hle : L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      have he := hBatch_some_empty ctx L (j : ℕ) ((t : ℕ) + 1) p hdg
      refine MemSpec.iteCell_nonzero fl (ofNat_word_ne_zero (by omega) (by omega)) ?_
      refine MemSpec.mono (skipStmt_spec m₁) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨pre₁, ?_, g₁, i₁, FrameOn.refl _ _, fun h ↦ by rw [he] at h; simp at h, ?_⟩
      · rw [he, Finset.union_empty, Finset.sum_empty, Nat.add_zero]; exact acc₁
      · unfold candCost36
        simp only [hG, ↓reduceDIte]
        rw [← hgdef]
        simp only [hdg, ↓reduceIte]
        omega
  refine MemSpec.bind mid ?_
  rintro k₂ m₂ ⟨pre₂, acc₂, g₂, i₂, F₂, rec, hk₂⟩
  have capD' : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := by
    rw [hsucc, sum_union36 hdisj]; omega
  refine MemSpec.bind (addConstCell_spec (dst := 181) (k := 1) (a := L.pieceGrpStart p + x)
    g₂ (by omega) (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨rfl, rfl⟩
  have F₃ : FrameOn (fun a ↦ a = 181) m₂ (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) := by vr_frame
  have W₃ : ∀ a, a = 181 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega, by omega,
    by omega⟩
  have i₃ : Holds (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183 (i + 1) :=
    holds_frame F₃ i₂ (by omega) (by omega)
  unfold Holds at i₃
  refine MemSpec.mono (subConstCell_spec (dst := 183) (k := 1) (a := i + 1) i₃ (by omega)
    (by omega) (by omega) (by omega)) ?_
  rintro k₄ m₄ ⟨rfl, rfl⟩
  have F₄ : FrameOn (fun a ↦ a = 181 ∨ a = 183) m₂ (cellUpdate (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 - 1)))) := by vr_frame
  have W₄ : ∀ a, a = 181 ∨ a = 183 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega,
    by omega, by omega⟩
  refine ⟨batchPre36_misc hbfs pre₂ F₄ W₄, acc36_misc acc₂ F₄ rfl capD' W₄, by vr_val, by vr_val,
    ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))).trans
      (F₄.mono fun a h ↦ Or.inr (by omega)), fun h hne ↦ rec hne, by omega⟩

@[expose] public def loop36W (n a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183 ∨ batch36Writes n a ∨ acc36W n a

public theorem sv36_loop_off (n a : ℕ) (h : loop36W n a) : ¬ (sv36 n ≤ a ∧ a < sv36 n + 3) := by
  have e := (sv36_eq n).1
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  rcases h with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact sv36_off n a (Or.inl h)
  · exact sv36_off n a (Or.inr (Or.inl h))

set_option maxHeartbeats 64000000 in

public theorem loop36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₁ x₂ x₃ : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p 0) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p 0,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p)) (c183 : Holds m 183 (L.pieceGrpCount p))
    (s₁ : Holds m (sv36 n) x₁) (s₂ : Holds m (sv36 n + 1) x₂) (s₃ : Holds m (sv36 n + 2) x₃)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (whileCell 183 (body36 bfs (symPar33 (.auxiliary t)))) m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
      FrameOn (loop36W n) m m' ∧
      (∀ g : Fin L.G, (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
      k ≤ ∑ y ∈ Finset.range (L.pieceGrpCount p),
          (100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + y)) + 3 := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have hGle := hv.pieceGrp_le p
  have Gn := st.sizes.2.2
  have eS := (sv36_eq n).1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  set cnt := L.pieceGrpCount p with hcnt
  set sg := L.pieceGrpStart p with hsg
  let Inv : ℕ → Mem (wordWidth 96 n) → ℕ → Prop := fun i m' a ↦
    i ≤ cnt ∧ BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
    AccAt36 m' (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (cnt - i))
        (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (cnt - i),
        (cumRows36 ctx L u j t p v).length) ∧
    Holds m' 181 (sg + (cnt - i)) ∧ Holds m' 183 i ∧
    Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
    FrameOn (loop36W n) m m' ∧
    (∀ g : Fin L.G, (g : ℕ) < sg + (cnt - i) →
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
      BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
    a ≤ ∑ y ∈ Finset.range (cnt - i),
      (100 + candCost36 cg T ctx L raw Ps padS padD u j t p (sg + y))
  have start : Inv cnt m 0 := by
    refine ⟨le_rfl, pre, ?_, ?_, c183, s₁, s₂, s₃, FrameOn.refl _ _, fun g hg _ ↦ ?_, by simp⟩
    · rw [Nat.sub_self]; exact acc
    · rw [Nat.sub_self, Nat.add_zero]; exact c181
    · rw [Nat.sub_self, Nat.add_zero] at hg
      exfalso
      obtain ⟨v, hv'⟩ := ‹(hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty›
      have := owned_of_nonempty hv (j : ℕ) ((t : ℕ) + 1) p ⟨v, hv'⟩
      omega
  refine MemSpec.mono (MemSpec.whileCell_acc (slot := 183) Inv (by omega)
    (fun i m' a h ↦ ⟨by have := h.1; omega, h.2.2.2.2.1⟩) ?_ start) ?_
  · rintro i m₁ a ⟨hi, pre₁, acc₁, c181₁, c183₁, s₁₁, s₂₁, s₃₁, F₁, rec₁, ha⟩
    have ex : cnt - i = cnt - (i + 1) + 1 := by omega
    refine MemSpec.mono (body36_spec (Ps := Ps) (padD := padD) (T := T) hcg hbfs pre₁ acc₁ c181₁
      c183₁ (by omega) hp hpP ht hΔ hd hpad) ?_
    rintro k m₂ ⟨pre₂, acc₂, c181₂, c183₂, F₂, rec₂, hk⟩
    have off : ∀ q, q < 3 → ¬ loop36W n (sv36 n + q) := fun q hq w ↦
      sv36_loop_off n _ w ⟨by omega, by omega⟩
    have off0 : ¬ loop36W n (sv36 n) := fun w ↦ sv36_loop_off n _ w ⟨le_rfl, by omega⟩
    refine ⟨by omega, pre₂, ?_, ?_, c183₂, holds_frame F₂ s₁₁ (by omega) off0,
      holds_frame F₂ s₂₁ (by omega) (off 1 (by omega)),
      holds_frame F₂ s₃₁ (by omega) (off 2 (by omega)), F₁.trans F₂, fun g hg hne ↦ ?_, ?_⟩
    · rw [ex]; exact acc₂
    · rw [ex]; exact c181₂
    · rw [ex] at hg
      by_cases hgx : (g : ℕ) < sg + (cnt - (i + 1))
      · exact rec₁ g hgx hne
      · have e : g = ⟨sg + (cnt - (i + 1)), by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at hne ⊢
        exact rec₂ _ hne
    · have hk' : k ≤ 96 + candCost36 cg T ctx L raw Ps padS padD u j t p
          (sg + (cnt - (i + 1))) := hk
      rw [ex, Finset.sum_range_succ]
      omega
  · rintro k m' ⟨a', ⟨-, pre', acc', -, -, s₁', s₂', s₃', F', rec', ha'⟩, hk⟩
    rw [Nat.sub_zero, done36_all hv] at acc'
    rw [Nat.sub_zero] at ha' rec'
    refine ⟨pre', acc', s₁', s₂', s₃', F', fun g hne ↦ rec' g ?_ hne, by omega⟩
    have := owned_of_nonempty hv (j : ℕ) ((t : ℕ) + 1) p hne
    omega

end Body

section Main

variable {n : ℕ}

@[expose] public def hLoop36 (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq save36 (.seq svCtl36 (.seq acc36Init (.seq sCand36 (.seq ldG36
    (.seq (whileCell 183 (body36 bfs (symPar33 (.auxiliary t)))) (.seq acc36Export rsCtl36))))))

@[expose] public def type36PortWrites (n a : ℕ) : Prop :=
  ty31CW n 1 a ∨ a = 66 ∨ (40 ≤ a ∧ a < 70) ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191 ∨
    (sv36 n ≤ a ∧ a < sv36 n + 3) ∨ batch36Writes n a ∨ acc36W n a

public theorem type36PortWrites_round31 (n a : ℕ) (h : type36PortWrites n a) :
    round31Writes n a := by
  obtain ⟨-, b, -, -, -, -, ty, -⟩ := writes33_sub_round31 n a
  have eS := (sv36_eq n).1
  have LF := lay36_facts n
  have e28 : segBase n 28 = 28 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ty (Or.inl (ty31CW_type n 1 a h))
  · subst h; unfold round31Writes; omega
  · unfold round31Writes; omega
  · subst h; unfold round31Writes; omega
  · subst h; unfold round31Writes ctl74Piece low74Dir; omega
  · subst h; unfold round31Writes ctl74Piece low74Dir; omega
  · subst h; unfold round31Writes ctl74Piece low74Dir; omega
  · unfold round31Writes; omega
  · rcases h with h | h | h | h
    · have := local36_num n a h
      unfold round31Writes ctl74Piece low74Dir; omega
    · exact b _ (by decide) h
    · exact ty (stage36_frame n a h).1
    · exact ty (Or.inl (bt36CW_type n a h))
  · exact ty (acc36W_type33 n a h)

@[expose] public noncomputable def hLoop36Cost (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
      (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
    50 + (30 * (L.piece p).card + 78) + spCost36 cg ctx L raw Ps padS padD u j t p + 120 +
    (∑ y ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + y)) + 3) +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75) + 70

set_option maxHeartbeats 64000000 in

public theorem hLoop36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (hLoop36 bfs t) m fun k m' ↦ ∃ crow : Fin n → List (ℕ × ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p
        (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Holds m' 181 x₂ ∧ Holds m' 183 x₃ ∧
      Holds m' ctl31Leg (lay33Route n) ∧
      FrameOn (type36PortWrites n) m m' ∧
      k ≤ hLoop36Cost cg T ctx L raw Ps padS padD u j t p := by
  have st₀ := pre.cur.keep.static
  have hv := st₀.valid
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have big := LF.2.2.2.2.2.2.2.2.2.2
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, eB, quad, low, fit, eS'⟩ := acc36_lay n
  have hHP : routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆ L.piece p := routeSet33_sub ctx L j _ p _
  have svOff : ∀ (W : ℕ → Prop), (∀ a, W a → batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨
      a < 256) → ∀ q, q < 3 → ¬ W (sv36 n + q) := fun W hW q hq w ↦
    sv36_off n _ (hW _ w) ⟨by omega, by omega⟩
  unfold hLoop36

  refine MemSpec.bind (save36_spec hcg hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, cv, eqH, offH, pre₁, -, F₁, hk₁⟩
  have g175 : Holds m₁ 175 (pieceGround74 ctx L p).card := cv.2.2.2.2.2.1
  have W₁ : ∀ a, ty31CW n 1 a → type31Writes n a := fun a h ↦ ty31CW_type n 1 a h
  have c181₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c181
  have c183₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (svCtl36_spec pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) ?_
  rintro k₂ m₂ ⟨s₁, s₂, s₃, F₂, hk₂⟩
  have pre₂ := batchPre36_misc hbfs pre₁ F₂ fun a h ↦ by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr h)

  refine MemSpec.bind (acc36Init_spec pre₂.cur.keep.static p pre₂.c178) ?_
  rintro k₃ m₃ ⟨acc₃, -, -, F₃, hk₃⟩
  have pre₃ := batchPre36_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
  have o₃ := svOff (acc36W9 n) fun a h ↦ Or.inr (Or.inl (Or.inl h))
  have s₁₃ := holds_frame F₃ s₁ (by omega) (by simpa using o₃ 0 (by omega))
  have s₂₃ := holds_frame F₃ s₂ (by omega) (o₃ 1 (by omega))
  have s₃₃ := holds_frame F₃ s₃ (by omega) (o₃ 2 (by omega))
  have acc₃' : AccAt36 m₃ (acc36Base n) (L.piece p).card (posRow36 L p (restr36 ∅ (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card) := by
    rw [posRow36_restr_empty]; exact acc₃

  refine MemSpec.bind (sCand36_spec (Ps := Ps) (padD := padD) hcg hbfs pre₃ acc₃'
    (cap36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)) hp ht hΔ) ?_
  rintro k₄ m₄ ⟨pre₄, acc₄, F₄, recS, hk₄⟩
  rw [Finset.empty_union, ← done36_zero hv (j : ℕ) ((t : ℕ) + 1) p] at acc₄
  have o₄ := svOff (fun a ↦ batch36Writes n a ∨ acc36W n a) fun a h ↦ by tauto
  have s₁₄ := holds_frame F₄ s₁₃ (by omega) (by simpa using o₄ 0 (by omega))
  have s₂₄ := holds_frame F₄ s₂₃ (by omega) (o₄ 1 (by omega))
  have s₃₄ := holds_frame F₄ s₃₃ (by omega) (o₄ 2 (by omega))

  refine MemSpec.bind (ldG36_spec pre₄.cur.keep.static pre₄.c178) ?_
  rintro k₅ m₅ ⟨g₅, n₅, F₅, hk₅⟩
  have W₅ : ∀ a, ((40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₅ := batchPre36_misc hbfs pre₄ F₅ W₅
  have acc₅ := acc36_misc acc₄ F₅ rfl (cap36 (done36_sub ctx L j _ p 0 |>.trans hHP)) W₅
  have s₁₅ := holds_frame F₅ s₁₄ (by omega) (by omega)
  have s₂₅ := holds_frame F₅ s₂₄ (by omega) (by omega)
  have s₃₅ := holds_frame F₅ s₃₄ (by omega) (by omega)

  refine MemSpec.bind (loop36_spec (Ps := Ps) (padD := padD) (T := T) hcg hbfs pre₅ acc₅
    (by simpa using g₅) n₅ s₁₅ s₂₅ s₃₅ hp hpP ht hΔ hd hpad) ?_
  rintro k₆ m₆ ⟨pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, recD, hk₆⟩

  refine MemSpec.bind (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP)) ?_
  rintro k₇ m₇ ⟨list, -, -, -, F₇, hk₇⟩
  have pre₇ := batchPre36_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have o₇ := svOff (acc36W8 n) fun a h ↦ Or.inr (Or.inl (Or.inr h))
  have s₁₇ := holds_frame F₇ s₁₆ (by omega) (by simpa using o₇ 0 (by omega))
  have s₂₇ := holds_frame F₇ s₂₆ (by omega) (o₇ 1 (by omega))
  have s₃₇ := holds_frame F₇ s₃₆ (by omega) (o₇ 2 (by omega))

  refine MemSpec.mono (rsCtl36_spec pre₇.cur.keep.dir pre₇.cur.keep.static.dirs.dir.1 s₁₇ s₂₇
    s₃₇) ?_
  rintro k₈ m₈ ⟨r175, r181, r183, r191, F₈, hk₈⟩
  have W₈ : ∀ a, (a = 66 ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₈ := batchPre36_misc hbfs pre₇ F₈ W₈
  have list₈ : RowList74 m₈ (slotBase74 n 8) (L.pieceRows74 p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p))) := by
    rw [pieceRows74_eq_glRows]
    exact RowList74.of_same list (F₈.same fun i li _ ↦ by omega)
  have glT : glTot (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p))) (L.piece p).card =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length := by
    rw [glTot_posRow36 hv, ← Finset.sum_subset hHP fun v _ hv ↦ by simp [restr36, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [restr36, hv]
  rw [glT] at hk₇
  refine ⟨crow, eqH, offH, list₈, ?_, pre₈, r175, r181, r183, r191, ?_, ?_⟩
  · rintro (_ | g) hne
    · exact recS hne
    · exact recD g hne
  · have G₂ : FrameOn (type36PortWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
      unfold type36PortWrites; tauto
    have G₃ : FrameOn (type36PortWrites n) m₂ m₃ := F₃.mono fun a h ↦ by
      unfold type36PortWrites acc36W; tauto
    have G₄ : FrameOn (type36PortWrites n) m₃ m₄ := F₄.mono fun a h ↦ by
      unfold type36PortWrites; tauto
    have G₅ : FrameOn (type36PortWrites n) m₄ m₅ := F₅.mono fun a h ↦ by
      unfold type36PortWrites; tauto
    have G₆ : FrameOn (type36PortWrites n) m₅ m₆ := F₆.mono fun a h ↦ by
      unfold type36PortWrites; unfold loop36W at h; tauto
    have G₇ : FrameOn (type36PortWrites n) m₆ m₇ := F₇.mono fun a h ↦ by
      unfold type36PortWrites acc36W; tauto
    have G₈ : FrameOn (type36PortWrites n) m₇ m₈ := F₈.mono fun a h ↦ by
      unfold type36PortWrites; tauto
    exact ((((((((F₁.mono fun a h ↦ Or.inl h).trans G₂).trans G₃).trans G₄).trans G₅).trans
      G₆).trans G₇).trans G₈)
  · unfold hLoop36Cost
    omega

end Main

section Ledger

variable {n : ℕ}

@[expose] public noncomputable def cand36 (ctx : Section74Context n) (L : StaticData74 n)
    (j τ : ℕ) (p : Fin L.count) : Finset (Fin L.G) :=
  Finset.univ.filter fun g ↦ (hBatch ctx L ctx.Δ j τ p (some g)).Nonempty

public theorem cand36_mem_denseEnum (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (g : Fin L.G) :
    g ∈ cand36 ctx L j τ p ↔ g ∈ denseEnum36 ctx L ctx.Δ j τ p := by
  rw [mem_denseEnum36]; simp [cand36]

@[expose] public noncomputable def hLoop36Extra (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ)
    (p : Fin L.count) : ℕ :=
  cv33SetCost + (36 * n + 144 * (L.piece p).card + 278) + (30 * (L.piece p).card + 78) + 243 +
    L.pieceGrpCount p * (100 + 144 * (L.piece p).card + 198) +
    (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75)

public theorem hLoop36_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    hLoop36Cost cg T ctx L raw Ps padS padD u j t p ≤
      hRoute36Calls (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta)
        ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
        (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
        (ordS33 ctx u j t) (ordC33 ctx u j t) +
      hLoop36Extra T ctx L u j t p := by
  classical
  set C : Option (Fin L.G) → ℕ := fun b ↦ chg36 (cg + 3400) ctx L raw Ps padS padD u j t p b
    with hC
  set NE : Option (Fin L.G) → Prop := fun b ↦
    (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty with hNE

  let Cg : Fin L.G → ℕ := fun g ↦ if NE (some g) then C (some g) else 0
  let Og : Fin L.G → ℕ := fun g ↦ if NE (some g) then ordCost33 T n ctx.Δ else 0
  have per : ∀ x ∈ Finset.range (L.pieceGrpCount p),
      100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + x) ≤
        (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
        (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) + (100 + 144 * (L.piece p).card + 198) := by
    intro x _
    unfold candCost36
    by_cases hx : L.pieceGrpStart p + x < L.G
    · simp only [hx, ↓reduceDIte, Cg, Og]
      by_cases hd : DenseGrp L ctx.Δ ⟨L.pieceGrpStart p + x, hx⟩
      · by_cases hn : NE (some ⟨L.pieceGrpStart p + x, hx⟩)
        · have hn' : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty := hn
          simp only [hd, hn', hn, ↓reduceIte, hC]
          omega
        · have hn' : ¬ (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty := hn
          simp only [hd, hn', hn, ↓reduceIte]
          omega
      · simp only [hd, ↓reduceIte]
        omega
    · simp only [hx, ↓reduceDIte]
      omega
  have sumC : ∑ x ∈ Finset.range (L.pieceGrpCount p), (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) ≤
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) := by
    rw [q5_sum_pieceGroups hv p Cg]
    calc ∑ g ∈ q5PieceGroups L p, Cg g ≤ ∑ g, Cg g :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) := by
          rw [cand36, Finset.sum_filter]
  have sumO : ∑ x ∈ Finset.range (L.pieceGrpCount p), (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) ≤
      (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
    rw [q5_sum_pieceGroups hv p Og]
    calc ∑ g ∈ q5PieceGroups L p, Og g ≤ ∑ g, Og g :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
          rw [cand36, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have loopS : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + x)) ≤
      ∑ x ∈ Finset.range (L.pieceGrpCount p),
        (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
      ∑ x ∈ Finset.range (L.pieceGrpCount p),
        (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) +
      L.pieceGrpCount p * (100 + 144 * (L.piece p).card + 198) := by
    refine (Finset.sum_le_sum per).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul]

  have memS : ∀ b, NE b → b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    rintro b ⟨v, hv'⟩
    obtain ⟨h1, h2⟩ := (mem_hBatch ctx L ctx.Δ j _ p).1 hv'
    exact Finset.mem_image.2 ⟨v, h1, h2⟩
  have imgS : ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) =
      ∑ b ∈ (cand36 ctx L j ((t : ℕ) + 1) p).image some, C b :=
    (Finset.sum_image fun a _ b _ h ↦ Option.some_injective _ h).symm
  have notNone : none ∉ (cand36 ctx L j ((t : ℕ) + 1) p).image some := by simp
  have subS : (cand36 ctx L j ((t : ℕ) + 1) p).image some ⊆
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hb
    exact memS _ (Finset.mem_filter.1 hg).2
  have batches : (if NE none then C none else 0) + ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g)
      ≤ ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ), C b := by
    rw [imgS]
    by_cases hn : NE none
    · simp only [hn, ↓reduceIte]
      rw [← Finset.sum_insert notNone]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset (memS none hn) subS)
    · simp only [hn, ↓reduceIte, Nat.zero_add]
      exact Finset.sum_le_sum_of_subset subS
  have sp : spCost36 cg ctx L raw Ps padS padD u j t p ≤
      (if NE none then C none else 0) + (36 * n + 144 * (L.piece p).card + 278) := by
    unfold spCost36
    by_cases hn : NE none
    · have hn' : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty := hn
      simp only [hn, hn', ↓reduceIte, hC]; omega
    · have hn' : ¬ (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty := hn
      simp only [hn, hn', ↓reduceIte]; omega
  have save := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j (prevType31 t))
  have hR : hRoute36Calls (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta)
      ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) =
      conv33Charge (cg + 3400) ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ), C b := rfl
  rw [hR]
  unfold hLoop36Cost hLoop36Extra
  omega

public theorem enum36_global {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (hΔ : 0 < ctx.Δ) (j τ : ℕ) :
    ∑ p : Fin L.count, L.pieceGrpCount p ≤ L.G ∧
    ∑ p : Fin L.count, (cand36 ctx L j τ p).card < ctx.Δ ^ 2 := by
  classical
  have disj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (q5PieceGroups L) := by
    intro p _ p' _ hpp'
    refine Finset.disjoint_left.2 fun g h h' ↦ hpp' ?_
    obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
    exact hp.symm.trans ((mem_q5PieceGroups hv p' g).1 h' v hg)
  have own : ∀ p, cand36 ctx L j τ p ⊆ q5PieceGroups L p ∩ denseGroups L ctx.Δ := by
    intro p g hg
    have hne := (Finset.mem_filter.1 hg).2
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · have := owned_of_nonempty hv j τ p hne
      simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
      exact this
    · simp only [denseGroups, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hd
      rw [hBatch_some_empty ctx L j τ p hd] at hne
      simp at hne
  refine ⟨?_, ?_⟩
  · calc ∑ p : Fin L.count, L.pieceGrpCount p = ∑ p : Fin L.count, (q5PieceGroups L p).card :=
          Finset.sum_congr rfl fun p _ ↦ (q5PieceGroups_card hv p).symm
      _ = (Finset.univ.biUnion (q5PieceGroups L)).card :=
          (Finset.card_biUnion (by simpa using disj)).symm
      _ ≤ (Finset.univ : Finset (Fin L.G)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L.G := by simp
  · have dj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (cand36 ctx L j τ) := by
      intro p _ p' _ hpp'
      exact (disj (Set.mem_univ p) (Set.mem_univ p') hpp').mono
        (fun g hg ↦ (Finset.mem_inter.1 (own p hg)).1) (fun g hg ↦ (Finset.mem_inter.1 (own p' hg)).1)
    calc ∑ p : Fin L.count, (cand36 ctx L j τ p).card
          = (Finset.univ.biUnion (cand36 ctx L j τ)).card :=
          (Finset.card_biUnion (by simpa using dj)).symm
      _ ≤ (denseGroups L ctx.Δ).card := Finset.card_le_card fun g hg ↦ by
          obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hg
          exact (Finset.mem_inter.1 (own p hp)).2
      _ < ctx.Δ ^ 2 := card_denseGroups_lt L hΔ

public theorem hLoop36_H_empty (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (U : Fin n → List (ℕ × ℕ)) (hH : routeSet33 ctx L j τ p .h = ∅) :
    restr36 (routeSet33 ctx L j τ p .h) U = (fun _ ↦ []) ∧ cand36 ctx L j τ p = ∅ ∧
    (∀ b, ¬ (hBatch ctx L ctx.Δ j τ p b).Nonempty) ∧
    ∀ {β : Type} [DecidableEq β]
      (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ)
      (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oPrev oS oC : Fin n ≃ Fin n),
      hRoute36Calls c τ (routeSet33 ctx L j τ p .h) bat π oPrev oS oC =
        c (.cumulative (τ - 1)) (routeSet33 ctx L j τ p .h) oPrev oPrev := by
  have hb : ∀ b, ¬ (hBatch ctx L ctx.Δ j τ p b).Nonempty := by
    rintro b ⟨v, hv⟩
    have := (mem_hBatch ctx L ctx.Δ j τ p).1 hv
    rw [hH] at this
    simp at this
  refine ⟨funext fun v ↦ by simp [restr36, hH], ?_, hb, fun c bat π oPrev oS oC ↦ ?_⟩
  · ext g; simp [cand36, hb]
  · unfold hRoute36Calls; rw [hH]; simp

end Ledger

end BeyondImp036Loop

#print axioms BeyondImp036Loop.sv36_eq
#print axioms BeyondImp036Loop.svCtl36_spec
#print axioms BeyondImp036Loop.rsCtl36_spec
#print axioms BeyondImp036Loop.ldG36_spec
#print axioms BeyondImp036Loop.flag36_spec
#print axioms BeyondImp036Loop.misc36_num
#print axioms BeyondImp036Loop.cur36_misc_frame
#print axioms BeyondImp036Loop.batchPre36_misc
#print axioms BeyondImp036Loop.acc36_misc
#print axioms BeyondImp036Loop.sv36_off
#print axioms BeyondImp036Loop.grp_mem_interval
#print axioms BeyondImp036Loop.done36_sub
#print axioms BeyondImp036Loop.done36_zero
#print axioms BeyondImp036Loop.done36_succ
#print axioms BeyondImp036Loop.done36_disj
#print axioms BeyondImp036Loop.done36_all
#print axioms BeyondImp036Loop.hBatch_some_empty
#print axioms BeyondImp036Loop.owned_of_nonempty
#print axioms BeyondImp036Loop.conv33Charge_lin
#print axioms BeyondImp036Loop.chg36_lin
#print axioms BeyondImp036Loop.conv33Charge_ge_leg
#print axioms BeyondImp036Loop.s11_le_conv
#print axioms BeyondImp036Loop.conv33Charge_ge
#print axioms BeyondImp036Loop.cumRows36_len
#print axioms BeyondImp036Loop.cap36
#print axioms BeyondImp036Loop.sum_union36
#print axioms BeyondImp036Loop.cand36_cost_absorb
#print axioms BeyondImp036Loop.sp36_cost_absorb
#print axioms BeyondImp036Loop.cand36_spec
#print axioms BeyondImp036Loop.sCand36_spec
#print axioms BeyondImp036Loop.ctl36_off
#print axioms BeyondImp036Loop.body36_spec
#print axioms BeyondImp036Loop.sv36_loop_off
#print axioms BeyondImp036Loop.loop36_spec
#print axioms BeyondImp036Loop.type36PortWrites_round31
#print axioms BeyondImp036Loop.hLoop36_spec
#print axioms BeyondImp036Loop.cand36_mem_denseEnum
#print axioms BeyondImp036Loop.hLoop36_reconcile
#print axioms BeyondImp036Loop.enum36_global
#print axioms BeyondImp036Loop.hLoop36_H_empty
