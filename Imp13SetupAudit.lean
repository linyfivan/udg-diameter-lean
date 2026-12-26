module

public import Imp13PrefixAudit
public import Imp13LayoutAudit
public import Imp12OrderRamAudit
import all RealRam
import all BaselineTarget

namespace ImproveAudit

open BaselineAudit UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def setup31Extra (C : ℕ) : Stmt :=

  .seq (copyWordCell dir74N C)
  (.seq (storeConstCell 50 (C + 1))
  (.seq (storeConstCell 8 (C + 2))
  (.seq (ordShrinkProgram C)
  (.seq (copyWordCell (C + 8) dir31S)

  (.seq (storeConstCell 0 C)
  (.seq (wordOpCells .eq (C + 1) dir74N C)
  (.seq (wordOpCells .add (C + 2) dir74N (C + 1))
  (.seq (clogCell dir31D (C + 2))

  (.seq (storeConstCell 6 C)
  (.seq (mulCells dir31SixN C dir74N)
  (.seq (wordOpCells .add (C + 2) dir31SixN (C + 1))
  (.seq (clogCell dir31Bits (C + 2))

  (.seq (storeConstCell 5 C)
  (.seq (mulCells C C dir74Delta)
  (.seq (addConstCell C C 1)
  (.seq (storeConstCell 72 (C + 1))
  (.seq (mulCells C C (C + 1))
  (.seq (addConstCell C C 1)
  (.seq (mulCells C C dir31D)
  (.seq (mulCells dir31Nu C dir31S)

  (.seq (storeConstCell 35 C)
  (.seq (mulCells dir31ConvFrame C dir74Seg)
  (.seq (storeConstCell 28 C)
  (.seq (mulCells dir31OrdRec C dir74Seg)
  (.seq (storeConstCell 27 C)
  (.seq (mulCells dir31Draws C dir74Seg)
  (.seq (storeConstCell 30 C)
  (.seq (mulCells dir31RepTab C dir74Seg)
  (.seq (storeConstCell 29 C) (mulCells dir31Ord C dir74Seg))))))))))))))))))))))))))))))

@[expose] public def setup31ExtraSteps (n : ℕ) : ℕ :=
  170 * lay31S n + 4 * lay31D n + 4 * lay31Bits n + 505

@[expose] public def Su31W (C i : ℕ) : Prop := (C ≤ i ∧ i < C + 9) ∨ (211 ≤ i ∧ i < 221)

private theorem su31_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

private theorem su31_eval_eq0 {w a : ℕ} (ha : a < 2 ^ w) (one : 1 < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w 0)) =
      some (.word (BitVec.ofNat w (if a = 0 then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha (by omega)]
  by_cases h : a = 0
  · subst h; simp [bitWord]
  · simp [bitWord, h]

private theorem su31_clog_flag (x n : ℕ) (h : x = 0 ↔ n = 0) :
    Nat.clog 2 (x + if n = 0 then 1 else 0) = Nat.clog 2 x := by
  by_cases hn : n = 0
  · have hx : x = 0 := h.mpr hn
    subst hx
    simp [hn]
  · simp [hn]

private theorem su31_clogCell {w dst src N v : ℕ} {m : Mem w} (width : 1 < w) (pos : 0 < N)
    (fit : N < 2 ^ w) (cell : m (BitVec.ofNat w src) = some (.word (BitVec.ofNat w N)))
    (e : Nat.clog 2 N = v) (srcFits : src < 2 ^ w) (dstFits : dst < 2 ^ w) :
    MemSpec (clogCell dst src) m
      (Writes (4 * v + 8) (cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst e
  exact clogCell_spec width pos fit cell srcFits dstFits

local macro "su31_read" : tactic => `(tactic| first
  | ((simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero, one_mul]) <;>
      first | rfl | assumption)
  | assumption)

public theorem setup31Extra_spec_gen {w n C : ℕ} {m : Mem w} (ctrl : C + 9 ≤ 192)
    (width : 1 < w) (big : 256 + n < 2 ^ w) (six : 6 * n + 1 < 2 ^ w)
    (pfit : 2 * 25 * (shrinkU 25 8 n + 1) ^ 8 < 2 ^ w)
    (nCell : Holds m dir74N n) (sCell : Holds m dir74Seg (seg n))
    (dCell : Holds m dir74Delta (p31Delta n)) :
    MemSpec (setup31Extra C) m fun k m' ↦
      Dir31Extra m' n ∧ FrameOn (Su31W C) m m' ∧ k ≤ setup31ExtraSteps n := by
  have eD : Nat.clog 2 (n + if n = 0 then 1 else 0) = lay31D n :=
    su31_clog_flag n n Iff.rfl
  have eB : Nat.clog 2 (6 * n + if n = 0 then 1 else 0) = lay31Bits n :=
    su31_clog_flag (6 * n) n (by omega)
  have posD : 0 < n + if n = 0 then 1 else 0 := by split_ifs <;> omega
  have posB : 0 < 6 * n + if n = 0 then 1 else 0 := by split_ifs <;> omega
  have fitD : (n + if n = 0 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  have fitB : (6 * n + if n = 0 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  have eNu : ((5 * p31Delta n + 1) * 72 + 1) * lay31D n * shrinkS 25 8 n = lay31Nu n := by
    unfold lay31Nu lay31K lay31S
    ring
  have eF : lay31ConvFrame n = 35 * seg n := rfl
  have eR : lay31OrdRec n = 28 * seg n := rfl
  have eW : lay31Draws n = 27 * seg n := rfl
  have eT : lay31RepTab n = 30 * seg n := rfl
  have eO : lay31Ord n = 29 * seg n := rfl
  simp only [Holds, dir74N, dir74Seg, dir74Delta] at nCell sCell dCell
  unfold setup31Extra Dir31Extra FrameOn Su31W dir74N dir74Seg dir74Delta dir31S dir31D dir31SixN
    dir31Bits dir31Nu dir31ConvFrame dir31OrdRec dir31Draws dir31RepTab dir31Ord
  rw [eF, eR, eW, eT, eO, ← eNu]
  mstep copyWordCell_spec nCell
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (ordShrinkProgram_spec (c := 25) (d := 8) (K := n) (C := C) (by norm_num)
    (by norm_num) (by omega) (by omega) (by omega) pfit
    (by su31_read) (by su31_read) (by su31_read)) ?_
  rintro k₁ m₁ ⟨-, s8, K₁, hk₁⟩
  have hU := ord_shrinkU_succ_le (c := 25) (d := 8) (K := n)
  have rd : ∀ i, i < 2 ^ w → (i < C ∨ C + 9 ≤ i) →
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := fun i hi h ↦ by
    rw [K₁.read hi (Nat.zero_le _) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  have n₁ : m₁ (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) :=
    (rd 193 (by omega) (by omega)).trans nCell
  have s₁ : m₁ (BitVec.ofNat w 195) = some (.word (BitVec.ofNat w (seg n))) :=
    (rd 195 (by omega) (by omega)).trans sCell
  have d₁ : m₁ (BitVec.ofNat w 196) = some (.word (BitVec.ofNat w (p31Delta n))) :=
    (rd 196 (by omega) (by omega)).trans dCell
  mstep copyWordCell_spec s8
  mstep storeConstCell_spec
  mstep wordOpCells_spec (by su31_read) (by su31_read) (su31_eval_eq0 (by omega) (by omega))
  mstep wordOpCells_spec (by su31_read) (by su31_read) su31_eval_add
  mstep su31_clogCell width posD fitD (by su31_read) eD (by omega) (by omega)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep wordOpCells_spec (by su31_read) (by su31_read) su31_eval_add
  mstep su31_clogCell width posB fitB (by su31_read) eB (by omega) (by omega)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep addConstCell_spec (by su31_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep addConstCell_spec (by su31_read)
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by su31_read) (by su31_read)
  mstep storeConstCell_spec
  mlast mulCells_spec (by su31_read) (by su31_read)
  refine ⟨⟨by su31_read, by su31_read, by su31_read, by su31_read, by su31_read, by su31_read,
    by su31_read, by su31_read, by su31_read, by su31_read⟩, ?_, ?_⟩
  · intro i hi hW
    simp (disch := omega) only [cellUpdate_other]
    exact rd i hi (by omega)
  · unfold setup31ExtraSteps lay31S
    omega

public theorem setup31Extra_spec {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 9 ≤ 192)
    (nCell : Holds m dir74N n) (sCell : Holds m dir74Seg (seg n))
    (dCell : Holds m dir74Delta (p31Delta n)) :
    MemSpec (setup31Extra C) m fun k m' ↦
      Dir31Extra m' n ∧ FrameOn (Su31W C) m m' ∧ k ≤ setup31ExtraSteps n := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have six : 6 * n + 1 < 2 ^ wordWidth 96 n := by
    have q := quadratic_le_seg n
    have s := seg_lt n
    nlinarith
  have width : 1 < wordWidth 96 n := by
    by_contra h
    have : 2 ^ wordWidth 96 n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact setup31Extra_spec_gen ctrl width big six (ordShrink_word_fit le_rfl) nCell sCell dCell

public theorem setup31ExtraSteps_le (n : ℕ) : setup31ExtraSteps n ≤ 700 * (n + 1) := by
  have hS := lay31_shrinkS_le n
  have hD := lay31_clog_le n
  have hB := lay31_clog_le (6 * n)
  unfold setup31ExtraSteps lay31S lay31D lay31Bits
  omega

public structure SetupDir31X {w : ℕ} (m : Mem w) (n : ℕ) : Prop extends SetupDir31 m n where
  extra : Dir31Extra m n

public theorem SetupDir31X.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir31X m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir31X m' n :=
  ⟨h.toSetupDir31.of_same s fits,
    h.extra.of_same s (by unfold low74Dir; omega) (by unfold cstackBase; omega)
      (by unfold cstackBase at fits; omega)⟩

public theorem su31_same_of_frameOn {w lo hi : ℕ} {W : ℕ → Prop} {m m' : Mem w}
    (f : FrameOn W m m') (off : ∀ i, lo ≤ i → i < hi → ¬ W i) : Same lo hi m m' :=
  fun i fi li ui ↦ f i fi (off i li ui)

public theorem Dir31Extra.of_frameOn {w n : ℕ} {W : ℕ → Prop} {m m' : Mem w}
    (d : Dir31Extra m n) (f : FrameOn W m m') (off : ∀ i, 211 ≤ i → i < 221 → ¬ W i)
    (fits : 221 ≤ 2 ^ w) : Dir31Extra m' n :=
  d.of_same (su31_same_of_frameOn f off) le_rfl le_rfl fits

@[expose] public def W31Extra (i : ℕ) : Prop := (128 ≤ i ∧ i < 176) ∨ (211 ≤ i ∧ i < 221)

public theorem SetupDir31.of_extraFrame {w n : ℕ} {m m' : Mem w} (h : SetupDir31 m n)
    (f : FrameOn W31Extra m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir31 m' n := by
  unfold cstackBase at fits
  have rd : ∀ a v, 192 ≤ a → a < 256 → (a < 211 ∨ 221 ≤ a) → Holds m a v → Holds m' a v :=
    fun a v h1 h2 h3 hv ↦ (f a (by omega) (by unfold W31Extra; omega)).trans hv
  obtain ⟨dn, dc, ds, dd, db⟩ := h.dir
  refine ⟨⟨rd _ _ (by decide) (by decide) (by decide) dn, rd _ _ (by decide) (by decide)
    (by decide) dc, rd _ _ (by decide) (by decide) (by decide) ds,
    rd _ _ (by decide) (by decide) (by decide) dd, fun r ↦ ?_⟩,
    rd _ _ (by decide) (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) (by decide) h.rho, rd _ _ (by decide) (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) (by decide) h.bits,
    rd _ _ (by decide) (by decide) (by decide) h.small⟩
  have := r.index_lt
  unfold region74Count at this
  exact rd _ _ (by unfold dir74Base; omega) (by unfold dir74Base; omega)
    (by unfold dir74Base; omega) (db r)

@[expose] public def Extra31Stage (X : Stmt) (b : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (m : Mem (wordWidth 96 n)), SetupDir31 m n →
    MemSpec X m fun k m' ↦ Dir31Extra m' n ∧ FrameOn W31Extra m m' ∧ k ≤ b n

public theorem setup31Extra_stage : Extra31Stage (setup31Extra 128) setup31ExtraSteps := by
  intro n m setup
  obtain ⟨dn, -, ds, dd, -⟩ := setup.dir
  refine MemSpec.mono (setup31Extra_spec (C := 128) (by norm_num) dn ds dd) ?_
  rintro k m' ⟨d, f, hk⟩
  refine ⟨d, f.mono fun i hi ↦ ?_, hk⟩
  unfold Su31W at hi
  unfold W31Extra
  omega

@[expose] public def main31PrefixW (X : Stmt) : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128) (.seq X (iteCell dir74N main74Zero main74Geom)))

@[expose] public def main31W (X cont : Stmt) : Stmt :=
  .seq (main31PrefixW X) (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def main31PrefixX : Stmt := main31PrefixW (setup31Extra 128)

@[expose] public def main31X (cont : Stmt) : Stmt := main31W (setup31Extra 128) cont

public theorem main31PrefixX_eq : main31PrefixX =
    .seq (setup74Program 128 128)
      (.seq (pr31Patch 128) (.seq (setup31Extra 128) (iteCell dir74N main74Zero main74Geom))) :=
  rfl

public structure Main31AtX {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop extends Main31At point σ0 L where
  extra : Dir31Extra σ0.memory n

private theorem su31_iteCell_holds {w slot a : ℕ} {x y : Stmt} {σ : Store w} (tape : BitTape)
    (c : ℕ) (fits : slot < 2 ^ w) (afits : a < 2 ^ w) (cell : Holds σ.memory slot a) :
    ∃ s : Store w, s.memory = σ.memory ∧
      (a = 0 →
        (∀ {k : ℕ} {r : ℕ∞}, Exec tape x s c k (.returned r) →
          Exec tape (iteCell slot x y) σ c (k + 3) (.returned r)) ∧
        (∀ {k : ℕ} {σ' : Store w} {c' : ℕ}, Exec tape x s c k (.normal σ' c') →
          Exec tape (iteCell slot x y) σ c (k + 4) (.normal σ' c'))) ∧
      (a ≠ 0 → ∀ {k : ℕ} {out : Outcome w}, Exec tape y s c k out →
          Exec tape (iteCell slot x y) σ c (k + 3) out) := by
  obtain ⟨s, e, r0, m, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := c)
    0 7 fits cell
  refine ⟨s, m, fun ha ↦ ⟨fun {k r} h ↦ ?_, fun {k σ' c'} h ↦ ?_⟩, fun ha {k out} h ↦ ?_⟩
  · subst ha
    have run := Exec.seqNormal e (Exec.iteZeroReturned (x := x) (y := y) (by rw [r0]; rfl) h)
    rw [show 2 + (k + 1) = k + 3 by omega] at run
    exact run
  · subst ha
    have run := Exec.seqNormal e (Exec.iteZeroNormal (x := x) (y := y) (by rw [r0]; rfl) h)
    rw [show 2 + (k + 2) = k + 4 by omega] at run
    exact run
  · have run := Exec.seqNormal e (Exec.iteNonzero (x := x) (y := y) r0
      (ofNat_word_ne_zero (by omega) afits) h)
    rw [show 2 + (k + 1) = k + 3 by omega] at run
    exact run

private theorem su31_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

private theorem su31_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : Pr31PatchFrame 128 m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine ⟨(f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      h.size, fun j hj ↦ ?_⟩
  exact (f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      (h.coords j hj)

private theorem su31_inputAt_of_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : FrameOn W31Extra m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine su31_inputAt_of_same h (su31_same_of_frameOn (lo := regionBase n .input)
    (hi := regionBase n .input + 2 * n + 1) f fun i li _ ↦ ?_) (by omega) le_rfl (by omega)
  unfold W31Extra
  omega

private theorem su31_setupDir31X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir31X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir31X m' n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have hKB : cstackBase ≤ bfsPrivate74 n + bp74Spare n := by
    unfold cstackBase bfsPrivate74; omega
  have cs : cstackBase ≤ 2 ^ wordWidth 96 n := by unfold cstackBase; omega
  obtain ⟨s1, s2⟩ := f.same_dir (by norm_num) hKB
  have rd : ∀ a v, 192 ≤ a → a < 210 → Holds m a v → Holds m' a v := fun a v la ua hv ↦
    hv.of_same s1 (by omega) (by unfold low74Dir; omega) (by unfold dir74Disc; omega)
  refine ⟨⟨f.dir74 (by norm_num) hKB cs h.dir, rd _ _ (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) h.rho, rd _ _ (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) h.bits, rd _ _ (by decide) (by decide) h.small⟩, ?_⟩
  exact h.extra.of_same s2 (by unfold dir74Disc; omega) (by unfold cstackBase; omega)
    (by unfold cstackBase at cs; omega)

private theorem su31_setupPatchX {X : Stmt} {b : ℕ → ℕ} (hX : Extra31Stage X b) {n : ℕ}
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k1 σ1 kp σp kx σx, Exec tape (setup74Program 128 128) initial.store 0 k1 (.normal σ1 0) ∧
      Exec tape (pr31Patch 128) σ1 0 kp (.normal σp 0) ∧ Exec tape X σp 0 kx (.normal σx 0) ∧
      SetupDir31X σx.memory n ∧
      InputAt σx.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k1 ≤ setup74Steps n ∧ kp ≤ patchSteps31 n ∧ kx ≤ b n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, e1, setup1, input1, -, -, -, -, -, -, hk1⟩ :=
    setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init tape 0
      initial.store rfl
  obtain ⟨kp, σp, ep, setupP, frameP, hkp⟩ :=
    pr31Patch_spec (C := 128) (by norm_num) setup1 tape 0 σ1 rfl
  obtain ⟨kx, σx, ex, extraX, frameX, hkx⟩ := hX n σp.memory setupP tape 0 σp rfl
  exact ⟨k1, σ1, kp, σp, kx, σx, e1, ep, ex,
    ⟨setupP.of_extraFrame frameX (by unfold cstackBase; omega), extraX⟩,
    su31_inputAt_of_extra (su31_inputAt_of_patch input1 frameP) frameX, hk1, hkp, hkx⟩

public theorem su31Body_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir31X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p31Delta n) = 0) (conn : (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (c : ℕ) :
    ∃ k σ0 L, Exec tape main74Body σ c k (.normal σ0 c) ∧ Main31AtX point σ0 L ∧
      k ≤ produceSteps31 n + pr31SmallSteps n + 16 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
  obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
    produce74_spec31 point setup.toSetupDir31 input ready main conn tape c σ hσ
  have extra5 : Dir31Extra σ5.memory n := Dir31Extra.of_frameOn (W := Produce74Frame n)
    setup.extra f5 (fun i l u ↦ by
    unfold Produce74Frame segBase; omega) f221
  have static5' : Static74 σ5.memory (pr31Ctx point L) L := static5
  obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
    (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
  have extra6 : Dir31Extra σ6.memory n := extra5.of_same (lo := 211) (hi := 221)
    (fun i hi l u ↦ by
      rw [m6]
      exact cellUpdate_other _ _ hi (by unfold dir74Ans; omega) (by unfold dir74Ans; omega))
    le_rfl le_rfl f221
  have static6 : Static74 σ6.memory (pr31Ctx point L) L := by
    rw [m6]; exact static5'.cellUpdate_ans (by omega) _
  have ready6 : BfsReady74 (pr31Ctx point L).point σ6.memory := by
    rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
  have ans6 : Holds σ6.memory dir74Ans (pr31Ctx point L).E := by
    rw [m6]; exact cellUpdate_same _ _ _
  obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
    small74_spec_E static6 ready6 ans6 tape c σ6 rfl
  have extra7 : Dir31Extra σ7.memory n := Dir31Extra.of_frameOn (W := smW n) extra6 f7
    (fun i l u ↦ by
    unfold smW segBase; omega) f221
  have cost7 : k7 ≤ 10000 * (2 * p31Delta n ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
      625 * p31Delta n ^ 14 * n) + 64 * n + 115 := hk7.trans (small74_cost_le static6)
  obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
  have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
  have hΔpos : 0 < p31Delta n := by have := pr31_main_delta_ge main; omega
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p31Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have hBm : L.B * n * Nat.clog 2 (n + 2) ≤
      24 * n * Nat.clog 2 (n + 2) / p31Delta n * n * Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBs)
  refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((pr31Ctx point L).Δ ^ 2)
    (table74Len (pr31Ctx point L)) (regionBase n .table), L,
    Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
    ⟨Main31At.ofPr31 ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB⟩, extra8⟩, ?_⟩
  unfold pr31SmallSteps
  generalize 24 * n * Nat.clog 2 (n + 2) / p31Delta n * n * Nat.clog 2 (n + 2) = X at hBm ⊢
  generalize L.B * n * Nat.clog 2 (n + 2) = Y at hBm cost7
  omega

private theorem su31_not_early {n : ℕ} {point : Input n} (ne : ¬ Early31 point) :
    0 < n ∧ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∧ smallFlag74 n (p31Delta n) = 0 ∧
      (UDG.Spec.unitDiskGraph point).Connected := by
  simp only [Early31, not_or, not_not] at ne
  obtain ⟨h0, ok, main, conn⟩ := ne
  exact ⟨Nat.pos_of_ne_zero h0, ok, main, conn⟩

public theorem main31DictX_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early31 point ∧
      ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main74Dict σ c k (.normal σ0 c) ∧
        Main31AtX point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps31 n + pr31SmallSteps n + 20) := by
  rcases main31Dict_run point hσ hn setup.toSetupDir31 input ok keys tape c with h | ⟨ne, -⟩
  · exact Or.inl h
  right
  obtain ⟨-, -, main, conn⟩ := su31_not_early ne
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir31X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    su31_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := su31_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  obtain ⟨k, σ0, L, e, M, hk⟩ := su31Body_main point m4 setup3 input3 ready3 main conn tape c
  refine ⟨ne, _, σ0, L, Exec.seqNormal e3 ((zero4 main).2 e), M, ?_⟩
  unfold dictSteps74
  omega

public theorem main31GeomX_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early31 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main31AtX point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps31 n + pr31SmallSteps n + 24) := by
  rcases main31Geom_run point hσ hn setup.toSetupDir31 input tape c with h | ⟨ne, -⟩
  · exact Or.inl h
  right
  obtain ⟨-, ok, -, -⟩ := su31_not_early ne
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := su31_setupDir31X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    su31_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
  obtain ⟨s3, m3, zero3, -⟩ := su31_iteCell_holds (slot := dir74Disc)
    (x := main74Dict) (y := .retInf) tape c
    (by unfold dir74Disc; omega) (by omega) flag2
  rcases main31DictX_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
    ⟨early, -⟩ | ⟨-, k, σ0, L, e, M, hk⟩
  · exact absurd early ne
  · refine ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
    unfold geomSteps74
    omega

public theorem main31PrefixW_run {X : Stmt} {b : ℕ → ℕ} (hX : Extra31Stage X b) {n : ℕ}
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early31 point ∧
      ∃ k, Exec tape (main31PrefixW X) initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n + b n) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape (main31PrefixW X) initial.store 0 k (.normal σ0 0) ∧
        Main31AtX point σ0 L ∧ k ≤ prefixSteps31 n + b n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, kp, σp, kx, σx, e1, ep, ex, setupX, inputX, hk1, hkp, hkx⟩ :=
    su31_setupPatchX hX point init tape
  have cellX : Holds σx.memory dir74N n := setupX.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := su31_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellX
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · left
    obtain ⟨s3, e3, r1, -, -⟩ := loadRankArcControl_exec (σ := s2) (slot := dir74N) (tape := tape)
      (cursor := 0) 1 7 (by unfold dir74N; omega) (by rw [m2]; exact cellX)
    have step : machineStep #[Instruction.returnFinite 1] (s3.at 0) =
        .ret (((BitVec.ofNat (wordWidth 96 n) n).toNat : ℕ) : ℕ∞) := by
      simp [machineStep, Store.at, r1]
    have val : (((BitVec.ofNat (wordWidth 96 n) n).toNat : ℕ) : ℕ∞) =
        UDG.Spec.exactDiameter point := by
      subst h0
      rw [UDG.Spec.exactDiameter_empty]
      simp
    rw [val] at step
    have runZ : Exec tape main74Zero s2 0 (2 + 1)
        (.returned (UDG.Spec.exactDiameter point)) :=
      Exec.seqNormal e3 (Exec.ret step)
    refine ⟨Or.inl h0, _, Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex
      ((zero2 h0).1 runZ))), ?_⟩
    unfold earlySteps31
    omega
  · rcases main31GeomX_run point m2 hn setupX inputX tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex
        (nz2 (by omega) e))), ?_⟩
      unfold earlySteps31
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex
        (nz2 (by omega) e))), M, ?_⟩
      unfold prefixSteps31
      omega

public theorem main31PrefixW_cases {X : Stmt} {b : ℕ → ℕ} (hX : Extra31Stage X b) {n : ℕ}
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early31 point ∧ ∀ tape, ∃ k, Exec tape (main31PrefixW X) initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n + b n) ∨
    (¬ Early31 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape (main31PrefixW X) initial.store 0 k0 (.normal σ0 0)) ∧
        Main31AtX point σ0 L ∧ k0 ≤ prefixSteps31 n + b n) := by
  by_cases early : Early31 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main31PrefixW_run hX point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main31PrefixW_run hX point init (fun _ ↦ false) with
      ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main31W_early {X : Stmt} {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape (main31PrefixW X) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main31W X cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31W X cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31W X cont).toProgram 96 point tape) ∧
      expectedSteps (main31W X cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main31W X cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main31W X cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main31W_mainPath {X : Stmt} {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape (main31PrefixW X) initial.store 0 k0 (.normal σ0 0))
    (M : Main31AtX point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main31W X cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31W X cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31W X cont).toProgram 96 point tape) ∧
      expectedSteps (main31W X cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main31Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
            (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 (main31PrefixW X) (main31W X cont)
    cont k0 0 prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main31W_mainPath_expected {X : Stmt} {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape (main31PrefixW X) initial.store 0 k0 (.normal σ0 0))
    (M : Main31AtX point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main31W X cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main31Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
          (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 (main31PrefixW X) (main31W X cont) cont
    k0 0 prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C
    continues
  simpa only [Nat.cast_zero, add_zero] using h

@[expose] public def prefixSteps31X (n : ℕ) : ℕ := prefixSteps31 n + setup31ExtraSteps n

@[expose] public def earlySteps31X (n : ℕ) : ℕ := earlySteps31 n + setup31ExtraSteps n

public theorem main31PrefixX_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early31 point ∧
      ∃ k, Exec tape main31PrefixX initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31X n) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main31PrefixX initial.store 0 k (.normal σ0 0) ∧
        Main31AtX point σ0 L ∧ k ≤ prefixSteps31X n) :=
  main31PrefixW_run setup31Extra_stage point init tape

public theorem main31PrefixX_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early31 point ∧ ∀ tape, ∃ k, Exec tape main31PrefixX initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31X n) ∨
    (¬ Early31 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main31PrefixX initial.store 0 k0 (.normal σ0 0)) ∧
        Main31AtX point σ0 L ∧ k0 ≤ prefixSteps31X n) :=
  main31PrefixW_cases setup31Extra_stage point init

public theorem main31X_early {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main31PrefixX initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31X n) :
    (∀ tape steps, observe (main31X cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31X cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31X cont).toProgram 96 point tape) ∧
      expectedSteps (main31X cont).toProgram 96 n point ≤ earlySteps31X n :=
  main31W_early cont point init runs

public theorem main31X_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main31PrefixX initial.store 0 k0 (.normal σ0 0))
    (M : Main31AtX point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main31X cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31X cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31X cont).toProgram 96 point tape) ∧
      expectedSteps (main31X cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main31Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
            (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t :=
  main31W_mainPath cont point init prefixRun M C free

public theorem main31X_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main31PrefixX initial.store 0 k0 (.normal σ0 0))
    (M : Main31AtX point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main31X cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main31Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
          (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t :=
  main31W_mainPath_expected cont point init prefixRun M C continues

public theorem main31X_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early31 point ∧
      (∀ tape steps, observe (main31X cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31X cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31X cont).toProgram 96 point tape) ∧
      expectedSteps (main31X cont).toProgram 96 n point ≤ earlySteps31X n) ∨
    (¬ Early31 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main31PrefixX initial.store 0 k0 (.normal σ0 0)) ∧
        Main31AtX point σ0 L ∧ k0 ≤ prefixSteps31X n) := by
  rcases main31PrefixX_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main31X_early cont point init runs⟩
  · exact Or.inr h

public theorem su31_add_asymptotic {ε : ℝ} (hε : 0 < ε) {f : ℕ → ℕ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (f n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((f n + setup31ExtraSteps n : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, C0, hC⟩ := h
  refine ⟨C + 700, by linarith, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  rw [Real.rpow_one] at hW
  have hs : (setup31ExtraSteps n : ℝ) ≤ 700 * ((n : ℝ) + 1) := by
    exact_mod_cast setup31ExtraSteps_le n
  have hf := hC n
  push_cast
  nlinarith

public theorem prefixSteps31X_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixSteps31X n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
  su31_add_asymptotic hε (prefixSteps31_asymptotic hε)

private theorem su31Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p31Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir31 σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    su31_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := su31_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr31Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem su31Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := su31_setupDir31X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    su31_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · have nc : ¬ (UDG.Spec.unitDiskGraph point).Connected := by
      rcases early with h | h | h | h
      · omega
      · exact absurd ok h
      · exact absurd main h
      · exact h
    rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := su31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      su31Dict_early_main point m3 hn setup2.toSetupDir31 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := su31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main31PrefixW_early_main {X : Stmt} {b : ℕ → ℕ} (hX : Extra31Stage X b) {n : ℕ}
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) (tape : BitTape) :
    ∃ k, Exec tape (main31PrefixW X) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps31 n + b n := by
  have hn : 0 < n := p31t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, kp, σp, kx, σx, e1, ep, ex, setupX, inputX, hk1, hkp, hkx⟩ :=
    su31_setupPatchX hX point init tape
  have cellX : Holds σx.memory dir74N n := setupX.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := su31_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellX
  obtain ⟨k, e, hk⟩ := su31Geom_early_main point m2 hn setupX inputX main early tape 0
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (nz2 (by omega) e))), ?_⟩
  unfold lateEarlySteps31
  omega

@[expose] public def lateEarlySteps31X (n : ℕ) : ℕ := lateEarlySteps31 n + setup31ExtraSteps n

public theorem main31X_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) :
    expectedSteps (main31X cont).toProgram 96 n point ≤ lateEarlySteps31X n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main31W_early cont point init fun tape ↦
    main31PrefixW_early_main setup31Extra_stage point init main early tape).2.2.2

public theorem lateEarlySteps31X_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps31X n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
  su31_add_asymptotic hε (lateEarlySteps31_asymptotic hε)

#print axioms setup31Extra_spec_gen
#print axioms setup31Extra_spec
#print axioms setup31ExtraSteps_le
#print axioms SetupDir31X.of_same
#print axioms su31_same_of_frameOn
#print axioms Dir31Extra.of_frameOn
#print axioms SetupDir31.of_extraFrame
#print axioms setup31Extra_stage
#print axioms main31PrefixX_eq
#print axioms su31Body_main
#print axioms main31DictX_run
#print axioms main31GeomX_run
#print axioms main31PrefixW_run
#print axioms main31PrefixW_cases
#print axioms main31W_early
#print axioms main31W_mainPath
#print axioms main31W_mainPath_expected
#print axioms main31PrefixX_run
#print axioms main31PrefixX_cases
#print axioms main31X_early
#print axioms main31X_mainPath
#print axioms main31X_mainPath_expected
#print axioms main31X_cases
#print axioms su31_add_asymptotic
#print axioms prefixSteps31X_asymptotic
#print axioms main31PrefixW_early_main
#print axioms main31X_expected_early_main
#print axioms lateEarlySteps31X_asymptotic

end ImproveAudit
