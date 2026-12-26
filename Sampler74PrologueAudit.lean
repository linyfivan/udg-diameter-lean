module

public import Top74StageAudit
public import Static74FrameAudit
public import View74BuildAudit
public import Param74ThresholdAudit
public import StructuredRandomAudit

namespace BaselineAudit
open UDG UDG.Ram UDG.Spec

private theorem pin {w : ℕ} {tape : BitTape} {st : Stmt} {σ σ₁ σ₂ : Store w} {c c₁ c₂ k k' : ℕ}
    (h : Exec tape st σ c k (.normal σ₁ c₁)) (h' : Exec tape st σ c k' (.normal σ₂ c₂)) :
    k = k' ∧ σ₁ = σ₂ ∧ c₁ = c₂ := by
  obtain ⟨hk, ho⟩ := h.deterministic h'
  obtain ⟨hs, hc⟩ := Outcome.normal.inj ho
  exact ⟨hk, hs, hc⟩

theorem bernRoundLoop_frame {w m : ℕ} {tape : BitTape} (pos : 0 < m) (fits : 2 * m < 2 ^ w) :
    ∀ {st : Stmt} {σ : Store w} {c k : ℕ} {o : Outcome w}, Exec tape st σ c k o →
      st = .loop 7 bernRound → ∀ (out : Store w) (c' : ℕ), o = .normal out c' →
      ∀ r, r ≤ m → σ.reg 1 = some (.word (BitVec.ofNat w r)) →
        σ.reg 2 = some (.word (BitVec.ofNat w m)) →
        out.memory = σ.memory ∧
          (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → out.reg x = σ.reg x) ∧
          out.reg 7 = some (.word 0) ∧
          ((∃ v : BitVec w, out.reg 4 = some (.word v)) ∨ out = σ) := by
  intro st σ c k o run
  induction run with
  | loopExit h =>
    intro hs out c' ho r _ _ _
    cases hs
    cases ho
    exact ⟨rfl, fun _ _ _ _ _ _ ↦ rfl, h, Or.inr rfl⟩
  | @loopNormal t body σ σ₁ c c₁ k₁ k₂ out v h nz bodyRun rest ih₁ ih₂ =>
    intro hs out' c' ho r hr r1 r2
    cases hs
    obtain ⟨k, mid, e, -, m1, m2, m4, -, mem, regs⟩ :=
      bernRound_exec (tape := tape) (c := c) pos hr fits r1 r2
    obtain ⟨-, rfl, rfl⟩ := pin bodyRun e
    obtain ⟨mem', regs', z7, r4'⟩ := ih₂ rfl out' c' ho _ (bernStep_le hr) m1 m2
    refine ⟨mem'.trans mem, fun x a b d e f ↦ (regs' x a b d e f).trans (regs x a b d e f), z7, ?_⟩
    rcases r4' with h4 | h4
    · exact Or.inl h4
    · subst h4; exact Or.inl ⟨_, m4⟩
  | loopReturned => intro _ _ _ ho; cases ho
  | _ => intro hs; cases hs

theorem bernoulliProgram_frame {w m r : ℕ} {σ out : Store w} {tape : BitTape} {c k c' : ℕ}
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w)
    (r1 : σ.reg 1 = some (.word (BitVec.ofNat w r)))
    (r2 : σ.reg 2 = some (.word (BitVec.ofNat w m)))
    (run : Exec tape bernoulliProgram σ c k (.normal out c')) :
    out.memory = σ.memory ∧
      (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → out.reg x = σ.reg x) ∧
      ∃ v : BitVec w, out.reg 4 = some (.word v) := by
  have oneFits : 1 < 2 ^ w := by omega
  unfold bernoulliProgram at run
  cases run with
  | seqNormal first rest =>
    obtain ⟨-, rfl, rfl⟩ := pin first (Exec.wordConst 7 oneFits)
    obtain ⟨mem, regs, z7, r4⟩ := bernRoundLoop_frame pos fits rest rfl out c' rfl r le
      (by simp [Store.writeWord, r1]) (by simp [Store.writeWord, r2])
    refine ⟨by simpa using mem, fun x a b d e f ↦ ?_, ?_⟩
    · rw [regs x a b d e f]; simp [Store.writeWord, f]
    · rcases r4 with h4 | h4
      · exact h4
      · exfalso
        rw [h4] at z7
        have : (BitVec.ofNat w 1) = 0 := by simpa [Store.writeWord] using z7
        exact one_ne_zero_bitvec oneFits (by simpa using this)

theorem bernFamilyBody_frame {w m r work p n : ℕ} {σ out : Store w} {tape : BitTape}
    {c k c' : ℕ} (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + n + 1 < 2 ^ w) (st : BernFamilyState σ m r work p (n + 1))
    (run : Exec tape (bernFamilyBody work) σ c k (.normal out c')) :
    BernFamilyState out m r work (p + 1) n ∧
      ∀ a : BitVec w, a ≠ BitVec.ofNat w (work + 1) → a ≠ BitVec.ofNat w p →
        out.memory a = σ.memory a := by
  have oneFits : 1 < 2 ^ w := by omega
  have workFits : work + 1 < 2 ^ w := by omega
  unfold bernFamilyBody at run
  cases run with | seqNormal e1 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e1 (Exec.wordConst 0 (n := work) (by omega))
  cases run with | seqNormal e2 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e2 (Exec.loadWord 1 0 (addr := BitVec.ofNat w work) (by simp)
    (by simpa using st.rCell))
  cases run with | seqNormal e3 run =>
  rename_i s3 c3 _ _
  obtain ⟨mem3, regs3, v4, r4⟩ := bernoulliProgram_frame pos le fits (by simp) (by
    simp [Store.writeWord, st.mReg]) e3
  have mem3' : s3.memory = σ.memory := by rw [mem3]; simp
  have keep (x : Register) (h0 : x ≠ 0) (h1 : x ≠ 1) (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5)
      (h7 : x ≠ 7) : s3.reg x = σ.reg x := by
    rw [regs3 x h1 h3 h4 h5 h7]
    simp [Store.writeWord, h0, h1]
  cases run with | seqNormal e4 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e4 (Exec.wordConst 0 workFits)
  cases run with | seqNormal e5 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e5 (Exec.loadWord 3 0 (addr := BitVec.ofNat w (work + 1))
    (by simp) (by simpa [mem3'] using st.pCell))
  cases run with | seqNormal e6 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e6 (Exec.storeWord 3 4 (addr := BitVec.ofNat w p) (v := v4)
    (by simp) (by simp [Store.writeWord, r4]))
  cases run with | seqNormal e7 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e7 (Exec.wordConst 5 oneFits)
  cases run with | seqNormal e8 run =>
  obtain ⟨-, rfl, rfl⟩ := pin e8 (Exec.wordBinary .add 3 3 5 (a := BitVec.ofNat w p)
    (b := BitVec.ofNat w 1) (result := BitVec.ofNat w (p + 1))
    (by simp [Store.writeWord, Store.writeCellWord]) (by simp [Store.writeWord, Store.writeCellWord])
    (by simp [evalWordBinary, BitVec.ofNat_add_ofNat]))
  cases run with | seqNormal e9 e10 =>
  obtain ⟨-, rfl, rfl⟩ := pin e9 (Exec.storeWord 0 3 (addr := BitVec.ofNat w (work + 1))
    (v := BitVec.ofNat w (p + 1)) (by simp [Store.writeWord, Store.writeCellWord])
    (by simp [Store.writeWord, Store.writeCellWord]))
  have r6 : σ.reg 6 = some (.word (BitVec.ofNat w (n + 1))) := st.count
  obtain ⟨-, rfl, rfl⟩ := pin e10 (Exec.wordBinary .sub 6 6 5 (a := BitVec.ofNat w (n + 1))
    (b := BitVec.ofNat w 1) (result := BitVec.ofNat w n)
    (by
      simp only [Store.writeWord, Store.writeCellWord]
      simp only [show (6 : Register) ≠ 0 by decide, show (6 : Register) ≠ 3 by decide,
        show (6 : Register) ≠ 5 by decide, ite_false]
      rw [keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact r6)
    (by simp [Store.writeWord, Store.writeCellWord])
    (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega)]; simp))
  have workP : BitVec.ofNat w work ≠ BitVec.ofNat w p :=
    ofNat_ne_ofNat_lt (by omega) (by omega) (by omega)
  have workW : BitVec.ofNat w work ≠ BitVec.ofNat w (work + 1) :=
    ofNat_ne_ofNat_lt (by omega) (by omega) (by omega)
  refine ⟨⟨?_, by simp [Store.writeWord], ?_, by simp [Store.writeWord, Store.writeCellWord]⟩,
    fun a ha hp ↦ ?_⟩
  · simp only [Store.writeWord, Store.writeCellWord]
    simp only [show (2 : Register) ≠ 6 by decide, show (2 : Register) ≠ 0 by decide,
      show (2 : Register) ≠ 3 by decide, show (2 : Register) ≠ 5 by decide, ite_false]
    rw [keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact st.mReg
  · simp [Store.writeWord, Store.writeCellWord, workP, workW, mem3', st.rCell]
  · simp [Store.writeWord, Store.writeCellWord, ha, hp, mem3']

theorem bernFamilyLoop_frame {w m r work : ℕ} {tape : BitTape} (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w) :
    ∀ {st : Stmt} {σ : Store w} {c k : ℕ} {o : Outcome w}, Exec tape st σ c k o →
      st = .loop 6 (bernFamilyBody work) → ∀ (out : Store w) (c' : ℕ), o = .normal out c' →
      ∀ p n, work + 2 ≤ p → p + n < 2 ^ w → BernFamilyState σ m r work p n →
        out.memory (BitVec.ofNat w (work + 1)) = some (.word (BitVec.ofNat w (p + n))) ∧
        ∀ a : BitVec w, a ≠ BitVec.ofNat w (work + 1) → (∀ j < n, a ≠ BitVec.ofNat w (p + j)) →
          out.memory a = σ.memory a := by
  intro st σ c k o run
  induction run with
  | loopExit h =>
    intro hs out c' ho p n apart room st
    cases hs
    cases ho
    have z : BitVec.ofNat w n = 0 := by
      have := st.count.symm.trans h
      simpa using this
    have n0 : n = 0 := ofNat_eq_ofNat_lt (a := n) (b := 0) (by omega) (Nat.two_pow_pos w) z
    subst n0
    exact ⟨by simpa using st.pCell, fun _ _ _ ↦ rfl⟩
  | @loopNormal t body σ σ₁ c c₁ k₁ k₂ out v h nz bodyRun rest ih₁ ih₂ =>
    intro hs out' c' ho p n apart room st
    cases hs
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero fun n0 ↦ nz ?_)
      subst n0
      have := st.count.symm.trans h
      simpa using this.symm
    obtain ⟨st', frame1⟩ := bernFamilyBody_frame pos le fits apart (by omega) st bodyRun
    obtain ⟨ptr, frame2⟩ := ih₂ rfl out' c' ho (p + 1) n' (by omega) (by omega) st'
    refine ⟨by rw [show p + (n' + 1) = p + 1 + n' by omega]; exact ptr, fun a ha hj ↦ ?_⟩
    rw [frame2 a ha fun j hj' ↦ by
      rw [show p + 1 + j = p + (j + 1) by omega]; exact hj (j + 1) (by omega)]
    exact frame1 a ha (by simpa using hj 0 (by omega))
  | loopReturned => intro _ _ _ ho; cases ho
  | _ => intro hs; cases hs

public theorem bernFamilyProgram_frame {w m r work p N : ℕ} {σ final : Store w}
    {tape : BitTape} {c k cursor : ℕ} (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w)
    (apart : work + 2 ≤ p) (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N)
    (run : Exec tape (bernFamilyProgram work) σ c k (.normal final cursor)) :
    FrameOn (fun i ↦ i = work + 1 ∨ (p ≤ i ∧ i < p + N)) σ.memory final.memory := by
  obtain ⟨-, frame⟩ := bernFamilyLoop_frame pos le fits run rfl final cursor rfl p N apart room st
  intro i fi wi
  refine frame _ (ofNat_ne_ofNat_lt fi (by omega) fun e ↦ wi (Or.inl e)) fun j hj ↦
    ofNat_ne_ofNat_lt fi (by omega) fun e ↦ wi (Or.inr ⟨by omega, by omega⟩)

@[expose] public def sampler74Prologue : Stmt :=
  .seq (.prim (.wordConst 0 dir74N)) (.seq (.prim (.load .word 2 0))
  (.seq (.prim (.wordConst 0 dir74Bits)) (.seq (.prim (.load .word 6 0))
  (.seq (.prim (.wordConst 0 dir74Rho)) (.seq (.prim (.load .word 1 0))
  (.seq (.prim (.wordConst 0 low74Sampler)) (.seq (.prim (.store 0 1))
  (.seq (.prim (.wordConst 0 (dir74Base .table))) (.seq (.prim (.load .word 1 0))
  (.seq (.prim (.wordConst 0 (low74Sampler + 1))) (.prim (.store 0 1))))))))))))

@[expose] public def sampler74PrologueStore {w : ℕ} (σ : Store w) (n ρ N p : ℕ) : Store w :=
  ((((((((((((σ.writeWord 0 (BitVec.ofNat w dir74N)).writeWord 2 (BitVec.ofNat w n)).writeWord 0
    (BitVec.ofNat w dir74Bits)).writeWord 6 (BitVec.ofNat w N)).writeWord 0
    (BitVec.ofNat w dir74Rho)).writeWord 1 (BitVec.ofNat w ρ)).writeWord 0
    (BitVec.ofNat w low74Sampler)).writeCellWord (BitVec.ofNat w low74Sampler)
    (BitVec.ofNat w ρ)).writeWord 0 (BitVec.ofNat w (dir74Base .table))).writeWord 1
    (BitVec.ofNat w p)).writeWord 0 (BitVec.ofNat w (low74Sampler + 1))).writeCellWord
    (BitVec.ofNat w (low74Sampler + 1)) (BitVec.ofNat w p))

@[expose] public def table74Len {n : ℕ} (ctx : Section74Context n) : ℕ :=
  ctx.rounds * ((2 * ctx.σ + 1) * n)

public theorem table74Len_eq {n : ℕ} {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) :
    table74Len ctx = (5 * ctx.Δ + 1) * (73 * n) := by
  have hσ : ctx.σ = 36 := by rw [paper]; rfl
  simp [table74Len, Section74Context.rounds, hσ]

public theorem table74Len_le_seg {n : ℕ} {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (le : ctx.Δ ^ 2 ≤ n) :
    table74Len ctx ≤ seg n := by
  rw [table74Len_eq paper]
  have d : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) ctx.Δ).trans le
  have q := quadratic_le_seg n
  have : (5 * ctx.Δ + 1) * (73 * n) ≤ (5 * n + 1) * (73 * n) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem sampler74_params {n : ℕ} {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (le : ctx.Δ ^ 2 ≤ n) :
    2 * n < 2 ^ wordWidth 96 n ∧ low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len ctx < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len ctx ≤ regionBase n .staticData := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := static74_fits n
  have low := low_le_seg n
  have tl := table74Len_le_seg paper le
  have q := quadratic_le_seg n
  unfold low74Sampler
  refine ⟨by nlinarith, by omega, by omega, by omega⟩

public theorem sampler74_mainPath_pos_le {n : ℕ} {ctx : Section74Context n}
    (hΔ : ctx.Δ = delta74 n) (main : smallFlag74 n (delta74 n) = 0) :
    0 < n ∧ ctx.Δ ^ 2 ≤ n := by
  have := MainPath74.two_le main
  exact ⟨by omega, hΔ ▸ MainPath74.rho_le⟩

public theorem sampler74Prologue_exec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {σ : Store (wordWidth 96 n)} (static : Static74 σ.memory ctx L) :
    let σ' := sampler74PrologueStore σ n (ctx.Δ ^ 2) (table74Len ctx) (regionBase n .table)
    (∀ tape c, Exec tape sampler74Prologue σ c 12 (.normal σ' c)) ∧
      BernFamilyState σ' n (ctx.Δ ^ 2) low74Sampler (regionBase n .table) (table74Len ctx) ∧
      FrameOn (fun i ↦ i = low74Sampler ∨ i = low74Sampler + 1) σ.memory σ'.memory ∧
      Static74 σ'.memory ctx L ∧
      (∀ point, BfsReady74 point σ.memory → BfsReady74 point σ'.memory) ∧
      (∀ ans, Holds σ.memory dir74Ans ans → Holds σ'.memory dir74Ans ans) := by
  intro σ'
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := static74_fits n
  have low := low_le_seg n
  have small : ∀ a, a < 256 → a < 2 ^ wordWidth 96 n := fun a ha ↦ by omega
  have d := static.dirs
  have hN : (5 * ctx.Δ + 1) * (73 * n) = table74Len ctx := (table74Len_eq static.paper).symm
  have nCell : σ.memory (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := d.dir.1
  have bitsCell : σ.memory (BitVec.ofNat _ dir74Bits) =
      some (.word (BitVec.ofNat _ (table74Len ctx))) := hN ▸ d.bits
  have rhoCell : σ.memory (BitVec.ofNat _ dir74Rho) = some (.word (BitVec.ofNat _ (ctx.Δ ^ 2))) :=
    d.rho
  have baseCell : σ.memory (BitVec.ofNat _ (dir74Base .table)) =
      some (.word (BitVec.ofNat _ (regionBase n .table))) := d.dir.2.2.2.2 .table
  have ne32 : ∀ a, a < 256 → a ≠ low74Sampler →
      BitVec.ofNat (wordWidth 96 n) a ≠ BitVec.ofNat _ low74Sampler := fun a ha ne ↦
    ofNat_ne_ofNat_lt (small a ha) (small low74Sampler (by decide)) ne
  have ne33 : ∀ a, a < 256 → a ≠ low74Sampler + 1 →
      BitVec.ofNat (wordWidth 96 n) a ≠ BitVec.ofNat _ (low74Sampler + 1) := fun a ha ne ↦
    ofNat_ne_ofNat_lt (small a ha) (small (low74Sampler + 1) (by decide)) ne
  have run : ∀ tape c, Exec tape sampler74Prologue σ c 12 (.normal σ' c) := by
    intro tape c
    show Exec tape sampler74Prologue σ c (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + 1))))))))))) (.normal (sampler74PrologueStore σ n (ctx.Δ ^ 2) (table74Len ctx)
      (regionBase n .table)) c)
    unfold sampler74Prologue sampler74PrologueStore
    refine Exec.seqNormal (Exec.wordConst 0 (n := dir74N) (small _ (by decide))) ?_
    refine Exec.seqNormal (Exec.loadWord 2 0 (addr := BitVec.ofNat _ dir74N)
      (v := BitVec.ofNat _ n) (by simp) (by simpa using nCell)) ?_
    refine Exec.seqNormal (Exec.wordConst 0 (n := dir74Bits) (small _ (by decide))) ?_
    refine Exec.seqNormal (Exec.loadWord 6 0 (addr := BitVec.ofNat _ dir74Bits)
      (v := BitVec.ofNat _ (table74Len ctx)) (by simp) (by simpa using bitsCell)) ?_
    refine Exec.seqNormal (Exec.wordConst 0 (n := dir74Rho) (small _ (by decide))) ?_
    refine Exec.seqNormal (Exec.loadWord 1 0 (addr := BitVec.ofNat _ dir74Rho)
      (v := BitVec.ofNat _ (ctx.Δ ^ 2)) (by simp) (by simpa using rhoCell)) ?_
    refine Exec.seqNormal (Exec.wordConst 0 (n := low74Sampler) (small _ (by decide))) ?_
    refine Exec.seqNormal (Exec.storeWord 0 1 (addr := BitVec.ofNat _ low74Sampler)
      (v := BitVec.ofNat _ (ctx.Δ ^ 2)) (by simp) (by simp [Store.writeWord])) ?_
    refine Exec.seqNormal (Exec.wordConst 0 (n := dir74Base .table) (small _ (by decide))) ?_
    refine Exec.seqNormal (Exec.loadWord 1 0 (addr := BitVec.ofNat _ (dir74Base .table))
      (v := BitVec.ofNat _ (regionBase n .table)) (by simp) ?_) ?_
    · simp only [Store.writeWord_memory, Store.writeCellWord]
      simp only [ne32 (dir74Base .table) (by decide) (by decide), ↓reduceIte]
      exact baseCell
    refine Exec.seqNormal (Exec.wordConst 0 (n := low74Sampler + 1) (small _ (by decide))) ?_
    exact Exec.storeWord 0 1 (addr := BitVec.ofNat _ (low74Sampler + 1))
      (v := BitVec.ofNat _ (regionBase n .table)) (by simp) (by simp [Store.writeWord])
  have frame : FrameOn (fun i ↦ i = low74Sampler ∨ i = low74Sampler + 1) σ.memory σ'.memory := by
    intro i fi wi
    have a : BitVec.ofNat (wordWidth 96 n) i ≠ BitVec.ofNat _ low74Sampler :=
      ofNat_ne_ofNat_lt fi (small low74Sampler (by decide)) fun e ↦ wi (Or.inl e)
    have b : BitVec.ofNat (wordWidth 96 n) i ≠ BitVec.ofNat _ (low74Sampler + 1) :=
      ofNat_ne_ofNat_lt fi (small (low74Sampler + 1) (by decide)) fun e ↦ wi (Or.inr e)
    simp [σ', sampler74PrologueStore, Store.writeCellWord, a, b]
  have wfar : ∀ i, low74Sampler + 2 ≤ i → ¬ (i = low74Sampler ∨ i = low74Sampler + 1) := by
    intro i hi h; rcases h with h | h <;> omega
  refine ⟨run, ⟨by simp [σ', sampler74PrologueStore, Store.writeWord, Store.writeCellWord],
    by simp [σ', sampler74PrologueStore, Store.writeWord, Store.writeCellWord], ?_, ?_⟩,
    frame, ?_, fun point h ↦ ?_, fun ans h ↦ ?_⟩
  · simp only [σ', sampler74PrologueStore, Store.writeWord_memory, Store.writeCellWord]
    simp only [ofNat_ne_ofNat_lt (small low74Sampler (by decide))
      (small (low74Sampler + 1) (by decide)) (by decide), ↓reduceIte]
  · simp [σ', sampler74PrologueStore, Store.writeWord, Store.writeCellWord]
  · refine static.of_frameOn (by omega) frame ?_ ?_ ?_
    · intro i li _ _
      unfold low74Dir at li
      exact wfar i (by unfold low74Sampler; omega)
    · intro i li _
      exact wfar i (by unfold low74Sampler; omega)
    · intro i li _
      exact wfar i (by unfold low74Sampler; omega)
  · refine h.of_frameOn frame fun i li _ ↦ wfar i ?_
    unfold bfsPrivate74 at li
    unfold low74Sampler
    omega
  · exact (frame.read (small dir74Ans (by decide)) (by unfold dir74Ans low74Sampler; omega)).trans h

public theorem sampler74_frame {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {point : Fin n → ℝ × ℝ} {ans : ℕ} {σ0 final : Store (wordWidth 96 n)} {tape : BitTape}
    {c k cursor : ℕ} (pos : 0 < n) (le : ctx.Δ ^ 2 ≤ n)
    (st : BernFamilyState σ0 n (ctx.Δ ^ 2) low74Sampler (regionBase n .table) (table74Len ctx))
    (static : Static74 σ0.memory ctx L) (ready : BfsReady74 point σ0.memory)
    (answer : Holds σ0.memory dir74Ans ans)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 c k (.normal final cursor)) :
    Static74 final.memory ctx L ∧ BfsReady74 point final.memory ∧
      Holds final.memory dir74Ans ans := by
  obtain ⟨fits, apart, room, below⟩ := sampler74_params static.paper le
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := static74_fits n
  have low := low_le_seg n
  have frame := bernFamilyProgram_frame pos le fits apart room st run
  have off : ∀ i, (i < regionBase n .table ∨ regionBase n .table + table74Len ctx ≤ i) →
      i ≠ low74Sampler + 1 →
      ¬ (i = low74Sampler + 1 ∨ (regionBase n .table ≤ i ∧ i < regionBase n .table +
        table74Len ctx)) := by
    intro i h ne w; rcases w with w | w <;> omega
  refine ⟨static.of_frameOn (by omega) frame (fun i li ui _ ↦ off i (Or.inl (by
      unfold cstackBase at ui; omega)) (by unfold low74Dir at li; unfold low74Sampler; omega))
    (fun i li ui ↦ off i (Or.inl ui) (by unfold low74Sampler; omega))
    (fun i li _ ↦ off i (Or.inr (by omega)) (by unfold low74Sampler; omega)),
    ready.of_frameOn frame fun i li _ ↦ off i (Or.inr (by unfold bfsPrivate74 at li; omega))
      (by unfold bfsPrivate74 at li; unfold low74Sampler; omega), ?_⟩
  exact (frame.read (by unfold dir74Ans; omega) (off _ (Or.inl (by unfold dir74Ans; omega))
    (by unfold dir74Ans low74Sampler; omega))).trans answer

public theorem storesTable_view74TableBits {n : ℕ} {ctx : Section74Context n}
    {final : Store (wordWidth 96 n)}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (le : ctx.Δ ^ 2 ≤ n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (h : StoresTable final (regionBase n .table) t) :
    View74TableBits ctx t final.memory :=
  ⟨(sampler74_params paper le).2.2.2, fun q ↦ h q⟩

public theorem sampler74_after {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {point : Fin n → ℝ × ℝ} {ans : ℕ} {σ0 final : Store (wordWidth 96 n)} {tape : BitTape}
    {c k cursor : ℕ} (pos : 0 < n) (le : ctx.Δ ^ 2 ≤ n)
    (st : BernFamilyState σ0 n (ctx.Δ ^ 2) low74Sampler (regionBase n .table) (table74Len ctx))
    (static : Static74 σ0.memory ctx L) (ready : BfsReady74 point σ0.memory)
    (answer : Holds σ0.memory dir74Ans ans)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 c k (.normal final cursor))
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (table : StoresTable final (regionBase n .table) t) :
    Static74 final.memory ctx L ∧ BfsReady74 point final.memory ∧
      Holds final.memory dir74Ans ans ∧ View74TableBits ctx t final.memory :=
  let ⟨a, b, d⟩ := sampler74_frame pos le st static ready answer run
  ⟨a, b, d, storesTable_view74TableBits static.paper le t table⟩

end BaselineAudit

#print axioms BaselineAudit.bernFamilyProgram_frame
#print axioms BaselineAudit.table74Len_eq
#print axioms BaselineAudit.table74Len_le_seg
#print axioms BaselineAudit.sampler74_params
#print axioms BaselineAudit.sampler74_mainPath_pos_le
#print axioms BaselineAudit.sampler74Prologue_exec
#print axioms BaselineAudit.sampler74_frame
#print axioms BaselineAudit.storesTable_view74TableBits
#print axioms BaselineAudit.sampler74_after
