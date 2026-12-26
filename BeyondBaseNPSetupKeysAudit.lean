module

public import BeyondBaseNPMergeSafeAudit
public import BaseNPTarget15
public import Setup74InputAudit
public import Geom74KeysAudit
public import BeyondImp038NPCatalogueAudit
import all RealRam
import all GridSeedBfsAudit
import all Setup74InputAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPSetupKeys

open UDG.Ram BaseNPLift BaseNPMergeSafe BaselineAudit Set

section Steps

variable {w : ℕ}

private theorem setReg_at' (σ : Store w) (d : Register) (v : Value w) :
    setReg (σ.at 0) d v = (σ.writeRegisterValue d v).at 1 := by
  simp [setReg, Store.at, Store.writeRegisterValue]

private theorem regResult_next' {σ σ' : Store w} {d : Register} {res : Option (Value w)}
    (h : registerResult (σ.at 0) d res = .next (σ'.at 1)) :
    ∃ v, res = some v ∧ σ' = σ.writeRegisterValue d v := by
  cases res with
  | none => simp [registerResult] at h
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simp only [registerResult, Action.next.injEq, setReg_at'] at h
    exact (store_of_at h).symm

public theorem inv_wordToReal {d s : Register} {σ σ' : Store w}
    (h : machineStep #[.wordToReal d s] (σ.at 0) = .next (σ'.at 1)) :
    ∃ b : BitVec w, σ' = σ.writeRegisterValue d (.real (b.toNat : ℝ)) := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next' h
  rcases hs : σ.reg s with _ | a <;> simp [Store.at, hs] at hv
  cases a <;> simp [evalWordToReal] at hv
  exact ⟨_, by rw [← hv]⟩

public theorem inv_realToWord {d s : Register} {σ σ' : Store w}
    (h : machineStep #[.realToWord d s] (σ.at 0) = .next (σ'.at 1)) :
    ∃ u : BitVec w, σ' = σ.writeRegisterValue d (.word u) := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next' h
  rcases hs : σ.reg s with _ | a <;> simp [Store.at, hs] at hv
  cases a with
  | word u => simp [evalRealToWord] at hv
  | real x =>
    simp only [evalRealToWord] at hv
    split_ifs at hv
    exact ⟨_, by rw [← Option.some.inj hv]⟩

public theorem inv_wordBinaryV {op : WordBinaryOp} {d x y : Register} {σ σ' : Store w}
    (h : machineStep #[.wordBinary op d x y] (σ.at 0) = .next (σ'.at 1)) :
    ∃ a b v, σ.reg x = some a ∧ σ.reg y = some b ∧ evalWordBinary op a b = some v ∧
      σ' = σ.writeRegisterValue d v := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next' h
  rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
    simp [Store.at, hx, hy] at hv
  exact ⟨a, b, v, rfl, rfl, hv, rfl⟩

end Steps

section Next

variable {w : ℕ} {A : Set ℝ} {σ : Store w} {K : Store w → Prop}

public theorem Next.floor {d s : Register} {a : ℝ} (hs : σ.reg s = some (.real a))
    (m : ((⌊a⌋ : ℤ) : ℝ) ∈ A) (k : K (σ.writeRegisterValue d (.real ((⌊a⌋ : ℤ) : ℝ)))) :
    Next A (.realUnary .floor d s) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨a', v, ha, hv, rfl⟩ := inv_realUnary (exec_prim_step (fun _ h ↦ by cases h) run)
  rw [hs] at ha
  cases ha
  simp only [evalRealUnary, Option.some.injEq] at hv
  subst hv
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e; exact .inr m), k⟩

public theorem Next.wordToReal {d s : Register} (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ A)
    (k : ∀ b : BitVec w, K (σ.writeRegisterValue d (.real (b.toNat : ℝ)))) :
    Next A (.wordToReal d s) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨b, rfl⟩ := inv_wordToReal (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e; exact .inr (words _ b.isLt)), k b⟩

public theorem Next.realToWord {d s : Register}
    (k : ∀ u : BitVec w, K (σ.writeRegisterValue d (.word u))) :
    Next A (.realToWord d s) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨u, rfl⟩ := inv_realToWord (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e), k u⟩

public theorem Next.loadW {tag : CellTag} {d a : Register} {p v : BitVec w}
    (ha : σ.reg a = some (.word p)) (hm : σ.memory p = some (.word v))
    (k : K (σ.writeRegisterValue d (.word v))) : Next A (.load tag d a) σ K :=
  Next.load fun p' v' hp hv ↦ by
    rw [ha] at hp
    cases hp
    rw [hm] at hv
    cases hv
    exact k

public theorem Next.wordAdd {d x y : Register} {a b : BitVec w}
    (hx : σ.reg x = some (.word a)) (hy : σ.reg y = some (.word b))
    (k : K (σ.writeRegisterValue d (.word (a + b)))) : Next A (.wordBinary .add d x y) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨a', b', v, ha, hb, hv, rfl⟩ :=
    inv_wordBinaryV (exec_prim_step (fun _ h ↦ by cases h) run)
  rw [hx] at ha
  cases ha
  rw [hy] at hb
  cases hb
  simp only [evalWordBinary, Option.some.injEq] at hv
  subst hv
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e), k⟩

end Next

section Depth

variable {L : Set ℝ} {x : ℝ}

public theorem adm_floor' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) :
    ((⌊x⌋ : ℤ) : ℝ) ∈ Adm L n := by
  rw [show n = (n - 1) + 1 by omega]; exact Adm.floor_mem hx

end Depth

macro "gs2" : tactic => `(tactic| first
  | refine GT.prim (Next.loadW (by rd) (by rd) ?_)
  | refine GT.prim (Next.floor (by rd) (adm_floor' (by omega) (by adm)) ?_)
  | (refine GT.prim (Next.wordToReal (by assumption) ?_); intro _)
  | refine GT.prim (Next.wordAdd (by rd) (by rd) ?_)
  | gs
  | (refine GT.prim (Next.realToWord ?_); intro _))

section Compose

variable {w : ℕ} {A : Set ℝ}

public theorem gseq {a d : Stmt} {σ : Store w} {m : Mem w} {P : ℕ → Mem w → Prop}
    (hm : σ.memory = m) (ha : noNewS a = true) (spec : MemSpec a m P)
    (hd : ∀ m₁ k, P k m₁ → ∀ σ₁ : Store w, σ₁.memory = m₁ → GeneratesAt A d σ₁) :
    GeneratesAt A (.seq a d) σ := by
  subst hm
  exact GeneratesAt.seq (GeneratesAt.of_noNew ha σ) fun tape c k σ₁ c₁ run ↦
    hd _ _ (MemSpec.reached spec run) σ₁ rfl

public theorem gseqG {a d : Stmt} {σ : Store w} {m : Mem w} {P : ℕ → Mem w → Prop}
    (hm : σ.memory = m) (ga : GeneratesAt A a σ) (spec : MemSpec a m P)
    (hd : ∀ m₁ k, P k m₁ → ∀ σ₁ : Store w, σ₁.memory = m₁ → GeneratesAt A d σ₁) :
    GeneratesAt A (.seq a d) σ := by
  subst hm
  exact GeneratesAt.seq ga fun tape c k σ₁ c₁ run ↦ hd _ _ (MemSpec.reached spec run) σ₁ rfl

public theorem lrac_inv {dst : Register} {slot : ℕ} {σ σ₁ : Store w} {tape : BitTape}
    {c k c₁ : ℕ} (run : Exec tape (loadRankArcControl dst 7 slot) σ c k (.normal σ₁ c₁)) :
    σ₁.memory = σ.memory ∧ σ₁.reg dst = σ.memory (BitVec.ofNat w slot) := by
  unfold loadRankArcControl at run
  cases run with
  | seqNormal r1 r2 =>
    obtain ⟨-, rfl⟩ := inv_wordConst (exec_prim_step (fun _ h ↦ by cases h) r1)
    obtain ⟨p, v, hp, hv, rfl⟩ := inv_load (exec_prim_step (fun _ h ↦ by cases h) r2)
    simp only [wrv_reg, ite_true, Option.some.injEq, Value.word.injEq] at hp
    subst hp
    exact ⟨rfl, by simpa using hv.symm⟩

public theorem iteCell_gen {slot : ℕ} {x y : Stmt} {σ : Store w} {m : Mem w}
    (hm : σ.memory = m)
    (hx : ∀ σ₁ : Store w, σ₁.memory = m → GeneratesAt A x σ₁)
    (hy : ∀ (σ₁ : Store w) (v : BitVec w), σ₁.memory = m →
      m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 → GeneratesAt A y σ₁) :
    GeneratesAt A (iteCell slot x y) σ := by
  subst hm
  unfold iteCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew rfl σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨hmem, hreg⟩ := lrac_inv run
  exact GeneratesAt.ite (fun _ ↦ hx σ₁ hmem) fun v hv nz ↦
    hy σ₁ v hmem (by rw [← hreg]; exact hv) nz

public theorem whileCell_gen {slot : ℕ} {body : Stmt} {Inv : ℕ → Mem w → Prop}
    (cell : ∀ i m, Inv i m → m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)) ∧
      i < 2 ^ w)
    (step : ∀ i m, Inv (i + 1) m → MemSpec body m (fun _ m' ↦ Inv i m'))
    (gen : ∀ i (σ : Store w), Inv (i + 1) σ.memory → GeneratesAt A body σ)
    {N : ℕ} {σ : Store w} (start : Inv N σ.memory) :
    GeneratesAt A (whileCell slot body) σ := by
  unfold whileCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew rfl σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨m1, r1⟩ := lrac_inv run
  refine GeneratesAt.loop
    (P := fun τ ↦ ∃ i, Inv i τ.memory ∧ τ.reg 6 = some (.word (BitVec.ofNat w i))) ?_ ?_
    ⟨N, m1 ▸ start, by rw [r1]; exact (cell N _ start).1⟩
  · rintro τ v ⟨i, hI, hr⟩ ht nz
    rw [hr] at ht
    cases ht
    obtain _ | i := i
    · exact (nz rfl).elim
    · exact GeneratesAt.seq (gen i τ hI) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew rfl σ₂
  · rintro τ v tape c k τ' c' ⟨i, hI, hr⟩ ht nz run
    rw [hr] at ht
    cases ht
    obtain _ | i := i
    · exact (nz rfl).elim
    · cases run with
      | seqNormal r1 r2 =>
        have hI' := MemSpec.reached (step i τ.memory hI) r1
        obtain ⟨m2, r2'⟩ := lrac_inv r2
        exact ⟨i, m2 ▸ hI', by rw [r2', (cell i _ hI').1]⟩

end Compose

set_option hygiene false in
macro "gstep " e:term : tactic => `(tactic| (
  refine gseq hmem (by rfl) $e ?_
  intro _ _ hw σc hmem
  obtain ⟨-, rfl⟩ := hw))

set_option hygiene false in
macro "gstepG " g:term " ; " e:term : tactic => `(tactic| (
  refine gseqG hmem $g $e ?_
  intro _ _ hw σc hmem
  obtain ⟨-, rfl⟩ := hw))

section Setup

variable {w : ℕ} {L : Set ℝ}

public theorem halveRealDeref_gen {d srcPtr dstPtr p : ℕ} {x : ℝ} {σ : Store w}
    (src : σ.memory (BitVec.ofNat w srcPtr) = some (.word (BitVec.ofNat w p)))
    (cell : σ.memory (BitVec.ofNat w p) = some (.real x))
    (hx : x ∈ Adm L d) (two : ((2 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 1)) (halveRealDeref srcPtr dstPtr) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold halveRealDeref loadRankArcControl
  repeat' gs2
  all_goals trivial

theorem halveBody_step {n C X S : ℕ} {point : UDG.Spec.Input n} {m : Mem w}
    (ctrl : C + 8 ≤ 192) (hX : 256 ≤ X) (lay : X + 2 * n + 1 ≤ S)
    (fit : S + 2 * n + 1 < 2 ^ w) (inp : InputAt m X point) (i : ℕ) (m' : Mem w)
    (inv : HalveInv C X S point m (i + 1) m') :
    MemSpec (setup74HalveBody C) m' (fun k m'' ↦ HalveInv C X S point m i m'' ∧ k ≤ 26) := by
  obtain ⟨t, ht, c0, c1, c2, cS, done, fr⟩ := inv
  unfold Holds at c0 c1 c2 cS
  have src : m' (BitVec.ofNat w (X + 1 + t)) = some (.real (inputCoord point t)) := by
    rw [fr _ (by omega) (by omega) (by omega)]
    exact inp.coords t (by omega)
  unfold setup74HalveBody
  mstep halveRealDeref_spec c0 c1 src
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun a ha h1 h2 ↦ ?_⟩, by omega⟩
  · unfold Holds
    rw [show X + 1 + (t + 1) = X + 1 + t + 1 by omega]
    cell_read
  · unfold Holds
    rw [show S + 1 + (t + 1) = S + 1 + t + 1 by omega]
    cell_read
  · unfold Holds
    cell_read [Nat.add_sub_cancel]
  · unfold Holds
    cell_read
  · rcases Nat.lt_or_ge j t with lt | ge
    · simp (disch := omega) only [cellUpdate_other]
      exact done j lt
    · obtain rfl : j = t := by omega
      cell_read
  · simp (disch := omega) only [cellUpdate_other]
    exact fr a ha h1 h2

theorem halveInv_class {n C X S i : ℕ} {point : UDG.Spec.Input n} {m m' : Mem w}
    (ctrl : C + 8 ≤ 192) (hX : 256 ≤ X) (lay : X + 2 * n + 1 ≤ S)
    (fit : S + 2 * n + 1 < 2 ^ w) (inp : InputAt m X point)
    (two : ((2 : ℚ) : ℝ) ∈ L) (coords : ∀ j, j < 2 * n → inputCoord point j ∈ L)
    (inv : HalveInv C X S point m i m') :
    ∃ t, t + i = 2 * n ∧ Holds m' C (X + 1 + t) ∧
      (∀ j, t ≤ j → j < 2 * n →
        ∃ x ∈ Adm L 0, m' (BitVec.ofNat w (X + 1 + j)) = some (.real x)) ∧
      (∀ j, j < t → ∃ x ∈ Adm L 1, m' (BitVec.ofNat w (S + 1 + j)) = some (.real x)) := by
  obtain ⟨t, ht, c0, -, -, -, done, fr⟩ := inv
  refine ⟨t, ht, c0, fun j hj hj' ↦ ⟨_, coords j hj', ?_⟩, fun j hj ↦ ⟨_, ?_, done j hj⟩⟩
  · rw [fr _ (by omega) (by omega) (by omega)]
    exact inp.coords j hj'
  · exact Adm.div_mem (d := 0) (coords j (by omega)) two

theorem halveBody_gen {n C X S i : ℕ} {point : UDG.Spec.Input n} {m : Mem w} {σ : Store w}
    (ctrl : C + 8 ≤ 192) (hX : 256 ≤ X) (lay : X + 2 * n + 1 ≤ S)
    (fit : S + 2 * n + 1 < 2 ^ w) (inp : InputAt m X point)
    (two : ((2 : ℚ) : ℝ) ∈ L) (coords : ∀ j, j < 2 * n → inputCoord point j ∈ L)
    (inv : HalveInv C X S point m (i + 1) σ.memory) :
    GeneratesAt (Adm L 1) (setup74HalveBody C) σ := by
  obtain ⟨t, ht, c0, -, -, -, -, fr⟩ := inv
  have src : σ.memory (BitVec.ofNat w (X + 1 + t)) = some (.real (inputCoord point t)) := by
    rw [fr _ (by omega) (by omega) (by omega)]
    exact inp.coords t (by omega)
  unfold setup74HalveBody
  exact GeneratesAt.seq (halveRealDeref_gen (d := 0) c0 src (coords t (by omega)) two)
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

public theorem setup74InputProgram_gen {n C X S : ℕ} {point : UDG.Spec.Input n}
    {σ : Store w} (ctrl : C + 8 ≤ 192) (hX : cstackBase ≤ X) (lay : X + 2 * n + 1 ≤ S)
    (fit : S + 2 * n + 1 < 2 ^ w)
    (rel : Holds σ.memory dir74Relocated X) (base : Holds σ.memory (dir74Base .input) S)
    (nCell : Holds σ.memory dir74N n) (inp : InputAt σ.memory X point)
    (two : ((2 : ℚ) : ℝ) ∈ L) (coords : ∀ j, j < 2 * n → inputCoord point j ∈ L) :
    GeneratesAt (Adm L 1) (setup74InputProgram C) σ := by
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at rel base nCell inp
  unfold cstackBase at hX
  have e225 : dir74Base .input = 225 := rfl
  unfold setup74InputProgram
  rw [e225] at base ⊢
  unfold Holds dir74Relocated at rel
  unfold Holds at base
  unfold Holds dir74N at nCell
  unfold dir74Relocated dir74N
  have eval_add_self : evalWordBinary .add (.word (BitVec.ofNat w n))
      (.word (BitVec.ofNat w n)) = some (.word (BitVec.ofNat w (2 * n))) := by
    simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul]
  gstep copyWordCell_spec rel
  gstep copyWordCell_spec (by cell_read)
  gstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  gstep wordOpCells_spec (by cell_read) (by cell_read) eval_add_self
  gstep addConstCell_spec (by cell_read)
  gstep addConstCell_spec (by cell_read)
  refine whileCell_gen (Inv := HalveInv C X S point m)
    (fun i m' h ↦ by obtain ⟨t, ht, -, -, c2, -⟩ := h; exact ⟨c2, by omega⟩)
    (fun i m' h ↦ MemSpec.mono (halveBody_step ctrl hX lay fit inp i m' h) fun _ _ h ↦ h.1)
    (fun i τ h ↦ halveBody_gen ctrl hX lay fit inp two coords h) (N := 2 * n) ?_
  rw [hmem]
  exact ⟨0, by omega, by unfold Holds; cell_read, by unfold Holds; cell_read,
    by unfold Holds; cell_read, by unfold Holds; cell_read, fun j hj ↦ absurd hj (by omega),
    fun a ha h1 h2 ↦ by simp (disch := omega) only [Nat.add_zero, cellUpdate_other]⟩

end Setup

section Leaves

variable {n : ℕ} {point : UDG.Spec.Input n}

public abbrev C₀ : Set ℚ := BaseNPTarget.constants15_8

public theorem C₀_eq : C₀ = BaseNPTarget.constants15_8 := rfl

@[expose] public def D_setup : ℕ := 1

@[expose] public def D_keys : ℕ := 8

public theorem coord_mem_leaves (w : ℕ) (v : Fin n) :
    (point v).1 ∈ realLeaves C₀ w point ∧ (point v).2 ∈ realLeaves C₀ w point :=
  ⟨.inl (.inl ⟨v, .inl rfl⟩), .inl (.inl ⟨v, .inr rfl⟩)⟩

public theorem two_mem_leaves' (w : ℕ) : ((2 : ℚ) : ℝ) ∈ realLeaves C₀ w point :=
  .inl (.inr ⟨2, by simp [C₀, BaseNPTarget.constants15_8], rfl⟩)

public theorem half_mem_leaves (w : ℕ) : ((1 / 2 : ℚ) : ℝ) ∈ realLeaves C₀ w point :=
  .inl (.inr ⟨1 / 2, by simp [C₀, BaseNPTarget.constants15_8], rfl⟩)

public theorem word_mem_leaves (w : ℕ) : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ realLeaves C₀ w point :=
  fun k hk ↦ .inr ⟨k, hk, rfl⟩

public theorem inputCoord_mem_leaves (w : ℕ) {j : ℕ} (hj : j < 2 * n) :
    inputCoord point j ∈ realLeaves C₀ w point := by
  have hj2 : j / 2 < n := by omega
  unfold inputCoord
  rw [dite_eq_left hj2]
  split_ifs
  · exact (coord_mem_leaves w _).1
  · exact (coord_mem_leaves w _).2

end Leaves

section SetupCase

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem setup74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point (setup74Program 128 128) σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) D_setup)
      (setup74Program 128 128) σ := by
  have input : InputAt σ.memory 0 point := h.setup_inv
  obtain ⟨lay, fit, -⟩ := setup74Input_layout n
  unfold setup74Program D_setup
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨S, rel, inp, -, -⟩ :=
    MemSpec.reached (setup74Dir_spec (C := 128) (by norm_num) input) run
  exact setup74InputProgram_gen (by norm_num) (by unfold cstackBase; omega) lay fit rel
    (S.dir.2.2.2.2 .input) S.dir.1 inp (two_mem_leaves' _)
    (fun j hj ↦ inputCoord_mem_leaves _ hj)

end SetupCase

section KeysBlocks

variable {w : ℕ} {L : Set ℝ}

public theorem pointCell74_gen {e P cx cy p : ℕ} {x y : ℝ} {σ : Store w}
    (ptr : σ.memory (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (xC : σ.memory (BitVec.ofNat w p) = some (.real x))
    (yC : σ.memory (BitVec.ofNat w (p + 1)) = some (.real y))
    (hx : x ∈ Adm L e) (hy : y ∈ Adm L e) (two : ((2 : ℚ) : ℝ) ∈ Adm L e) :
    GeneratesAt (Adm L (e + 2)) (pointCell74 P cx cy) σ := by
  have yC' : σ.memory (BitVec.ofNat w p + BitVec.ofNat w 1) = some (.real y) := by
    rw [BitVec.ofNat_add_ofNat]
    exact yC
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold pointCell74 computeHalfUnitCell
  repeat' gs2
  all_goals trivial

public theorem extremeCell74_gen {op : RealBinaryOp} (hop : op = .sub ∨ op = .add)
    {d dst src : ℕ} {x y : ℝ} {σ : Store w}
    (dC : σ.memory (BitVec.ofNat w dst) = some (.real x))
    (sC : σ.memory (BitVec.ofNat w src) = some (.real y))
    (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (extremeCell74 op dst src) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  rcases hop with rfl | rfl <;>
  · unfold extremeCell74
    repeat' gs2
    all_goals trivial

public theorem keyCell74_gen {d dst xS yS mxS myS wS : ℕ} {X X0 Y Y0 : ℝ} {σ : Store w}
    (xC : σ.memory (BitVec.ofNat w xS) = some (.real X))
    (mxC : σ.memory (BitVec.ofNat w mxS) = some (.real X0))
    (yC : σ.memory (BitVec.ofNat w yS) = some (.real Y))
    (myC : σ.memory (BitVec.ofNat w myS) = some (.real Y0))
    (hX : X ∈ Adm L d) (hX0 : X0 ∈ Adm L d) (hY : Y ∈ Adm L d) (hY0 : Y0 ∈ Adm L d) :
    GeneratesAt (Adm L (d + 1)) (keyCell74 dst xS yS mxS myS wS) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold keyCell74
  repeat' gs2
  all_goals trivial

public theorem spanCheck74_gen {d dst nS axS AxS ayS AyS : ℕ} {ax Ax ay Ay : ℝ} {σ : Store w}
    (axC : σ.memory (BitVec.ofNat w axS) = some (.real ax))
    (AxC : σ.memory (BitVec.ofNat w AxS) = some (.real Ax))
    (ayC : σ.memory (BitVec.ofNat w ayS) = some (.real ay))
    (AyC : σ.memory (BitVec.ofNat w AyS) = some (.real Ay))
    (hax : ax ∈ Adm L d) (hAx : Ax ∈ Adm L d) (hay : ay ∈ Adm L d) (hAy : Ay ∈ Adm L d)
    (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ Adm L (d + 1)) :
    GeneratesAt (Adm L (d + 1)) (spanCheck74 dst nS axS AxS ayS AyS) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold spanCheck74
  repeat' gs2
  all_goals trivial

end KeysBlocks

local macro "gframe" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact GeomKeys74Frame.refl _
  | refine GeomKeys74Frame.update ?_ (by omega) (by omega))))

section KeysLoops

variable {w : ℕ} {L : Set ℝ}

@[expose] public def CellIn (L : Set ℝ) (d : ℕ) (m : Mem w) (a : ℕ) : Prop :=
  ∃ x, m (BitVec.ofNat w a) = some (.real x) ∧ x ∈ Adm L d

public theorem cell_adm {n : ℕ} {point : Fin n → ℝ × ℝ}
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (v : Fin n) : ((cellX74 point v : ℤ) : ℝ) ∈ Adm L 3 ∧ ((cellY74 point v : ℤ) : ℝ) ∈ Adm L 3 := by
  have two' : (2 : ℝ) ∈ Adm L 1 := Adm.mono L (Nat.zero_le 1) (by simpa using two)
  simp only [cellX74, cellY74, halfUnitCell]
  exact ⟨Adm.floor_mem (d := 2) (Adm.mul_mem two' (hp v).1),
    Adm.floor_mem (d := 2) (Adm.mul_mem two' (hp v).2)⟩

public theorem geomMin74_attained {n : ℕ} (f : Fin n → ℤ) (hn : 0 < n) :
    ∃ v, f v = geomMin74 f := by
  unfold geomMin74
  rw [dite_eq_left hn]
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  exact ⟨u, hu.symm⟩

public theorem scanInv_class {C n I KB i : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem w}
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (inv : GeomScanInv74 C n I KB point m0 i m) :
    CellIn L 3 m (C + 2) ∧ CellIn L 3 m (C + 3) ∧ CellIn L 3 m (C + 4) ∧ CellIn L 3 m (C + 5) := by
  obtain ⟨-, -, -, -, a, b, A, B, ca, cb, cA, cB, ex, ey⟩ := inv
  obtain ⟨u1, h1⟩ := ex.2.1
  obtain ⟨u2, h2⟩ := ey.2.1
  obtain ⟨u3, h3⟩ := ex.2.2
  obtain ⟨u4, h4⟩ := ey.2.2
  refine ⟨⟨_, ca, ?_⟩, ⟨_, cb, ?_⟩, ⟨_, cA, ?_⟩, ⟨_, cB, ?_⟩⟩
  · rw [← h1]; exact (cell_adm hp two u1).1
  · rw [← h2]; exact (cell_adm hp two u2).2
  · rw [← h3]; exact (cell_adm hp two u3).1
  · rw [← h4]; exact (cell_adm hp two u4).2

public theorem keyInv_class {C n I KB i : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem w}
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (hn : 0 < n) (inv : GeomKeyInv74 C n I KB point m0 i m) :
    CellIn L 3 m (C + 2) ∧ CellIn L 3 m (C + 3) := by
  obtain ⟨-, -, -, -, -, -, cmx, cmy, -, -⟩ := inv
  obtain ⟨u1, h1⟩ := geomMin74_attained (cellX74 point) hn
  obtain ⟨u2, h2⟩ := geomMin74_attained (cellY74 point) hn
  exact ⟨⟨_, cmx, by rw [← h1]; exact (cell_adm hp two u1).1⟩,
    ⟨_, cmy, by rw [← h2]; exact (cell_adm hp two u2).2⟩⟩

public theorem scanBody_gen {C n I KB i : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    {σ : Store w} (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB)
    (top : KB + n ≤ 2 ^ w) (input : InputAt m0 I point)
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 0)
    (inv : GeomScanInv74 C n I KB point m0 (i + 1) σ.memory) :
    GeneratesAt (Adm L 8) (geomScanBody74 C) σ := by
  obtain ⟨⟨a, ca, da⟩, ⟨b, cb, db⟩, ⟨A, cA, dA⟩, ⟨B, cB, dB⟩⟩ := scanInv_class hp two inv
  obtain ⟨hi, fr, cC, cP, -⟩ := inv
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at fr cC cP ca cb cA cB
  have hD : dir74Disc = 210 := rfl
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  obtain ⟨dx, dy⟩ := cell_adm hp two ⟨n - (i + 1), hj⟩
  have half3 : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 3 := Adm.mono L (Nat.zero_le 3) half
  have mono38 : Adm L (3 + 5) ⊆ Adm L 8 := subset_rfl
  unfold geomScanBody74
  gstepG (GeneratesAt.mono (Adm.mono L (show 1 + 2 ≤ 8 by norm_num))
      (pointCell74_gen (e := 1) (by rw [hmem]; exact cP) (by rw [hmem]; exact xC)
        (by rw [hmem]; exact yC) (hp _).1 (hp _).2 (Adm.mono L (Nat.zero_le 1) two))) ;
    (pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC)
  gstepG (extremeCell74_gen (d := 3) (Or.inl rfl) (by rw [hmem]; cell_read [Holds])
      (by rw [hmem]; cell_read [Holds]) da dx half3) ;
    (minCell74_spec (by cell_read [Holds]) (by cell_read [Holds]))
  gstepG (extremeCell74_gen (d := 3) (Or.inl rfl) (by rw [hmem]; cell_read [Holds])
      (by rw [hmem]; cell_read [Holds]) db dy half3) ;
    (minCell74_spec (by cell_read [Holds]) (by cell_read [Holds]))
  gstepG (extremeCell74_gen (d := 3) (Or.inr rfl) (by rw [hmem]; cell_read [Holds])
      (by rw [hmem]; cell_read [Holds]) dA dx half3) ;
    (maxCell74_spec (by cell_read [Holds]) (by cell_read [Holds]))
  gstepG (extremeCell74_gen (d := 3) (Or.inr rfl) (by rw [hmem]; cell_read [Holds])
      (by rw [hmem]; cell_read [Holds]) dB dy half3) ;
    (maxCell74_spec (by cell_read [Holds]) (by cell_read [Holds]))
  exact GeneratesAt.of_noNew (by rfl) σc

public theorem keyBody_gen {C n I KB i : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    {σ : Store w} (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB)
    (top : KB + n ≤ 2 ^ w) (input : InputAt m0 I point)
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (inv : GeomKeyInv74 C n I KB point m0 (i + 1) σ.memory) :
    GeneratesAt (Adm L 8) (geomKeyBody74 C) σ := by
  have hn : 0 < n := by have := inv.1; omega
  obtain ⟨⟨a, ca, da⟩, ⟨b, cb, db⟩⟩ := keyInv_class hp two hn inv
  obtain ⟨hi, fr, cC, cP, -⟩ := inv
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at fr cC cP ca cb
  have hD : dir74Disc = 210 := rfl
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  obtain ⟨dx, dy⟩ := cell_adm hp two ⟨n - (i + 1), hj⟩
  unfold geomKeyBody74
  gstepG (GeneratesAt.mono (Adm.mono L (show 1 + 2 ≤ 8 by norm_num))
      (pointCell74_gen (e := 1) (by rw [hmem]; exact cP) (by rw [hmem]; exact xC)
        (by rw [hmem]; exact yC) (hp _).1 (hp _).2 (Adm.mono L (Nat.zero_le 1) two))) ;
    (pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC)
  refine GeneratesAt.seq (GeneratesAt.mono (Adm.mono L (show 3 + 1 ≤ 8 by norm_num))
    (keyCell74_gen (d := 3) (by rw [hmem]; cell_read [Holds]) (by rw [hmem]; cell_read [Holds])
      (by rw [hmem]; cell_read [Holds]) (by rw [hmem]; cell_read [Holds]) dx da dy db))
    fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

end KeysLoops

section KeysMain

variable {w : ℕ} {L : Set ℝ}

public theorem geomKeys74_gen {C n I B : ℕ} {point : Fin n → ℝ × ℝ} {σ : Store w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ geomKeyBase74 B n)
    (top : geomKeyBase74 B n + n ≤ 2 ^ w) (hn : 0 < n)
    (nCell : Holds σ.memory dir74N n) (iCell : Holds σ.memory (dir74Base .input) I)
    (bCell : Holds σ.memory (dir74Base .bfsWork) B) (input : InputAt σ.memory I point)
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1)
    (two : ((2 : ℚ) : ℝ) ∈ Adm L 0) (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 0)
    (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ Adm L 0) :
    GeneratesAt (Adm L 8) (geomKeys74 C) σ := by
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at nCell iCell bCell input
  have hN : dir74N = 193 := rfl
  have hD : dir74Disc = 210 := rfl
  have hI : dir74Base .input = 225 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  have hKB : geomKeyBase74 B n = B + 34 * n + 82 := rfl
  generalize geomKeyBase74 B n = KB at hiI top hKB
  unfold geomKeys74
  gstep copyWordCell_spec nCell
  refine iteCell_gen hmem (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁) fun σc v hmem _ _ ↦ ?_
  have xC0 : m (BitVec.ofNat w (I + 1)) = some (.real (point ⟨0, hn⟩).1) := by
    simpa using inputAt_point_fst input ⟨0, hn⟩
  have yC0 : m (BitVec.ofNat w (I + 1 + 1)) = some (.real (point ⟨0, hn⟩).2) := by
    simpa using inputAt_point_snd input ⟨0, hn⟩
  unfold geomMain74
  gstep addConstCell_spec (by cell_read [Holds])
  gstepG (GeneratesAt.mono (Adm.mono L (show 1 + 2 ≤ 8 by norm_num))
      (pointCell74_gen (e := 1) (by rw [hmem]; cell_read [Holds]) (by rw [hmem]; cell_read [Holds])
        (by rw [hmem]; cell_read [Holds]) (hp _).1 (hp _).2 (Adm.mono L (Nat.zero_le 1) two))) ;
    (pointCell74_spec (q := point ⟨0, hn⟩) (by cell_read [Holds]) (by cell_read [Holds])
      (by cell_read [Holds]))
  gstep copyRealCell_spec (by cell_read [Holds])
  gstep copyRealCell_spec (by cell_read [Holds])
  have e0 : I + 1 + 2 * (n - n) = I + 1 := by omega
  have s0 : n - n = 0 := Nat.sub_self n
  have start : GeomScanInv74 C n I KB point m n σc.memory := by
    rw [hmem]
    exact ⟨le_rfl, by gframe, by cell_read [Holds], by cell_read [Holds, e0],
      cellX74 point ⟨0, hn⟩, cellY74 point ⟨0, hn⟩, cellX74 point ⟨0, hn⟩,
      cellY74 point ⟨0, hn⟩, by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by rw [s0]; exact Ext74.init _ _,
      by rw [s0]; exact Ext74.init _ _⟩
  have half3 : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 3 := Adm.mono L (Nat.zero_le 3) half
  refine gseqG hmem
    (whileCell_gen (Inv := GeomScanInv74 C n I KB point m)
      (fun i m' h ↦ ⟨h.2.2.1, by have := h.1; omega⟩)
      (fun i m' h ↦ MemSpec.mono (geomScanBody74_step ctrl lowI hiI top input i m' h)
        fun _ _ h ↦ h.1)
      (fun i τ h ↦ scanBody_gen ctrl lowI hiI top input hp two half h) start)
    (geomScanLoop74 (m0 := m) ctrl lowI hiI top input (hmem ▸ start)) ?_
  intro m₂ k₁ post σc hmem
  obtain ⟨⟨_, ca', da⟩, ⟨_, cb', db⟩, ⟨_, cA', dA⟩, ⟨_, cB', dB⟩⟩ :=
    scanInv_class (L := L) hp two post.1
  obtain ⟨⟨-, fr₂, -, -, a, b, A, B', ca, cb, cA, cB, ex, ey⟩, hk₁⟩ := post
  rw [Nat.sub_zero] at ex ey
  have nC₂ : Holds m₂ dir74N n := by
    rw [Holds, fr₂ dir74N (by omega) (by omega) (by omega) (by omega)]
    exact nCell
  have iC₂ : Holds m₂ (dir74Base .input) I := by
    rw [Holds, fr₂ (dir74Base .input) (by omega) (by omega) (by omega) (by omega)]
    exact iCell
  have bC₂ : Holds m₂ (dir74Base .bfsWork) B := by
    rw [Holds, fr₂ (dir74Base .bfsWork) (by omega) (by omega) (by omega) (by omega)]
    exact bCell
  gstepG (GeneratesAt.mono (Adm.mono L (show 3 + 1 ≤ 8 by norm_num))
      (spanCheck74_gen (d := 3) (by rw [hmem]; exact ca') (by rw [hmem]; exact cA')
        (by rw [hmem]; exact cb') (by rw [hmem]; exact cB') da dA db dB
        fun k hk ↦ Adm.mono L (Nat.zero_le _) (words k hk))) ;
    (spanCheck74_spec (N := n) nC₂ ca cA cb cB)
  by_cases P : (A : ℝ) - a ≤ ((n + n : ℕ) : ℝ) ∧ (B' : ℝ) - b ≤ ((n + n : ℕ) : ℝ)
  · have ok := (geomSpan74_iff_ext ex ey).mp P
    rw [ite_eq_left P] at hmem
    refine iteCell_gen hmem (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁)
      fun σc v hmem _ _ ↦ ?_
    unfold geomKeysPhase74
    gstep storeConstCell_spec
    gstep bumpCell_spec (by cell_read [Holds]) (by cell_read [Holds])
    gstep addConstCell_spec (by cell_read [Holds])
    gstep copyWordCell_spec (by cell_read [Holds])
    gstep bumpCell_spec (by cell_read [Holds]) (by cell_read [Holds])
    gstep addConstCell_spec (by cell_read [Holds])
    gstep addConstCell_spec (by cell_read [Holds])
    gstep copyWordCell_spec (by cell_read [Holds])
    have eW : n + n + 1 = 2 * n + 1 := by omega
    have eQ : B + 34 * n + 82 = KB + (n - n) := by omega
    have kstart : GeomKeyInv74 C n I KB point m n σc.memory := by
      rw [hmem]
      exact ⟨le_rfl, by gframe, by cell_read [Holds], by cell_read [Holds, e0],
        by cell_read [Holds, eQ], by cell_read [Holds, eW],
        by rw [ex.min_eq]; cell_read [Holds], by rw [ey.min_eq]; cell_read [Holds],
        by cell_read [Holds], fun v hv ↦ absurd hv (by omega)⟩
    exact whileCell_gen (Inv := GeomKeyInv74 C n I KB point m)
      (fun i m' h ↦ ⟨h.2.2.1, by have := h.1; omega⟩)
      (fun i m' h ↦ MemSpec.mono (geomKeyBody74_step ctrl lowI hiI top input ok i m' h)
        fun _ _ h ↦ h.1)
      (fun i τ h ↦ keyBody_gen ctrl lowI hiI top input hp two h) kstart
  · rw [ite_eq_right P] at hmem
    refine iteCell_gen hmem (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁)
      fun σc v _ hv nz ↦ ?_
    have h0 : cellUpdate m₂ (C + 8) (.word (BitVec.ofNat w 0)) (BitVec.ofNat w (C + 8)) =
        some (.word (BitVec.ofNat w 0)) := by cell_read
    rw [h0] at hv
    simp only [Option.some.injEq, Value.word.injEq] at hv
    exact (nz (by rw [← hv]; simp)).elim

end KeysMain

section KeysCase

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem geomKeys74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point (geomKeys74 128) σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) D_keys) (geomKeys74 128) σ := by
  have e := h.keys_inv
  obtain ⟨dn, -, -, -, db⟩ := e.setup.dir
  have low := low_le_seg n
  have fits := bfs74_private_fits n
  have sfit := static74_fits n
  have cells := bp74Cells_eq n
  have spare : bp74Spare n = 32 + 32 * (n + 1) := by
    unfold bp74Spare bp74ListB bp74ListA bp74Stamp
    rw [bp74Static_eq]
    ring
  have kb := geomKeyBase74_eq_spare n
  have hin : regionBase n .input = seg n := by
    unfold regionBase segBase Region74.index
    ring
  have hbw : regionBase n .bfsWork = 4 * seg n := by
    unfold regionBase segBase Region74.index
    ring
  have two := two_mem_leaves' (point := point) (wordWidth 96 n)
  have hp : ∀ v, (halfCoordinates (point v)).1 ∈ Adm (realLeaves C₀ (wordWidth 96 n) point) 1 ∧
      (halfCoordinates (point v)).2 ∈ Adm (realLeaves C₀ (wordWidth 96 n) point) 1 := fun v ↦
    ⟨Adm.div_mem (d := 0) (coord_mem_leaves _ v).1 two,
      Adm.div_mem (d := 0) (coord_mem_leaves _ v).2 two⟩
  unfold D_keys
  refine geomKeys74_gen (C := 128) (B := regionBase n .bfsWork) (by norm_num) ?_ ?_ ?_ e.pos dn
    (db .input) (db .bfsWork) e.input hp two (half_mem_leaves _) (word_mem_leaves _)
  · omega
  · unfold geomKeyBase74
    omega
  · rw [kb]
    generalize (10 * Nat.clog 2 (n + 2) + 4) * (2 * n + 1) = X at cells
    omega

end KeysCase

section Negative

public theorem growing_bound_not_uniform : ¬ ∃ D : ℕ, ∀ k : ℕ, 3 + 5 * k ≤ D := by
  rintro ⟨D, h⟩
  have := h D
  omega

public theorem halving_chain_escapes {L : Set ℝ} (fin : L.Finite) (D : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∃ k : ℕ, x / 2 ^ k ∉ Adm L D := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have inj : Function.Injective (fun k : ℕ ↦ x / 2 ^ k) := by
    intro i j hij
    have h1 : x * ((2 : ℝ) ^ i)⁻¹ = x * ((2 : ℝ) ^ j)⁻¹ := by simpa [div_eq_mul_inv] using hij
    have h2 := inv_inj.mp (mul_left_cancel₀ hx h1)
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2)
  exact Set.infinite_range_of_injective inj
    ((adm_finite fin D).subset (by rintro _ ⟨k, rfl⟩; exact hall k))

end Negative

end UDG.Ram.BaseNPSetupKeys

section Audit
open UDG.Ram.BaseNPSetupKeys
#print axioms inv_wordToReal
#print axioms inv_realToWord
#print axioms inv_wordBinaryV
#print axioms Next.floor
#print axioms Next.wordToReal
#print axioms Next.realToWord
#print axioms Next.loadW
#print axioms Next.wordAdd
#print axioms gseq
#print axioms gseqG
#print axioms lrac_inv
#print axioms iteCell_gen
#print axioms whileCell_gen
#print axioms halveRealDeref_gen
#print axioms halveBody_step
#print axioms halveInv_class
#print axioms halveBody_gen
#print axioms setup74InputProgram_gen
#print axioms inputCoord_mem_leaves
#print axioms C₀_eq
#print axioms setup74_generatesAt
#print axioms pointCell74_gen
#print axioms extremeCell74_gen
#print axioms keyCell74_gen
#print axioms spanCheck74_gen
#print axioms cell_adm
#print axioms geomMin74_attained
#print axioms scanInv_class
#print axioms keyInv_class
#print axioms scanBody_gen
#print axioms keyBody_gen
#print axioms geomKeys74_gen
#print axioms geomKeys74_generatesAt
#print axioms growing_bound_not_uniform
#print axioms halving_chain_escapes
end Audit
