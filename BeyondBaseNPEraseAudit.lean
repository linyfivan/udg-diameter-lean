import BeyondBaseNPLiftAudit
import BeyondBaseNPDepthPilot
import BeyondImp038NPPrefixAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace UDG.Ram.BaseNPErase

open UDG.Ram UDG.Ram.BaseNPLift BaselineAudit

section Transfer

variable {w : ℕ} {A : Set ℝ}

theorem reals_mono_of_sub {τ σ : Store w} (h : τ.Sub σ) : τ.Reals ⊆ σ.Reals := by
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · exact .inl ⟨r, h.1 r _ hr⟩
  · exact .inr ⟨a, h.2 a _ ha⟩

theorem reals_of_sub_frame {τ σ : Store w} {u s : MachineState w} (sub : u.Sub s)
    (fr : Store.Frame τ u.store σ s.store) : s.store.Reals ⊆ u.store.Reals ∪ σ.Reals := by
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · rcases hu : u.store.reg r with _ | v
    · refine .inr (.inl ⟨r, ?_⟩)
      rw [← (fr.1 r hu).2]
      exact hr
    · have e := sub.2.1 r v hu
      rw [hr] at e
      cases e
      exact .inl (.inl ⟨r, hu⟩)
  · rcases hu : u.store.memory a with _ | v
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [← (fr.2 a hu).2]
      exact ha
    · have e := sub.2.2 a v hu
      rw [ha] at e
      cases e
      exact .inl (.inr ⟨a, hu⟩)

theorem Exec.prefix_of_sub {tape : BitTape} {st : Stmt} {τ σ : Store w} {c k : ℕ}
    {out₀ : Outcome w} (run₀ : Exec tape st τ c k out₀) (sub : τ.Sub σ) {code : Program} {b : ℕ}
    (hc : Contains code b (st.compile b)) {j c' : ℕ} {s : MachineState w} (hj : j ≤ k)
    (seg : Steps (machineStep code) tape (σ.at b) c j s c') {code' : Program} {b' : ℕ}
    (hc' : Contains code' b' (st.compile b')) :
    ∃ u c'', Steps (machineStep code') tape (τ.at b') c j u c'' := by
  cases out₀ with
  | normal τ' c₀ =>
    have full : Steps (machineStep code') tape (τ.at b') c k (τ'.at (b' + st.size)) c₀ :=
      run₀.compile_correct code' b' hc'
    obtain ⟨u, c'', h1, -⟩ := steps_split (full.len_eq (show k = j + (k - j) by omega))
    exact ⟨u, c'', h1⟩
  | returned r =>
    obtain ⟨out, run, sim⟩ := run₀.sim sub
    have hout : out = .returned r := sim
    subst hout
    have hlt := Exec.steps_lt_of_returned run hc seg
    obtain ⟨s₀, c₀, k', seg₀, -, hk⟩ := run₀.compile_correct code' b' hc'
    obtain ⟨u, c'', h1, -⟩ := steps_split (seg₀.len_eq (show k' = j + (k' - j) by omega))
    exact ⟨u, c'', h1⟩

theorem GeneratesAt.of_sub {st : Stmt} {τ σ : Store w} (small : GeneratesAt A st τ)
    (sub : τ.Sub σ)
    (iso : ∀ tape c k out, Exec tape st σ c k out → ∃ out₀, Exec tape st τ c k out₀) :
    GeneratesAt A st σ := by
  intro tape c k out run code b hc j s c' hj seg
  obtain ⟨out₀, run₀⟩ := iso tape c k out run
  obtain ⟨u, c'', useg⟩ := Exec.prefix_of_sub run₀ sub hc hj seg hc
  obtain ⟨t, tseg, usub, fr⟩ := Steps.sim useg (sub.at b)
  obtain ⟨rfl, rfl⟩ := steps_det tseg seg
  have hu := small tape c k out₀ run₀ code b hc j u c'' hj useg
  intro x hx
  rcases reals_of_sub_frame usub fr hx with h | h
  · rcases hu h with h' | h'
    · exact .inl (reals_mono_of_sub sub h')
    · exact .inr h'
  · exact .inl h

end Transfer

end UDG.Ram.BaseNPErase

namespace UDG.Ram

open BaseNPLift BaseNPErase

theorem BaselineEntry38.generatesAt_of_erase {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} {A : Set ℝ} {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    (small : GeneratesAt A u.stmt (eraseU37 u σ)) : GeneratesAt A u.stmt σ :=
  BaseNPErase.GeneratesAt.of_sub small (eraseU37_sub u σ) fun tape c k out run ↦ by
    obtain ⟨k₀, out₀, out₁, run₀, run₁, sim, uniq⟩ := h.isolation tape c
    obtain ⟨rfl, -⟩ := uniq k out run
    exact ⟨out₀, run₀⟩

end UDG.Ram

namespace UDG.Ram.BaseNPErase

open UDG.Ram UDG.Ram.BaseNPLift BaselineAudit

section Reloc

variable {w : ℕ}

def shiftInstr (b : ℕ) : Instruction → Instruction
  | .jump t => .jump (t + b)
  | .branch r z nz => .branch r (z + b) (nz + b)
  | i => i

def instrReloc : Instruction → Bool
  | .jump _ => false
  | .branch .. => false
  | _ => true

def stmtReloc : Stmt → Bool
  | .prim i => instrReloc i
  | .ret _ => true
  | .retInf => true
  | .seq a d => stmtReloc a && stmtReloc d
  | .ite _ x y => stmtReloc x && stmtReloc y
  | .loop _ body => stmtReloc body

theorem shiftInstr_of_reloc {i : Instruction} (h : instrReloc i = true) (b : ℕ) :
    shiftInstr b i = i := by
  cases i <;> first | rfl | simp [instrReloc] at h

theorem compile_shift {st : Stmt} (hr : stmtReloc st = true) (a b : ℕ) :
    st.compile (a + b) = (st.compile a).map (shiftInstr b) := by
  induction st generalizing a with
  | prim i => simp [Stmt.compile, shiftInstr_of_reloc (show instrReloc i = true from hr)]
  | ret src => rfl
  | retInf => rfl
  | seq x y ihx ihy =>
    simp only [stmtReloc, Bool.and_eq_true] at hr
    simp only [Stmt.compile, List.map_append]
    rw [← ihx hr.1 a, ← ihy hr.2 (a + x.size), Nat.add_right_comm]
  | ite t x y ihx ihy =>
    simp only [stmtReloc, Bool.and_eq_true] at hr
    simp only [Stmt.compile, List.map_append, List.map_cons, List.map_nil, shiftInstr]
    rw [← ihx hr.1 (a + 1), ← ihy hr.2 (a + 2 + x.size)]
    have e1 : a + b + 1 = a + 1 + b := by omega
    have e2 : a + b + 2 + x.size = a + 2 + x.size + b := by omega
    have e3 : a + b + 2 + x.size + y.size = a + 2 + x.size + y.size + b := by omega
    rw [e3, e2, e1]
  | loop t body ih =>
    simp only [stmtReloc] at hr
    simp only [Stmt.compile, List.map_append, List.map_cons, List.map_nil, shiftInstr]
    rw [← ih hr (a + 1)]
    have e1 : a + b + 1 = a + 1 + b := by omega
    have e2 : a + b + 2 + body.size = a + 2 + body.size + b := by omega
    rw [e2, e1]

theorem fetch_shift {st : Stmt} (hr : stmtReloc st = true) {code : Program} {b : ℕ}
    (hc : Contains code b (st.compile b)) {p : ℕ} {i : Instruction}
    (hp : st.toProgram[p]? = some i) : code[p + b]? = some (shiftInstr b i) := by
  have hp' : (st.compile 0)[p]? = some i := by simpa [Stmt.toProgram] using hp
  obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.mp hp'
  have e : st.compile b = (st.compile 0).map (shiftInstr b) := by
    simpa using compile_shift hr 0 b
  have hlt' : p < (st.compile b).length := by rw [e, List.length_map]; exact hlt
  rw [Nat.add_comm, hc p hlt']
  congr 1
  simp only [e, List.getElem_map, hi]

theorem shiftPc_add (p b : ℕ) (a : Action (MachineState w) ℕ∞) :
    Action.shiftPc (p + b) a = Action.shiftPc b (Action.shiftPc p a) := by
  cases a <;> simp [Action.shiftPc, Nat.add_assoc]

theorem shiftPc_returnFinite (b : ℕ) (σ : Store w) (src : Register) :
    Action.shiftPc b (machineStep #[.returnFinite src] (σ.at 0)) =
      machineStep #[.returnFinite src] (σ.at 0) := by
  have single : (#[.returnFinite src] : Program)[(σ.at 0).pc]? = some (.returnFinite src) := rfl
  unfold machineStep
  rw [single]
  dsimp only
  split <;> rfl

theorem shiftPc_returnInfinity (b : ℕ) (σ : Store w) :
    Action.shiftPc b (machineStep #[.returnInfinity] (σ.at 0)) =
      machineStep #[.returnInfinity] (σ.at 0) := by
  have single : (#[.returnInfinity] : Program)[(σ.at 0).pc]? = some .returnInfinity := rfl
  unfold machineStep
  rw [single]
  rfl

theorem machineStep_shift {code prog : Program} {b : ℕ} (σ : Store w) {p : ℕ} {i : Instruction}
    (hp : prog[p]? = some i) (hc : code[p + b]? = some (shiftInstr b i)) :
    machineStep code (σ.at (p + b)) = Action.shiftPc b (machineStep prog (σ.at p)) := by
  have straight : ∀ i' : Instruction, prog[p]? = some i' → code[p + b]? = some i' →
      i'.IsStraight →
      machineStep code (σ.at (p + b)) = Action.shiftPc b (machineStep prog (σ.at p)) := by
    intro i' h1 h2 hs
    rw [machineStep_straight hs h2 σ, machineStep_straight hs h1 σ, shiftPc_add]
  cases i with
  | jump t =>
    rw [machineStep_jump σ hc, machineStep_jump σ hp]
    rfl
  | branch r z nz =>
    rcases hr : σ.reg r with _ | (v | x)
    · have f1 : code[(σ.at (p + b)).pc]? = some (.branch r (z + b) (nz + b)) := hc
      have f2 : prog[(σ.at p).pc]? = some (.branch r z nz) := hp
      unfold machineStep
      rw [f1, f2]
      simp [Store.at, hr, Action.shiftPc]
    · rw [machineStep_branch σ hc hr, machineStep_branch σ hp hr]
      simp only [Action.shiftPc, Store.at]
      split_ifs <;> rfl
    · have f1 : code[(σ.at (p + b)).pc]? = some (.branch r (z + b) (nz + b)) := hc
      have f2 : prog[(σ.at p).pc]? = some (.branch r z nz) := hp
      unfold machineStep
      rw [f1, f2]
      simp [Store.at, hr, Action.shiftPc]
  | returnFinite src =>
    rw [machineStep_returnFinite σ hc, machineStep_returnFinite σ hp, shiftPc_returnFinite]
  | returnInfinity =>
    rw [machineStep_returnInfinity σ hc, machineStep_returnInfinity σ hp, shiftPc_returnInfinity]
  | wordConst => exact straight _ hp hc trivial
  | realConst => exact straight _ hp hc trivial
  | wordBinary => exact straight _ hp hc trivial
  | wordNot => exact straight _ hp hc trivial
  | realBinary => exact straight _ hp hc trivial
  | realUnary => exact straight _ hp hc trivial
  | wordToReal => exact straight _ hp hc trivial
  | realToWord => exact straight _ hp hc trivial
  | load => exact straight _ hp hc trivial
  | store => exact straight _ hp hc trivial
  | readBit => exact straight _ hp hc trivial

def shiftSt (b : ℕ) (s : MachineState w) : MachineState w := { s with pc := s.pc + b }

theorem state_at (s : MachineState w) : s = s.store.at s.pc := by
  cases s
  rfl

theorem shiftSt_eq (b : ℕ) (s : MachineState w) : shiftSt b s = s.store.at (s.pc + b) := by
  cases s
  rfl

theorem fetch_of_step {prog : Program} {s : MachineState w}
    (h : machineStep prog s ≠ .fault) : ∃ i, prog[s.pc]? = some i := by
  cases hf : prog[s.pc]? with
  | none =>
    exfalso
    apply h
    unfold machineStep
    rw [hf]
  | some i => exact ⟨i, rfl⟩

theorem machineStep_shiftSt {code prog : Program} {b : ℕ}
    (hrel : ∀ p i, prog[p]? = some i → code[p + b]? = some (shiftInstr b i))
    {s : MachineState w} (h : machineStep prog s ≠ .fault) :
    machineStep code (shiftSt b s) = Action.shiftPc b (machineStep prog s) := by
  obtain ⟨i, hi⟩ := fetch_of_step h
  rw [shiftSt_eq]
  conv_rhs => rw [state_at s]
  exact machineStep_shift s.store hi (hrel _ _ hi)

theorem Steps.shift {prog code : Program} {b : ℕ}
    (hrel : ∀ p i, prog[p]? = some i → code[p + b]? = some (shiftInstr b i)) {tape : BitTape}
    {s s' : MachineState w} {c j c' : ℕ} (run : Steps (machineStep prog) tape s c j s' c') :
    Steps (machineStep code) tape (shiftSt b s) c j (shiftSt b s') c' := by
  induction run with
  | refl s c => exact .refl _ _
  | @next s t c k s' c' h _ ih =>
    have key := machineStep_shiftSt hrel (s := s) (by rw [h]; intro e; cases e)
    rw [h] at key
    exact .next key ih
  | @read s c k s' c' resume h _ ih =>
    have key := machineStep_shiftSt hrel (s := s) (by rw [h]; intro e; cases e)
    rw [h] at key
    exact .read key ih

theorem segmentGenerated_of_toProgram {A : Set ℝ} {st : Stmt} (hr : stmtReloc st = true)
    {tape : BitTape} {σ : Store w} {c k : ℕ} {out : Outcome w} (run : Exec tape st σ c k out)
    (h0 : ∀ j u c', j ≤ k → Steps (machineStep st.toProgram) tape (σ.at 0) c j u c' →
      u.store.Reals ⊆ σ.Reals ∪ A) :
    SegmentGenerated A tape st σ c k := by
  intro code b hc j s c' hj seg
  obtain ⟨u, c'', useg⟩ :=
    Exec.prefix_of_sub run (Store.Sub.refl σ) hc hj seg st.contains_toProgram
  have mseg := Steps.shift (fun p i hp ↦ fetch_shift hr hc hp) useg
  have e : shiftSt b (σ.at 0) = σ.at b := by simp [shiftSt, Store.at]
  rw [e] at mseg
  obtain ⟨rfl, rfl⟩ := steps_det mseg seg
  exact h0 j u c'' hj useg

theorem generatesAt_of_toProgram {A : Set ℝ} {st : Stmt} (hr : stmtReloc st = true)
    {σ : Store w}
    (h0 : ∀ tape c j u c', Steps (machineStep st.toProgram) tape (σ.at 0) c j u c' →
      u.store.Reals ⊆ σ.Reals ∪ A) :
    GeneratesAt A st σ :=
  fun tape c _ _ run ↦ segmentGenerated_of_toProgram hr run fun j u c' _ seg ↦ h0 tape c j u c' seg

end Reloc

section Inside

def baseNPConstants15_8 : Set ℚ := {-2, -1, 0, 1/4, 1/2, 1, 2, 3, 4, 6}

theorem stmtReloc_smallInside74 : stmtReloc smallInside74 = true := by decide

theorem smallInside74_generatesAt_of_depth2 {w : ℕ} {L : Set ℝ} (one : ((1 : ℚ) : ℝ) ∈ L)
    (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ L) {τ : Store w} (hτ : τ.Reals ⊆ Adm L 2) :
    GeneratesAt (Adm L 5) smallInside74 τ :=
  generatesAt_of_toProgram stmtReloc_smallInside74 fun _ _ _ _ _ seg ↦
    (BaseNPDepth.smallInside74_reals_bounded one words (s := τ.at 0) rfl hτ seg).trans
      Set.subset_union_right

variable {n : ℕ} {point : Spec.Input n}

theorem one_mem_leaves (w : ℕ) : ((1 : ℚ) : ℝ) ∈ realLeaves baseNPConstants15_8 w point :=
  .inl (.inr ⟨1, by simp [baseNPConstants15_8], rfl⟩)

theorem two_mem_leaves (w : ℕ) : (2 : ℝ) ∈ realLeaves baseNPConstants15_8 w point :=
  .inl (.inr ⟨2, by simp [baseNPConstants15_8], by norm_num⟩)

theorem words_mem_leaves (w : ℕ) :
    ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ realLeaves baseNPConstants15_8 w point :=
  fun k hk ↦ .inr ⟨k, hk, rfl⟩

theorem erased_inside_depth {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point smallInside74 σ) :
    (eraseU37 .inside σ).Reals ⊆ Adm (realLeaves baseNPConstants15_8 (wordWidth 96 n) point) 2 := by
  have hu : BaselineEntry38 point NPUnit37.inside.stmt σ := h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := hu.erase_reals hx
  have hj2 : j / 2 < n := by omega
  have half : ∀ y ∈ realLeaves baseNPConstants15_8 (wordWidth 96 n) point,
      y / 2 ∈ Adm (realLeaves baseNPConstants15_8 (wordWidth 96 n) point) 2 :=
    fun y hy ↦ Adm.mono _ (by norm_num) (Adm.div_mem (d := 0) hy (two_mem_leaves _))
  simp only [inputCoord, NPUnit37.inputPoint, hj2, halfCoordinates, ↓reduceDIte]
  split_ifs
  · exact half _ (.inl (.inl ⟨_, .inl rfl⟩))
  · exact half _ (.inl (.inl ⟨_, .inr rfl⟩))

theorem smallInside74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point smallInside74 σ) :
    GeneratesAt (Adm (realLeaves baseNPConstants15_8 (wordWidth 96 n) point) 5) smallInside74 σ := by
  have hu : BaselineEntry38 point NPUnit37.inside.stmt σ := h
  exact hu.generatesAt_of_erase
    (smallInside74_generatesAt_of_depth2 (one_mem_leaves _) (words_mem_leaves _)
      (erased_inside_depth h))

end Inside

section Negative

def setMemReal {w : ℕ} (σ : Store w) (a : BitVec w) (x : ℝ) : Store w :=
  ⟨σ.reg, fun a' ↦ if a' = a then some (.real x) else σ.memory a'⟩

variable {n : ℕ} {point : Spec.Input n}

theorem mem_setMemReal {w : ℕ} (σ : Store w) (a : BitVec w) (x : ℝ) :
    x ∈ (setMemReal σ a x).Reals :=
  .inr ⟨a, by simp [setMemReal]⟩

theorem nc4_entry {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point smallInside74 σ)
    {a : BitVec (wordWidth 96 n)} (ha : a ∉ NPUnit37.inside.footprint n)
    (hnw : ∀ v, σ.memory a ≠ some (.word v)) (x : ℝ) :
    BaselineEntry38 point smallInside74 (setMemReal σ a x) := by
  refine .inside (InsideEntry38.kept h.inside_inv ?_ ?_)
  · intro a' v hv
    simp only [setMemReal]
    split_ifs with e
    · subst e
      exact absurd hv (hnw v)
    · exact hv
  · intro j hj
    simp only [setMemReal]
    split_ifs with e
    · exact absurd ⟨j, hj, e.symm⟩ ha
    · rfl

theorem nc4_bound {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point smallInside74 σ)
    {a : BitVec (wordWidth 96 n)} (ha : a ∉ NPUnit37.inside.footprint n)
    (hnw : ∀ v, σ.memory a ≠ some (.word v)) (x : ℝ) :
    GeneratesAt (Adm (realLeaves baseNPConstants15_8 (wordWidth 96 n) point) 5) smallInside74
      (setMemReal σ a x) ∧ x ∈ (setMemReal σ a x).Reals :=
  ⟨smallInside74_generatesAt (nc4_entry h ha hnw x), mem_setMemReal σ a x⟩

theorem segment_start_reals {w : ℕ} {A B : Set ℝ} {st : Stmt} {σ : Store w}
    (gen : ∀ tape c k out, Exec tape st σ c k out → ∀ (code : Program) (b : ℕ),
      Contains code b (st.compile b) → ∀ (j : ℕ) (s : MachineState w) (c' : ℕ), j ≤ k →
        Steps (machineStep code) tape (σ.at b) c j s c' → s.store.Reals ⊆ B ∪ A)
    {tape : BitTape} {c k : ℕ} {out : Outcome w} (run : Exec tape st σ c k out) :
    σ.Reals ⊆ B ∪ A :=
  gen tape c k out run st.toProgram 0 st.contains_toProgram 0 (σ.at 0) c (Nat.zero_le _)
    (.refl _ _)

theorem nc4_not_narrowed {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point smallInside74 σ)
    {a : BitVec (wordWidth 96 n)} (ha : a ∉ NPUnit37.inside.footprint n)
    (hnw : ∀ v, σ.memory a ≠ some (.word v)) {x : ℝ} {A : Set ℝ}
    (hx : x ∉ (eraseU37 .inside (setMemReal σ a x)).Reals ∪ A) :
    ¬ ∀ tape c k out, Exec tape smallInside74 (setMemReal σ a x) c k out →
      ∀ (code : Program) (b : ℕ), Contains code b (smallInside74.compile b) →
        ∀ (j : ℕ) (s : MachineState (wordWidth 96 n)) (c' : ℕ), j ≤ k →
          Steps (machineStep code) tape ((setMemReal σ a x).at b) c j s c' →
            s.store.Reals ⊆ (eraseU37 .inside (setMemReal σ a x)).Reals ∪ A := by
  intro gen
  obtain ⟨k, σ', run⟩ := (nc4_entry h ha hnw x).inside_terminates (fun _ ↦ false) 0
  exact hx (segment_start_reals gen run (mem_setMemReal σ a x))

def σ5 {w : ℕ} : Store w := setR emptyStore 1 (.word (BitVec.ofNat w 0))

def st5 : Stmt := .ite 1 (.prim (.realConst 0 1)) .retInf

theorem nc5_sub {w : ℕ} : (emptyStore : Store w).Sub σ5 :=
  ⟨fun _ _ h ↦ by simp [emptyStore] at h, fun _ _ h ↦ by simp [emptyStore] at h⟩

theorem nc5_no_small_run {w : ℕ} {tape : BitTape} {c k : ℕ} {out : Outcome w} :
    ¬ Exec tape st5 (emptyStore : Store w) c k out := by
  intro run
  cases run <;> simp_all [emptyStore]

theorem nc5_small {w : ℕ} {A : Set ℝ} : GeneratesAt A st5 (emptyStore : Store w) :=
  fun _ _ _ _ run ↦ absurd run nc5_no_small_run

theorem nc5_large_run {w : ℕ} (tape : BitTape) (c : ℕ) :
    Exec tape st5 (σ5 : Store w) c 3 (.normal (setR σ5 0 (.real ((1 : ℚ) : ℝ))) c) :=
  .iteZeroNormal (k := 1) (by simp [σ5, setR])
    (.prim (straight_realConst 0 1) (step_realConst _ _ _))

theorem one_not_mem_σ5 {w : ℕ} : (1 : ℝ) ∉ (σ5 : Store w).Reals := by
  rintro (⟨r, hr⟩ | ⟨a, ha⟩)
  · simp only [σ5, setR, emptyStore] at hr
    split_ifs at hr
    simp at hr
  · simp [σ5, setR, emptyStore] at ha

theorem nc5_iso_necessary {w : ℕ} {A : Set ℝ} (hA : (1 : ℝ) ∉ A) :
    (emptyStore : Store w).Sub σ5 ∧ GeneratesAt A st5 (emptyStore : Store w) ∧
      (∃ out, Exec (fun _ ↦ false) st5 (σ5 : Store w) 0 3 out) ∧
      (¬ ∃ out₀, Exec (fun _ ↦ false) st5 (emptyStore : Store w) 0 3 out₀) ∧
      ¬ GeneratesAt A st5 (σ5 : Store w) := by
  refine ⟨nc5_sub, nc5_small, ⟨_, nc5_large_run _ 0⟩, fun ⟨_, r⟩ ↦ nc5_no_small_run r, ?_⟩
  intro h
  have hb := (h _ _ _ _ (nc5_large_run (fun _ ↦ false) 0)).final (nc5_large_run _ 0)
  rcases hb (one_mem_setR _) with h0 | h1
  · exact one_not_mem_σ5 h0
  · exact hA h1

theorem nc6_rejected :
    BaseNPDepth.chk BaseNPDepth.negCode #[BaseNPDepth.bot,
      [some 0, none, none, none, none, none, none, none],
      [some 1, none, none, none, none, none, none, none], BaseNPDepth.bot]
      BaseNPDepth.bot 0 [] = false :=
  BaseNPDepth.neg_rejected

theorem nc6_rejected_one :
    BaseNPDepth.chk BaseNPDepth.negCode #[BaseNPDepth.bot,
      [some 1, none, none, none, none, none, none, none],
      [some 2, none, none, none, none, none, none, none], BaseNPDepth.bot]
      BaseNPDepth.bot 1 [] = false :=
  BaseNPDepth.neg_rejected_one

theorem stmtReloc_jump_false : stmtReloc (.prim (.jump 0)) = false := rfl

end Negative

end UDG.Ram.BaseNPErase

section Audit
open UDG.Ram UDG.Ram.BaseNPErase
#print axioms reals_of_sub_frame
#print axioms BaseNPErase.Exec.prefix_of_sub
#print axioms BaseNPErase.GeneratesAt.of_sub
#print axioms BaselineEntry38.generatesAt_of_erase
#print axioms compile_shift
#print axioms fetch_shift
#print axioms machineStep_shift
#print axioms BaseNPErase.Steps.shift
#print axioms segmentGenerated_of_toProgram
#print axioms generatesAt_of_toProgram
#print axioms stmtReloc_smallInside74
#print axioms smallInside74_generatesAt_of_depth2
#print axioms erased_inside_depth
#print axioms smallInside74_generatesAt
#print axioms nc4_entry
#print axioms nc4_bound
#print axioms nc4_not_narrowed
#print axioms nc5_iso_necessary
#print axioms nc6_rejected
#print axioms nc6_rejected_one
end Audit
