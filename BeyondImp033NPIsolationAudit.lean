module

public import BeyondImp033NPCatalogueAudit
public import Query74CanonExportAudit
import all RealRam

namespace UDG.Ram

@[expose] public def Store.Sub {w : ℕ} (τ σ : Store w) : Prop :=
  (∀ r v, τ.reg r = some v → σ.reg r = some v) ∧
    ∀ a v, τ.memory a = some v → σ.memory a = some v

@[expose] public def MachineState.Sub {w : ℕ} (s t : MachineState w) : Prop :=
  s.pc = t.pc ∧ s.store.Sub t.store

@[expose] public def Store.Frame {w : ℕ} (τ τ' σ σ' : Store w) : Prop :=
  (∀ r, τ'.reg r = none → τ.reg r = none ∧ σ'.reg r = σ.reg r) ∧
    ∀ a, τ'.memory a = none → τ.memory a = none ∧ σ'.memory a = σ.memory a

namespace Store

variable {w : ℕ}

public theorem Sub.refl (σ : Store w) : σ.Sub σ := ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

public theorem Sub.trans {ρ τ σ : Store w} (h₁ : ρ.Sub τ) (h₂ : τ.Sub σ) : ρ.Sub σ :=
  ⟨fun r v h ↦ h₂.1 r v (h₁.1 r v h), fun a v h ↦ h₂.2 a v (h₁.2 a v h)⟩

public theorem Frame.refl (τ σ : Store w) : Frame τ τ σ σ :=
  ⟨fun _ h ↦ ⟨h, rfl⟩, fun _ h ↦ ⟨h, rfl⟩⟩

public theorem Frame.trans {τ τ₁ τ₂ σ σ₁ σ₂ : Store w} (h₁ : Frame τ τ₁ σ σ₁)
    (h₂ : Frame τ₁ τ₂ σ₁ σ₂) : Frame τ τ₂ σ σ₂ := by
  refine ⟨fun r h ↦ ?_, fun a h ↦ ?_⟩
  · obtain ⟨e₁, f₁⟩ := h₂.1 r h
    obtain ⟨e₀, f₀⟩ := h₁.1 r e₁
    exact ⟨e₀, f₁.trans f₀⟩
  · obtain ⟨e₁, f₁⟩ := h₂.2 a h
    obtain ⟨e₀, f₀⟩ := h₁.2 a e₁
    exact ⟨e₀, f₁.trans f₀⟩

public theorem Sub.at {τ σ : Store w} (h : τ.Sub σ) (pc : ℕ) : (τ.at pc).Sub (σ.at pc) :=
  ⟨rfl, h⟩

end Store

@[expose] public def Action.Sim {w : ℕ} (s t : MachineState w) :
    Action (MachineState w) ℕ∞ → Action (MachineState w) ℕ∞ → Prop
  | .next u, b => ∃ u', b = .next u' ∧ u.Sub u' ∧ Store.Frame s.store u.store t.store u'.store
  | .readBit f, b => ∃ g, b = .readBit g ∧
      ∀ x, (f x).Sub (g x) ∧ Store.Frame s.store (f x).store t.store (g x).store
  | .ret r, b => b = .ret r
  | .fault, _ => True

private def OptLe {α : Type} (a b : Option α) : Prop := ∀ v, a = some v → b = some v

private theorem optLe_filter {α : Type} {a b : Option α} (h : OptLe a b) (p : α → Bool) :
    OptLe (a.filter p) (b.filter p) := by
  intro v hv
  cases a with
  | none => simp at hv
  | some x => rw [h x rfl]; exact hv

private theorem optLe_bind {α β : Type} {a b : Option α} (h : OptLe a b) (f : α → Option β) :
    OptLe (a.bind f) (b.bind f) := by
  intro v hv
  cases a with
  | none => simp at hv
  | some x => rw [h x rfl]; exact hv

variable {w : ℕ}

private theorem sim_setReg {s t : MachineState w} (h : s.Sub t) (dst : Register) (v : Value w) :
    Action.Sim s t (.next (setReg s dst v)) (.next (setReg t dst v)) := by
  refine ⟨_, rfl, ⟨by simp [setReg, h.1], fun r x hr ↦ ?_, fun a x ha ↦ h.2.2 a x ha⟩, ?_, ?_⟩
  · simp only [setReg, MachineState.store] at hr ⊢
    split_ifs at hr ⊢
    · exact hr
    · exact h.2.1 r x hr
  · intro r hr
    simp only [setReg, MachineState.store] at hr ⊢
    split_ifs at hr ⊢ with e
    exact ⟨hr, rfl⟩
  · intro a ha
    exact ⟨ha, rfl⟩

private theorem sim_registerResult {s t : MachineState w} (h : s.Sub t) (dst : Register)
    {rs rt : Option (Value w)} (hr : OptLe rs rt) :
    Action.Sim s t (registerResult s dst rs) (registerResult t dst rt) := by
  cases rs with
  | none => trivial
  | some v =>
    rw [hr v rfl]
    exact sim_setReg h dst v

private theorem sim_samePc {s t : MachineState w} (h : s.Sub t) (pc : ℕ) :
    Action.Sim s t (.next { s with pc := pc }) (.next { t with pc := pc }) :=
  ⟨_, rfl, ⟨rfl, h.2⟩, fun _ hr ↦ ⟨hr, rfl⟩, fun _ ha ↦ ⟨ha, rfl⟩⟩

public theorem machineStep_sim (code : Program) {s t : MachineState w} (h : s.Sub t) :
    Action.Sim s t (machineStep code s) (machineStep code t) := by
  have hreg : ∀ r v, s.reg r = some v → t.reg r = some v := h.2.1
  have hmem : ∀ a v, s.memory a = some v → t.memory a = some v := h.2.2
  unfold machineStep
  rw [← h.1]
  cases code[s.pc]? with
  | none => trivial
  | some inst =>
    cases inst with
    | wordConst dst c =>
      dsimp only
      split
      · exact sim_setReg h dst _
      · trivial
    | realConst dst c => exact sim_setReg h dst _
    | wordBinary op dst x y =>
      refine sim_registerResult h dst fun v hv ↦ ?_
      rcases hx : s.reg x with _ | a
      · simp [hx] at hv
      · rcases hy : s.reg y with _ | b
        · simp [hx, hy] at hv
        · rw [hreg x a hx, hreg y b hy]
          simpa [hx, hy] using hv
    | wordNot dst src => exact sim_registerResult h dst (optLe_bind (hreg src) _)
    | realBinary op dst x y =>
      refine sim_registerResult h dst fun v hv ↦ ?_
      rcases hx : s.reg x with _ | a
      · simp [hx] at hv
      · rcases hy : s.reg y with _ | b
        · simp [hx, hy] at hv
        · rw [hreg x a hx, hreg y b hy]
          simpa [hx, hy] using hv
    | realUnary op dst src => exact sim_registerResult h dst (optLe_bind (hreg src) _)
    | wordToReal dst src => exact sim_registerResult h dst (optLe_bind (hreg src) _)
    | realToWord dst src => exact sim_registerResult h dst (optLe_bind (hreg src) _)
    | load tag dst address =>
      dsimp only
      rcases ha : s.reg address with _ | (a | x)
      · trivial
      · rw [hreg address _ ha]
        exact sim_registerResult h dst (optLe_filter (hmem a) _)
      · trivial
    | store address src =>
      dsimp only
      rcases ha : s.reg address with _ | (a | x)
      · trivial
      · rcases hv : s.reg src with _ | v
        · trivial
        · rw [hreg address _ ha, hreg src _ hv]
          refine ⟨_, rfl, ⟨by simp [h.1], fun r x hr ↦ hreg r x hr, fun b x hb ↦ ?_⟩, ?_, ?_⟩
          · simp only [MachineState.store] at hb ⊢
            split_ifs at hb ⊢
            · exact hb
            · exact hmem b x hb
          · intro r hr
            exact ⟨hr, rfl⟩
          · intro b hb
            simp only [MachineState.store] at hb ⊢
            split_ifs at hb ⊢
            exact ⟨hb, rfl⟩
      · trivial
    | jump target => exact sim_samePc h target
    | branch test ifZero ifNonzero =>
      dsimp only
      rcases ht : s.reg test with _ | (b | x)
      · trivial
      · rw [hreg test _ ht]
        exact sim_samePc h _
      · trivial
    | readBit dst =>
      refine ⟨_, rfl, fun x ↦ ?_⟩
      obtain ⟨u', e, sub, fr⟩ := sim_setReg h dst (.word (if x then 1 else 0))
      cases e
      exact ⟨sub, fr⟩
    | returnFinite src =>
      dsimp only
      rcases hs : s.reg src with _ | (d | x)
      · trivial
      · rw [hreg src _ hs]
        rfl
      · trivial
    | returnInfinity => rfl

public theorem Steps.sim {code : Program} {tape : BitTape} {s s' : MachineState w}
    {c k c' : ℕ} (run : Steps (machineStep code) tape s c k s' c') {t : MachineState w}
    (h : s.Sub t) :
    ∃ t', Steps (machineStep code) tape t c k t' c' ∧ s'.Sub t' ∧
      Store.Frame s.store s'.store t.store t'.store := by
  induction run generalizing t with
  | refl s c => exact ⟨t, .refl t c, h, Store.Frame.refl _ _⟩
  | next step _ ih =>
    have sim := machineStep_sim code h
    rw [step] at sim
    obtain ⟨u', e, sub, fr⟩ := sim
    obtain ⟨t', run', sub', fr'⟩ := ih sub
    exact ⟨t', .next e run', sub', fr.trans fr'⟩
  | read step _ ih =>
    have sim := machineStep_sim code h
    rw [step] at sim
    obtain ⟨g, e, hg⟩ := sim
    obtain ⟨t', run', sub', fr'⟩ := ih (hg _).1
    exact ⟨t', .read e run', sub', (hg _).2.trans fr'⟩

public theorem machineStep_sim_ret {code : Program} {s t : MachineState w} (h : s.Sub t)
    {r : ℕ∞} (ret : machineStep code s = .ret r) : machineStep code t = .ret r := by
  have sim := machineStep_sim code h
  rw [ret] at sim
  exact sim

@[expose] public def Outcome.Sim (τ σ : Store w) : Outcome w → Outcome w → Prop
  | .normal τ' c, b => ∃ σ', b = .normal σ' c ∧ τ'.Sub σ' ∧ Store.Frame τ τ' σ σ'
  | .returned r, b => b = .returned r

public theorem Outcome.Sim.frame {τ τ₁ σ σ₁ : Store w} {out out' : Outcome w}
    (h : Outcome.Sim τ₁ σ₁ out out') (fr : Store.Frame τ τ₁ σ σ₁) : Outcome.Sim τ σ out out' := by
  cases out with
  | normal τ' c =>
    obtain ⟨σ', e, sub, fr'⟩ := h
    exact ⟨σ', e, sub, fr.trans fr'⟩
  | returned r => exact h

private theorem store_at_eq {u : MachineState w} {pc : ℕ} (h : u.pc = pc) :
    u = u.store.at pc := by
  cases u
  simp_all [Store.at, MachineState.store]

public theorem Exec.sim {tape : BitTape} {st : Stmt} {τ : Store w} {c k : ℕ} {out : Outcome w}
    (run : Exec tape st τ c k out) {σ : Store w} (h : τ.Sub σ) :
    ∃ out', Exec tape st σ c k out' ∧ Outcome.Sim τ σ out out' := by
  induction run generalizing σ with
  | @prim i τ τ' c straight step =>
    have sim := machineStep_sim #[i] (h.at 0)
    rw [step] at sim
    obtain ⟨u', e, sub, fr⟩ := sim
    have pc : u'.pc = 1 := sub.1.symm
    rw [store_at_eq pc] at e
    exact ⟨_, .prim straight e, u'.store, rfl, sub.2, fr⟩
  | @primRead i τ τ' c resume straight step resumed =>
    have sim := machineStep_sim #[i] (h.at 0)
    rw [step] at sim
    obtain ⟨g, e, hg⟩ := sim
    obtain ⟨sub, fr⟩ := hg (tape c)
    rw [resumed] at sub fr
    have pc : (g (tape c)).pc = 1 := sub.1.symm
    exact ⟨_, .primRead straight e (store_at_eq pc), _, rfl, sub.2, fr⟩
  | @ret src τ c r step =>
    exact ⟨_, .ret (machineStep_sim_ret (h.at 0) step), rfl⟩
  | retInf => exact ⟨_, .retInf, rfl⟩
  | seqNormal _ _ iha ihd =>
    obtain ⟨out₁, run₁, σ₁, rfl, sub₁, fr₁⟩ := iha h
    obtain ⟨out₂, run₂, sim₂⟩ := ihd sub₁
    exact ⟨out₂, .seqNormal run₁ run₂, sim₂.frame fr₁⟩
  | seqReturned _ iha =>
    obtain ⟨out₁, run₁, rfl⟩ := iha h
    exact ⟨_, .seqReturned run₁, rfl⟩
  | iteZeroNormal test _ ih =>
    obtain ⟨out', run', σ', rfl, sub, fr⟩ := ih h
    exact ⟨_, .iteZeroNormal (h.1 _ _ test) run', σ', rfl, sub, fr⟩
  | iteZeroReturned test _ ih =>
    obtain ⟨out', run', rfl⟩ := ih h
    exact ⟨_, .iteZeroReturned (h.1 _ _ test) run', rfl⟩
  | iteNonzero test nz _ ih =>
    obtain ⟨out', run', sim⟩ := ih h
    exact ⟨out', .iteNonzero (h.1 _ _ test) nz run', sim⟩
  | loopExit test =>
    exact ⟨_, .loopExit (h.1 _ _ test), _, rfl, h, Store.Frame.refl _ _⟩
  | loopNormal test nz _ _ ihb ihl =>
    obtain ⟨out₁, run₁, σ₁, rfl, sub₁, fr₁⟩ := ihb h
    obtain ⟨out₂, run₂, sim₂⟩ := ihl sub₁
    exact ⟨out₂, .loopNormal (h.1 _ _ test) nz run₁ run₂, sim₂.frame fr₁⟩
  | loopReturned test nz _ ih =>
    obtain ⟨out', run', rfl⟩ := ih h
    exact ⟨_, .loopReturned (h.1 _ _ test) nz run', rfl⟩

public theorem Outcome.Sim.reals {τ σ τ' σ' : Store w} {c c' : ℕ}
    (h : Outcome.Sim τ σ (.normal τ' c) (.normal σ' c')) :
    τ'.Reals ⊆ σ'.Reals ∧
      σ'.Reals ⊆ τ'.Reals ∪ {x | (∃ r, τ'.reg r = none ∧ τ.reg r = none ∧ σ'.reg r = σ.reg r ∧
          σ.reg r = some (.real x)) ∨
        ∃ a, τ'.memory a = none ∧ τ.memory a = none ∧ σ'.memory a = σ.memory a ∧
          σ.memory a = some (.real x)} := by
  obtain ⟨σ'', e, sub, fr⟩ := h
  cases e
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with ⟨r, hr⟩ | ⟨a, ha⟩
    · exact .inl ⟨r, sub.1 r _ hr⟩
    · exact .inr ⟨a, sub.2 a _ ha⟩
  · rcases hx with ⟨r, hr⟩ | ⟨a, ha⟩
    · rcases hτ : τ'.reg r with _ | v
      · obtain ⟨h0, same⟩ := fr.1 r hτ
        exact .inr (.inl ⟨r, hτ, h0, same, same ▸ hr⟩)
      · have := sub.1 r v hτ
        rw [hr] at this
        cases this
        exact .inl (.inl ⟨r, hτ⟩)
    · rcases hτ : τ'.memory a with _ | v
      · obtain ⟨h0, same⟩ := fr.2 a hτ
        exact .inr (.inr ⟨a, hτ, h0, same, same ▸ ha⟩)
      · have := sub.2 a v hτ
        rw [ha] at this
        cases this
        exact .inl (.inr ⟨a, hτ⟩)

open BaselineAudit

@[expose] public def WordsKept (m e : Mem w) : Prop :=
  ∀ a x, m a = some (.word x) → e a = some (.word x)

@[expose] public noncomputable def Store.eraseTo (R : Set (BitVec w)) (σ : Store w) : Store w :=
  open Classical in
  ⟨fun _ ↦ none, fun a ↦ match σ.memory a with
    | some (.word x) => some (.word x)
    | some (.real x) => if a ∈ R then some (.real x) else none
    | none => none⟩

namespace Store

variable {R : Set (BitVec w)} {σ : Store w}

public theorem eraseTo_reg (r : Register) : (σ.eraseTo R).reg r = none := rfl

public theorem eraseTo_word {a : BitVec w} {x : BitVec w} (h : σ.memory a = some (.word x)) :
    (σ.eraseTo R).memory a = some (.word x) := by
  simp [eraseTo, h]

public theorem eraseTo_of_mem {a : BitVec w} (ha : a ∈ R) :
    (σ.eraseTo R).memory a = σ.memory a := by
  simp only [eraseTo]
  rcases σ.memory a with _ | (x | x) <;> simp [ha]

public theorem eraseTo_real_iff {a : BitVec w} {x : ℝ} :
    (σ.eraseTo R).memory a = some (.real x) ↔ a ∈ R ∧ σ.memory a = some (.real x) := by
  simp only [eraseTo]
  rcases σ.memory a with _ | (y | y) <;> by_cases ha : a ∈ R <;> simp [ha]

public theorem eraseTo_sub (R : Set (BitVec w)) (σ : Store w) : (σ.eraseTo R).Sub σ := by
  refine ⟨fun r v h ↦ by simp [eraseTo] at h, fun a v h ↦ ?_⟩
  simp only [eraseTo] at h
  rcases e : σ.memory a with _ | (x | x) <;> rw [e] at h
  · cases h
  · exact h
  · split_ifs at h
    exact h

public theorem wordsKept_eraseTo (R : Set (BitVec w)) (σ : Store w) :
    WordsKept σ.memory (σ.eraseTo R).memory :=
  fun _ _ h ↦ eraseTo_word h

public theorem reals_eraseTo (R : Set (BitVec w)) (σ : Store w) :
    (σ.eraseTo R).Reals = {x | ∃ a ∈ R, σ.memory a = some (.real x)} := by
  ext x
  constructor
  · rintro (⟨r, hr⟩ | ⟨a, ha⟩)
    · simp [eraseTo] at hr
    · exact ⟨a, (eraseTo_real_iff.mp ha).1, (eraseTo_real_iff.mp ha).2⟩
  · rintro ⟨a, ha, hx⟩
    exact .inr ⟨a, eraseTo_real_iff.mpr ⟨ha, hx⟩⟩

end Store

@[expose] public def inputCells (w base n : ℕ) : Set (BitVec w) :=
  {a | ∃ j, j < 2 * n ∧ a = BitVec.ofNat w (base + 1 + j)}

@[expose] public def InputKept (base n : ℕ) (m e : Mem w) : Prop :=
  ∀ j, j < 2 * n → e (BitVec.ofNat w (base + 1 + j)) = m (BitVec.ofNat w (base + 1 + j))

public theorem inputKept_eraseTo (base n : ℕ) (σ : Store w) :
    InputKept base n σ.memory (σ.eraseTo (inputCells w base n)).memory :=
  fun j hj ↦ Store.eraseTo_of_mem ⟨j, hj, rfl⟩

section transport

variable {m e : Mem w}

public theorem Holds.kept {a v : ℕ} (h : Holds m a v) (hw : WordsKept m e) : Holds e a v :=
  hw _ _ h

public theorem InputAt.kept {base n : ℕ} {p : UDG.Spec.Input n} (h : InputAt m base p)
    (hw : WordsKept m e) (hi : InputKept base n m e) : InputAt e base p :=
  ⟨hw _ _ h.size, fun j hj ↦ (hi j hj).trans (h.coords j hj)⟩

public theorem Dir74.kept {n Δ : ℕ} (h : Dir74 m n Δ) (hw : WordsKept m e) : Dir74 e n Δ :=
  ⟨hw _ _ h.1, hw _ _ h.2.1, hw _ _ h.2.2.1, hw _ _ h.2.2.2.1, fun r ↦ hw _ _ (h.2.2.2.2 r)⟩

public theorem SetupDir74.kept {n : ℕ} (h : SetupDir74 m n) (hw : WordsKept m e) :
    SetupDir74 e n :=
  ⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩

public theorem Dir31Extra.kept {n : ℕ} (h : ImproveAudit.Dir31Extra m n) (hw : WordsKept m e) :
    ImproveAudit.Dir31Extra e n := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨hw _ _ a1, hw _ _ a2, hw _ _ a3, hw _ _ a4, hw _ _ a5, hw _ _ a6, hw _ _ a7, hw _ _ a8,
    hw _ _ a9, hw _ _ a10⟩

public theorem SetupDir31X.kept {n : ℕ} (h : ImproveAudit.SetupDir31X m n) (hw : WordsKept m e) :
    ImproveAudit.SetupDir31X e n :=
  ⟨⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩,
    Dir31Extra.kept h.extra hw⟩

public theorem SetupDir33X.kept {n : ℕ} (h : BeyondImp033Prefix.SetupDir33X m n)
    (hw : WordsKept m e) : BeyondImp033Prefix.SetupDir33X e n :=
  ⟨⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩,
    Dir31Extra.kept h.extra hw⟩

public theorem NPSetupDir.kept {v : NPVersion} {n : ℕ} (h : NPSetupDir v m n)
    (hw : WordsKept m e) : NPSetupDir v e n := by
  cases v
  · exact SetupDir74.kept h hw
  · exact SetupDir31X.kept h hw
  · exact SetupDir33X.kept h hw

public theorem Dir74Static.kept {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Dir74Static m ctx L) (hw : WordsKept m e) : Dir74Static e ctx L :=
  ⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.E,
    hw _ _ h.r0, hw _ _ h.rounds, hw _ _ h.pieces, hw _ _ h.bdCount, hw _ _ h.groups,
    hw _ _ h.large, hw _ _ h.small⟩

public theorem Static74.kept {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Static74 m ctx L) (hw : WordsKept m e) (hi : InputKept (regionBase n .input) n m e) :
    Static74 e ctx L :=
  { paper := h.paper, dirs := Dir74Static.kept h.dirs hw, valid := h.valid, E_eq := h.E_eq,
    input := InputAt.kept h.input hw hi,
    kind := fun v ↦ hw _ _ (h.kind v), pieceOf := fun v ↦ hw _ _ (h.pieceOf v),
    bdIdx := fun v ↦ hw _ _ (h.bdIdx v), member := fun i ↦ hw _ _ (h.member i),
    memberPos := fun v ↦ hw _ _ (h.memberPos v), grpOf := fun v ↦ hw _ _ (h.grpOf v),
    bdList := fun i ↦ hw _ _ (h.bdList i), pStart := fun p ↦ hw _ _ (h.pStart p),
    pSize := fun p ↦ hw _ _ (h.pSize p), pRep := fun p ↦ hw _ _ (h.pRep p),
    pRepIdx := fun p ↦ hw _ _ (h.pRepIdx p), pEcc := fun p ↦ hw _ _ (h.pEcc p),
    pFlags := fun p ↦ hw _ _ (h.pFlags p), pBdStart := fun p ↦ hw _ _ (h.pBdStart p),
    pBdCount := fun p ↦ hw _ _ (h.pBdCount p), pGrpStart := fun p ↦ hw _ _ (h.pGrpStart p),
    pGrpCount := fun p ↦ hw _ _ (h.pGrpCount p), grpStart := fun g ↦ hw _ _ (h.grpStart g),
    grpSize := fun g ↦ hw _ _ (h.grpSize g), grpNbr := fun g o ↦ hw _ _ (h.grpNbr g o),
    dist := fun i t ↦ hw _ _ (h.dist i t),
    byDist := fun i ↦ (h.byDist i).imp fun _ ho ↦ ⟨ho.1, fun q hq ↦ hw _ _ (ho.2 q hq)⟩,
    layer := fun i r hr ↦ hw _ _ (h.layer i r hr) }

public theorem BfsReady74.kept {n : ℕ} {p : Fin n → ℝ × ℝ} {m e : Mem (wordWidth 96 n)}
    (h : BfsReady74 p m) (hw : WordsKept m e) : BfsReady74 p e := by
  obtain ⟨D, valid, d⟩ := h
  exact ⟨D, valid, ⟨hw _ _ d.count, fun k ↦ hw _ _ (d.header k), fun v ↦ hw _ _ (d.cellOf v),
    fun c ↦ hw _ _ (d.start c), fun c ↦ hw _ _ (d.size c), fun i ↦ hw _ _ (d.vert i),
    fun c o ↦ hw _ _ (d.nbr c o)⟩⟩

public theorem RunPairWords.kept {rows : List (ℕ × ℕ)} {p : ℕ} (h : RunPairWords m p rows)
    (hw : WordsKept m e) : RunPairWords e p rows := by
  induction rows generalizing p with
  | nil => trivial
  | cons x tail ih =>
    obtain ⟨lo, hi⟩ := x
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, hw _ _ h3, hw _ _ h4, ih h5⟩

public theorem RowList74.kept {b : ℕ} {rows : List (List (ℕ × ℕ))} (h : RowList74 m b rows)
    (hw : WordsKept m e) : RowList74 e b rows :=
  ⟨h.1, h.2.1, fun i hi ↦ hw _ _ (h.2.2.1 i hi), fun i hi ↦ RunPairWords.kept (h.2.2.2 i hi) hw⟩

public theorem PieceScratch74.kept {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {ord : Fin n ≃ Fin n} {m e : Mem (wordWidth 96 n)}
    (h : PieceScratch74 ctx L p ord m) (hw : WordsKept m e) : PieceScratch74 ctx L p ord e :=
  ⟨fun t ↦ hw _ _ (h.1 t), fun x ↦ hw _ _ (h.2 x)⟩

end transport

section entries

variable {n : ℕ} {v : NPVersion} {point : Spec.Input n} {m e : Mem (wordWidth 96 n)}

public theorem SetupEntry.kept (h : SetupEntry point m) (hw : WordsKept m e)
    (hi : InputKept 0 n m e) : SetupEntry point e :=
  InputAt.kept h hw hi

public theorem GeomEntry.kept (h : GeomEntry v point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : GeomEntry v point e :=
  ⟨h.pos, NPSetupDir.kept h.setup hw, InputAt.kept h.input hw hi⟩

public theorem BfsEntry.kept (h : BfsEntry v point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : BfsEntry v point e := by
  obtain ⟨mask, k, h⟩ := h
  exact ⟨mask, k, h.depthFits, h.maskLe, Dir74.kept h.dir hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw,
    hw _ _ h.depth, fun u ↦ hw _ _ (h.marks u)⟩

public theorem RowEntry.kept (h : RowEntry v point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : RowEntry v point e := by
  obtain ⟨L, c, P, r, k, lo, hi', nbr, h⟩ := h
  exact ⟨L, c, P, r, k, lo, hi', nbr, Static74.kept h.st hw hi, BfsReady74.kept h.ready hw, h.rowsLo, h.rowsFit,
    h.hk, h.loFit, h.hiFit, hw _ _ h.wpCell, hw _ _ h.kCell, hw _ _ h.nbrCell, hw _ _ h.loCell,
    hw _ _ h.hiCell, hw _ _ h.cxCell, hw _ _ h.rcCell⟩

public theorem Q5Entry.kept (h : Q5Entry v point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : Q5Entry v point e := by
  obtain ⟨L, i, p, ord, prev, rowS, h⟩ := h
  exact ⟨L, i, p, ord, prev, rowS, h.npos, h.hi, h.hp, Static74.kept h.st hw hi, RowList74.kept h.src hw, h.canon,
    h.stored, PieceScratch74.kept h.scratch hw, hw _ _ h.c178, hw _ _ h.c182, hw _ _ h.c175⟩

end entries

public inductive NPUnit
  | setup
  | geom
  | bfs
  | row
  | q5

@[expose] public def NPUnit.stmt : NPUnit → Stmt
  | .setup => setup74Program 128 128
  | .geom => main74Geom
  | .bfs => bfs74
  | .row => rowReport bfs74 128
  | .q5 => q5TypedPiece74

public theorem NPUnit.stmt_mem (u : NPUnit) : u.stmt ∈ baseUnits := by
  cases u <;> simp [NPUnit.stmt, baseUnits]

public theorem BaselineEntry.exists_unit {n : ℕ} {v : NPVersion} {point : Spec.Input n}
    {st : Stmt} {σ : Store (wordWidth 96 n)} (h : BaselineEntry v point st σ) :
    ∃ u : NPUnit, st = u.stmt := by
  cases h
  exacts [⟨.setup, rfl⟩, ⟨.geom, rfl⟩, ⟨.bfs, rfl⟩, ⟨.row, rfl⟩, ⟨.q5, rfl⟩]

@[expose] public def NPUnit.inputBase (n : ℕ) : NPUnit → ℕ
  | .setup => 0
  | _ => regionBase n .input

@[expose] public noncomputable def NPUnit.inputPoint {n : ℕ} (point : Spec.Input n) :
    NPUnit → Spec.Input n
  | .setup => point
  | _ => fun i ↦ halfCoordinates (point i)

@[expose] public def NPUnit.footprint (n : ℕ) (u : NPUnit) : Set (BitVec (wordWidth 96 n)) :=
  inputCells (wordWidth 96 n) (u.inputBase n) n

@[expose] public noncomputable def eraseU {n : ℕ} (u : NPUnit) (σ : Store (wordWidth 96 n)) :
    Store (wordWidth 96 n) :=
  σ.eraseTo (u.footprint n)

section units

variable {n : ℕ} {v : NPVersion} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem eraseU_sub (u : NPUnit) (σ : Store (wordWidth 96 n)) : (eraseU u σ).Sub σ :=
  Store.eraseTo_sub _ σ

public theorem BaselineEntry.erase {u : NPUnit} (h : BaselineEntry v point u.stmt σ) :
    BaselineEntry v point u.stmt (eraseU u σ) := by
  have hw : WordsKept σ.memory (eraseU u σ).memory := Store.wordsKept_eraseTo _ σ
  have hi : InputKept (u.inputBase n) n σ.memory (eraseU u σ).memory := inputKept_eraseTo _ n σ
  cases u with
  | setup => exact .setup (SetupEntry.kept (BaselineEntry.setup_inv h) hw hi)
  | geom => exact .geom (GeomEntry.kept (BaselineEntry.geom_inv h) hw hi)
  | bfs => exact .bfs (BfsEntry.kept (BaselineEntry.bfs_inv h) hw hi)
  | row => exact .row (RowEntry.kept (BaselineEntry.row_inv h) hw hi)
  | q5 => exact .q5 (Q5Entry.kept (BaselineEntry.q5_inv h) hw hi)

public theorem BaselineEntry.inputAt {u : NPUnit} (h : BaselineEntry v point u.stmt σ) :
    InputAt σ.memory (u.inputBase n) (u.inputPoint point) := by
  cases u with
  | setup => exact BaselineEntry.setup_inv h
  | geom => exact (BaselineEntry.geom_inv h).input
  | bfs =>
    obtain ⟨_, _, e⟩ := BaselineEntry.bfs_inv h
    exact e.input
  | row =>
    obtain ⟨L, _, _, _, _, _, _, _, e⟩ := BaselineEntry.row_inv h
    have := e.st.input
    rw [NPCtx_point] at this
    exact this
  | q5 =>
    obtain ⟨L, _, _, _, _, _, e⟩ := BaselineEntry.q5_inv h
    have := e.st.input
    rw [NPCtx_point] at this
    exact this

public theorem BaselineEntry.erase_reals {u : NPUnit} (h : BaselineEntry v point u.stmt σ) :
    (eraseU u σ).Reals ⊆ {x | ∃ j, j < 2 * n ∧ x = inputCoord (u.inputPoint point) j} := by
  intro x hx
  rw [eraseU, Store.reals_eraseTo] at hx
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := hx
  have := (h.inputAt).coords j hj
  rw [ha] at this
  exact ⟨j, hj, (Value.real.inj (Option.some.inj this))⟩

public theorem BaselineEntry.setup_terminates (h : BaselineEntry v point (setup74Program 128 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (setup74Program 128 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := h.setup_spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry.geom_terminates (h : BaselineEntry v point main74Geom σ)
    (tape : BitTape) (c : ℕ) :
    (∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
      ∃ k σ', Exec tape main74Geom σ c k (.normal σ' c) := by
  have e := h.geom_inv
  cases v with
  | baseline =>
    rcases geomEntry_run_baseline e tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ0, -, run, -⟩
    · exact .inl ⟨k, run⟩
    · exact .inr ⟨k, σ0, run⟩
  | imp31 =>
    rcases geomEntry_run_imp31 e tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ0, -, run, -⟩
    · exact .inl ⟨k, run⟩
    · exact .inr ⟨k, σ0, run⟩
  | imp33 =>
    rcases geomEntry_run_imp33 e tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ0, -, run, -⟩
    · exact .inl ⟨k, run⟩
    · exact .inr ⟨k, σ0, run⟩

public theorem BaselineEntry.bfs_terminates (h : BaselineEntry v point bfs74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape bfs74 σ c k (.normal σ' c) := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  obtain ⟨k', σ', run, -⟩ :=
    bfsEntryAt_spec e (Section74Context.ofInput point 0 (NPDelta v n)) rfl rfl tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry.row_terminates (h : BaselineEntry v point (rowReport bfs74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (rowReport bfs74 128) σ c k (.normal σ' c) := by
  obtain ⟨L, c', P, r, k, lo, hi, nbr, spec⟩ := h.row_spec
  obtain ⟨k', σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry.q5_terminates (h : BaselineEntry v point q5TypedPiece74 σ) :
    ∀ tape c, ∃ k σ', Exec tape q5TypedPiece74 σ c k (.normal σ' c) := by
  intro tape c
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  obtain ⟨L, i, p, ord, prev, rowS, spec⟩ := h.q5_spec rep Cpos.le C1pos lin (fun _ ↦ 0) 0
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry.total {u : NPUnit} (h : BaselineEntry v point u.stmt σ)
    (tape : BitTape) (c : ℕ) : ∃ k out, Exec tape u.stmt σ c k out := by
  cases u with
  | setup =>
    obtain ⟨k, σ', run⟩ := BaselineEntry.setup_terminates h tape c
    exact ⟨k, _, run⟩
  | geom =>
    rcases BaselineEntry.geom_terminates h tape c with ⟨k, run⟩ | ⟨k, σ', run⟩
    · exact ⟨k, _, run⟩
    · exact ⟨k, _, run⟩
  | bfs =>
    obtain ⟨k, σ', run⟩ := BaselineEntry.bfs_terminates h tape c
    exact ⟨k, _, run⟩
  | row =>
    obtain ⟨k, σ', run⟩ := BaselineEntry.row_terminates h tape c
    exact ⟨k, _, run⟩
  | q5 =>
    obtain ⟨k, σ', run⟩ := BaselineEntry.q5_terminates h tape c
    exact ⟨k, _, run⟩

public theorem BaselineEntry.isolation_ext {u : NPUnit} (h : BaselineEntry v point u.stmt σ)
    {σ' : Store (wordWidth 96 n)} (ext : (eraseU u σ).Sub σ') (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU u σ) c k out₀ ∧ Exec tape u.stmt σ' c k out ∧
      Outcome.Sim (eraseU u σ) σ' out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ' c k' out' → k' = k ∧ out' = out := by
  obtain ⟨k, out₀, run₀⟩ := h.erase.total tape c
  obtain ⟨out, run, sim⟩ := run₀.sim ext
  exact ⟨k, out₀, out, run₀, run, sim, fun k' out' run' ↦ by
    obtain ⟨e₁, e₂⟩ := run.deterministic run'
    exact ⟨e₁.symm, e₂.symm⟩⟩

public theorem BaselineEntry.isolation {u : NPUnit} (h : BaselineEntry v point u.stmt σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU u σ) c k out₀ ∧ Exec tape u.stmt σ c k out ∧
      Outcome.Sim (eraseU u σ) σ out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ c k' out' → k' = k ∧ out' = out :=
  h.isolation_ext (eraseU_sub u σ) tape c

public theorem BaselineEntry.isolation_agree {u : NPUnit} (h : BaselineEntry v point u.stmt σ)
    {σ₂ : Store (wordWidth 96 n)} (same : eraseU u σ = eraseU u σ₂) {tape : BitTape} {c k₁ k₂ : ℕ}
    {out₁ out₂ : Outcome (wordWidth 96 n)} (run₁ : Exec tape u.stmt σ c k₁ out₁)
    (run₂ : Exec tape u.stmt σ₂ c k₂ out₂) :
    k₁ = k₂ ∧ ∃ out₀, Outcome.Sim (eraseU u σ) σ out₀ out₁ ∧ Outcome.Sim (eraseU u σ) σ₂ out₀ out₂ := by
  obtain ⟨k, out₀, out, run₀, -, sim, uniq⟩ := h.isolation_ext (eraseU_sub u σ) tape c
  obtain ⟨k', out₀', out', run₀', -, sim', uniq'⟩ :=
    h.isolation_ext (σ' := σ₂) (by rw [same]; exact eraseU_sub u σ₂) tape c
  obtain ⟨rfl, rfl⟩ := run₀.deterministic run₀'
  obtain ⟨rfl, rfl⟩ := uniq k₁ out₁ run₁
  obtain ⟨rfl, rfl⟩ := uniq' k₂ out₂ run₂
  exact ⟨rfl, out₀, sim, sim'⟩

public theorem BaselineEntry.isolation_reals {u : NPUnit} (h : BaselineEntry v point u.stmt σ)
    {tape : BitTape} {c k c' : ℕ} {σ' : Store (wordWidth 96 n)}
    (run : Exec tape u.stmt σ c k (.normal σ' c')) :
    ∃ τ', Exec tape u.stmt (eraseU u σ) c k (.normal τ' c') ∧ τ'.Sub σ' ∧
      τ'.Reals ⊆ σ'.Reals ∧
      σ'.Reals ⊆ τ'.Reals ∪ {x | (∃ r, σ'.reg r = σ.reg r ∧ σ.reg r = some (.real x)) ∨
        ∃ a, a ∉ u.footprint n ∧ σ'.memory a = σ.memory a ∧ σ.memory a = some (.real x)} := by
  obtain ⟨k₀, out₀, out, run₀, -, sim, uniq⟩ := h.isolation tape c
  obtain ⟨rfl, rfl⟩ := uniq k _ run
  cases out₀ with
  | returned r => cases sim
  | normal τ' c₀ =>
    obtain ⟨σ'', e, sub, fr⟩ := sim
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    have r := Outcome.Sim.reals (τ := eraseU u σ) (σ := σ) (c := c') (c' := c') ⟨_, rfl, sub, fr⟩
    refine ⟨τ', run₀, sub, r.1, r.2.trans ?_⟩
    rintro x (hx | (⟨r, -, -, hs, hx⟩ | ⟨a, -, ha, hs, hx⟩))
    · exact .inl hx
    · exact .inr (.inl ⟨r, hs, hx⟩)
    · refine .inr (.inr ⟨a, fun mem ↦ ?_, hs, hx⟩)
      have := Store.eraseTo_real_iff.mpr ⟨mem, hx⟩
      rw [eraseU] at ha
      rw [ha] at this
      cases this

end units

#print axioms machineStep_sim
#print axioms Steps.sim
#print axioms machineStep_sim_ret
#print axioms Exec.sim
#print axioms Outcome.Sim.reals
#print axioms Store.eraseTo_sub
#print axioms Store.reals_eraseTo
#print axioms eraseU_sub
#print axioms BaselineEntry.erase
#print axioms BaselineEntry.inputAt
#print axioms BaselineEntry.erase_reals
#print axioms BaselineEntry.setup_terminates
#print axioms BaselineEntry.geom_terminates
#print axioms BaselineEntry.bfs_terminates
#print axioms BaselineEntry.row_terminates
#print axioms BaselineEntry.q5_terminates
#print axioms BaselineEntry.total
#print axioms BaselineEntry.isolation_ext
#print axioms BaselineEntry.isolation
#print axioms BaselineEntry.isolation_agree
#print axioms BaselineEntry.isolation_reals
#print axioms BaselineEntry.exists_unit

end UDG.Ram
