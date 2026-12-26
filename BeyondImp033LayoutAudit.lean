module

public import BeyondImp033ClassifyAudit
public import BeyondImp033LsdAudit
public import Imp13RepAudit
public import Imp13DriverAudit

namespace BeyondImp033Layout

open BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Classify BeyondImp033Sc

section Addr

variable {n : ℕ}

@[expose] public def lay33Draws (n : ℕ) : ℕ := lay31Draws n

@[expose] public def dir33K : ℕ := 221

@[expose] public def ctl33Rep : ℕ := 128

@[expose] public def ctl33Sym : ℕ := 147

@[expose] public def ctl33Sfp : ℕ := 152

@[expose] public def lay33BitA (n : ℕ) : ℕ := regionBase n .rows

@[expose] public def lay33BitB (n : ℕ) : ℕ := regionBase n .rows + n

@[expose] public def lay33X (n : ℕ) : ℕ := lay31OrdRec n

@[expose] public def lay33Y (n : ℕ) : ℕ := lay31OrdRec n + n

@[expose] public def lay33Digit (n : ℕ) : ℕ := lay31OrdRec n + 2 * n

@[expose] public def lay33OrdCtl (n : ℕ) : ℕ := lay31OrdRec n + 3 * n

@[expose] public def lay33Route (n : ℕ) : ℕ := lay31OrdRec n + 3 * n + 64

@[expose] public def slot33StageSrc : ℕ := 1

@[expose] public def slot33StageDst : ℕ := 2

@[expose] public def lay33RepId37 (n : ℕ) : ℕ := repIdBase31 n 37

@[expose] public def lay33RepTab37 (n : ℕ) : ℕ := repTabBase31 n 37

public abbrev Draws33 (ctx : Section74Context n) : Type := Fin (ctx.Δ ^ 2) → Fin n

@[expose] public def DrawsAt33 (ctx : Section74Context n) (u : Draws33 ctx)
    (m : Mem (wordWidth 96 n)) : Prop :=
  lay33Draws n + ctx.Δ ^ 2 ≤ segBase n 28 ∧
    ∀ i : Fin (ctx.Δ ^ 2), Holds m (lay33Draws n + i.val) (u i).val

public inductive Ord33 where
  | prev
  | cum (t : ℕ)
  | search (t : ℕ)
  | hub (t : ℕ)
  deriving DecidableEq

@[expose] public def Ord33.Legal : Ord33 → Prop
  | .prev => True
  | .cum t => 1 ≤ t ∧ t ≤ 36
  | .search t => 1 ≤ t ∧ t ≤ 36
  | .hub t => 2 ≤ t ∧ t ≤ 36

@[expose] public def ord33Slot : Ord33 → ℕ
  | .prev => 0
  | .cum t => 36 + t
  | .search t => 108 + t
  | .hub t => 144 + t

@[expose] public def GlobalSlot33 (k : ℕ) : Prop :=
  k = 0 ∨ (37 ≤ k ∧ k ≤ 72) ∨ (109 ≤ k ∧ k ≤ 144) ∨ (146 ≤ k ∧ k ≤ 180)

@[expose] public def lay33Ord (n : ℕ) (o : Ord33) : ℕ := lay31OrdSlot n (ord33Slot o)

public theorem ord33Slot_global {o : Ord33} (h : o.Legal) : GlobalSlot33 (ord33Slot o) := by
  cases o with
  | prev => exact Or.inl rfl
  | cum t => show GlobalSlot33 (36 + t); unfold Ord33.Legal at h; unfold GlobalSlot33; omega
  | search t => show GlobalSlot33 (108 + t); unfold Ord33.Legal at h; unfold GlobalSlot33; omega
  | hub t => show GlobalSlot33 (144 + t); unfold Ord33.Legal at h; unfold GlobalSlot33; omega

public theorem ord33Slot_injOn {o o' : Ord33} (h : o.Legal) (h' : o'.Legal)
    (e : ord33Slot o = ord33Slot o') : o = o' := by
  cases o <;> cases o' <;> simp only [Ord33.Legal, ord33Slot, Ord33.cum.injEq,
    Ord33.search.injEq, Ord33.hub.injEq, reduceCtorEq] at h h' e ⊢ <;> omega

public theorem globalSlot33_facts {k : ℕ} (h : GlobalSlot33 k) :
    k ≤ 180 ∧ k ≠ slot33StageSrc ∧ k ≠ slot33StageDst ∧ (k ≤ 72 ∨ 109 ≤ k) := by
  unfold GlobalSlot33 at h
  unfold slot33StageSrc slot33StageDst
  omega

public theorem ord33Slot_handoff : ord33Slot (.cum 36) = 72 ∧ ord33Slot .prev = 0 :=
  ⟨rfl, rfl⟩

public theorem stage33_le72 : slot33StageSrc ≤ 72 ∧ slot33StageDst ≤ 72 ∧
    slot33StageSrc ≠ slot33StageDst := by decide

@[expose] public def LegalFamily33 (σ : ℕ) : RoundRowFamily → Prop
  | .previousFull => True
  | .typed t => 1 ≤ t ∧ t ≤ σ
  | .cumulative t => 1 ≤ t ∧ t ≤ σ

@[expose] public def famIdx33 (σ : ℕ) (f : RoundRowFamily) : ℕ :=
  if f = .cumulative σ then σ + 1 else famIdx31 σ f

public theorem famIdx33_lt {σ : ℕ} {f : RoundRowFamily} (hf : LegalFamily33 σ f) :
    famIdx33 σ f < 2 * σ + 1 := by
  unfold famIdx33
  split_ifs with h
  · subst h; simp only [LegalFamily33] at hf; omega
  · cases f <;> simp only [LegalFamily33, famIdx31, RoundRowFamily.cumulative.injEq] at hf h ⊢ <;>
      omega

public theorem famIdx33_injOn {σ : ℕ} {f g : RoundRowFamily} (hf : LegalFamily33 σ f)
    (hg : LegalFamily33 σ g) (e : famIdx33 σ f = famIdx33 σ g) : f = g := by
  unfold famIdx33 at e
  split_ifs at e with h1 h2 h2
  · rw [h1, h2]
  · subst h1
    cases g <;> simp only [LegalFamily33, famIdx31, RoundRowFamily.cumulative.injEq,
      reduceCtorEq] at hg h2 e ⊢ <;> omega
  · subst h2
    cases f <;> simp only [LegalFamily33, famIdx31, RoundRowFamily.cumulative.injEq,
      reduceCtorEq] at hf h1 e ⊢ <;> omega
  · cases f <;> cases g <;> simp only [LegalFamily33, famIdx31, RoundRowFamily.cumulative.injEq,
      RoundRowFamily.typed.injEq, reduceCtorEq] at hf hg h1 h2 e ⊢ <;> omega

public theorem famIdx33_block37 {f : RoundRowFamily} (hf : LegalFamily33 36 f) :
    famIdx33 36 (.cumulative 36) = 37 ∧ (f ≠ .cumulative 36 → famIdx33 36 f = famIdx31 36 f) ∧
    (f ≠ .cumulative 36 → famIdx31 36 f ≠ 37) := by
  refine ⟨by simp [famIdx33], fun h ↦ by simp [famIdx33, h], fun h ↦ ?_⟩
  cases f <;> simp only [LegalFamily33, famIdx31, ne_eq, RoundRowFamily.cumulative.injEq] at hf h ⊢ <;>
    omega

end Addr

section Facts

public theorem lay33_facts (n : ℕ) :
    segBase n 1 = seg n ∧ segBase n 4 = 4 * seg n ∧
    segBase n 27 = 27 * seg n ∧ segBase n 28 = 28 * seg n ∧ segBase n 29 = 29 * seg n ∧
    segBase n 30 = 30 * seg n ∧ segBase n 31 = 31 * seg n ∧ segBase n 32 = 32 * seg n ∧
    segBase n 37 = 37 * seg n ∧
    regionBase n .bfsWork = 4 * seg n ∧ regionBase n .rows = 6 * seg n ∧
    regionBase n .sort = 7 * seg n ∧ regionBase n .views = 8 * seg n ∧
    regionBase n .persist = 9 * seg n ∧ regionBase n .piece = 11 * seg n ∧
    legEnd74 n = 12 * seg n + 31 * n + 29 ∧
    lay33Draws n = 27 * seg n ∧ lay31Draws n = 27 * seg n ∧ lay31OrdRec n = 28 * seg n ∧
    lay31Ord n = 29 * seg n ∧
    lay33X n = 28 * seg n ∧ lay33Y n = 28 * seg n + n ∧ lay33Digit n = 28 * seg n + 2 * n ∧
    lay33OrdCtl n = 28 * seg n + 3 * n ∧ lay33Route n = 28 * seg n + 3 * n + 64 ∧
    lay33BitA n = 6 * seg n ∧ lay33BitB n = 6 * seg n + n ∧
    repIdBase31 n 73 = 31 * seg n + 73 * (2 * n + 1) ∧
    lay33RepId37 n = 31 * seg n + 37 * (2 * n + 1) ∧
    lay33RepTab37 n = 30 * seg n + 37 * (n * n) ∧
    lay31RoundFrame n = 29 * seg n + 73 * (2 * n) ∧
    cstackBase = 256 ∧ low74Dir = 192 ∧ dir74Ans = 208 ∧ ctl74Piece = 178 ∧ ctl74Item = 182 ∧
    ctl74ItemLeft = 183 ∧ ctl74NextCur = 180 ∧ ctl31ConvSrcOrd = 185 ∧ ctl31ConvDstOrd = 186 ∧
    ctl31Leg = 191 ∧ ctl33Rep = 128 ∧ ctl33Sym = 147 ∧ ctl33Sfp = 152 ∧ dir33K = 221 ∧
    slot33StageSrc = 1 ∧ slot33StageDst = 2 ∧
    512 * n + 1024 ≤ seg n ∧ 80 * (n * n) + 1024 ≤ seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  obtain ⟨-, -, -, -, lE, -, -, -, -, -, -, -, -, -, big, -⟩ := c31_lay n 0

  exact ⟨by simp [segBase], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    lE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by nlinarith, by nlinarith,
    big⟩

public theorem slot33_bounds (n : ℕ) {k : ℕ} (hk : k ≤ 180) :
    lay31OrdSlot n k = 29 * seg n + k * (2 * n) ∧ k * (2 * n) + 2 * n ≤ 362 * n := by
  refine ⟨rfl, ?_⟩
  have : k * (2 * n) ≤ 180 * (2 * n) := Nat.mul_le_mul_right _ hk
  omega

public theorem slot33_top (n : ℕ) : lay31OrdSlot n 181 = lay31Ord n + 362 * n ∧
    lay31OrdSlot n 181 ≤ segBase n 30 := by
  have F := lay33_facts n
  unfold lay31OrdSlot
  refine ⟨by ring, ?_⟩
  omega

end Facts

section Writes

@[expose] public def symbol33Writes (n a : ℕ) : Prop :=
  a < ctl33Sfp ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (lay33BitA n ≤ a ∧ a < lay33BitA n + 2 * n) ∨ (lay33Digit n ≤ a ∧ a < lay33Digit n + n)

@[expose] public def build33Writes (n k a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (lay33BitA n ≤ a ∧ a < lay33BitA n + 2 * n) ∨ (lay33X n ≤ a ∧ a < lay33Route n) ∨
    (lay31OrdSlot n k ≤ a ∧ a < lay31OrdSlot n k + 2 * n)

@[expose] public def stage33Writes (n a : ℕ) : Prop :=
  a < 176 ∨ a = ctl31ConvSrcOrd ∨ a = ctl31ConvDstOrd ∨
    (lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n) ∨
    (lay31OrdSlot n slot33StageDst ≤ a ∧ a < lay31OrdSlot n slot33StageDst + n)

@[expose] public def rep37Writes (n a : ℕ) : Prop :=
  rp31W n (lay33RepId37 n) (lay33RepTab37 n) a

@[expose] public def type33Writes (n a : ℕ) : Prop :=
  type31Writes n a ∨ classify33Writes n (lay33Route n) a ∨ stage33Writes n a

@[expose] public def piece33Writes (n j p c a : ℕ) : Prop :=
  piece31Writes n j p c a ∨ classify33Writes n (lay33Route n) a ∨ stage33Writes n a

@[expose] public def handoff31W (n a : ℕ) : Prop :=
  (128 ≤ a ∧ a < 132) ∨ (lay31Ord n ≤ a ∧ a < lay31Ord n + (n + n))

public theorem rowReport_sub_symbol33 (n : ℕ) {P a : ℕ} (hP : P = lay33BitA n ∨ P = lay33BitB n)
    (h : a < 128 ∨ a = ctl33Rep + 1 ∨ (ctl33Rep + 9 ≤ a ∧ a < ctl33Rep + 19) ∨
      (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨ (P ≤ a ∧ a < P + n)) :
    symbol33Writes n a := by
  have F := lay33_facts n
  unfold symbol33Writes
  omega

public theorem sfp_sub_build33 (n k a : ℕ)
    (h : sfpWrites ctl33Sfp (lay33Y n) n a ∨ sfpWrites ctl33Sfp (lay33X n) n a) :
    build33Writes n k a := by
  have F := lay33_facts n
  unfold sfpWrites at h
  unfold build33Writes
  omega

public theorem symbol_sub_build33 (n k a : ℕ) (h : symbol33Writes n a) : build33Writes n k a := by
  have F := lay33_facts n
  unfold symbol33Writes at h
  unfold build33Writes
  omega

public theorem writes33_sub_round31 (n a : ℕ) :
    (symbol33Writes n a → round31Writes n a) ∧
    (∀ k, k ≤ 180 → build33Writes n k a → round31Writes n a) ∧
    (stage33Writes n a → round31Writes n a) ∧
    (classify33Writes n (lay33Route n) a → round31Writes n a) ∧
    (rep37Writes n a → round31Writes n a) ∧
    (handoff31W n a → round31Writes n a) ∧
    (type33Writes n a → round31Writes n a) ∧
    (∀ j p c, p < seg n → piece33Writes n j p c a → round31Writes n a) := by
  have F := lay33_facts n
  have top := repIdTop31 n
  have sym : symbol33Writes n a → round31Writes n a := by
    unfold symbol33Writes round31Writes; omega
  have build : ∀ k, k ≤ 180 → build33Writes n k a → round31Writes n a := by
    intro k hk h
    obtain ⟨e, b⟩ := slot33_bounds n hk
    unfold build33Writes at h
    unfold round31Writes
    omega
  have stage : stage33Writes n a → round31Writes n a := by
    unfold stage33Writes round31Writes lay31OrdSlot slot33StageSrc slot33StageDst
    omega
  have cls : classify33Writes n (lay33Route n) a → round31Writes n a := by
    unfold classify33Writes round31Writes; omega
  refine ⟨sym, build, stage, cls, ?_, ?_, ?_, ?_⟩
  · unfold rep37Writes rp31W round31Writes
    have : 37 * (n * n) + n * n ≤ 38 * (n * n) := by omega
    omega
  · unfold handoff31W round31Writes; omega
  · rintro (h | h | h)
    · exact piece31Writes_sub_round n 0 0 0 a (lay31_seg_pos n) (type31Writes_sub_piece n 0 0 0 a h)
    · exact cls h
    · exact stage h
  · rintro j p c hp (h | h | h)
    · exact piece31Writes_sub_round n j p c a hp h
    · exact cls h
    · exact stage h

end Writes

section Keep

public theorem draws33_keep (n a : ℕ) (h1 : segBase n 27 ≤ a) (h2 : a < segBase n 28) :
    ¬ round31Writes n a ∧ ¬ loop31Writes n a ∧ ¬ symbol33Writes n a ∧
    (∀ k, k ≤ 180 → ¬ build33Writes n k a) ∧ ¬ stage33Writes n a ∧
    ¬ classify33Writes n (lay33Route n) a ∧ ¬ rep37Writes n a ∧ ¬ handoff31W n a ∧
    ¬ type33Writes n a ∧ (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧
    (∀ dst, ¬ conv31Writes n dst a) := by
  obtain ⟨r, l⟩ := writes31_keep n a (Or.inr (Or.inr ⟨h1, h2⟩))
  obtain ⟨s, b, st, c, rp, ho, ty, pc⟩ := writes33_sub_round31 n a
  refine ⟨r, l, fun h ↦ r (s h), fun k hk h ↦ r (b k hk h), fun h ↦ r (st h), fun h ↦ r (c h),
    fun h ↦ r (rp h), fun h ↦ r (ho h), fun h ↦ r (ty h), fun j p c hp h ↦ r (pc j p c hp h),
    fun dst h ↦ r (piece31Writes_sub_round n 0 0 0 a (lay31_seg_pos n)
      (type31Writes_sub_piece n 0 0 0 a (conv31Writes_sub_type n dst a h)))⟩

public theorem orders33_keep (n : ℕ) {k a : ℕ} (hk : GlobalSlot33 k)
    (h1 : lay31OrdSlot n k ≤ a) (h2 : a < lay31OrdSlot n k + 2 * n) :
    (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧ ¬ type33Writes n a ∧
    (∀ dst, ¬ conv31Writes n dst a) ∧ (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧
    ¬ symbol33Writes n a ∧ ¬ sfpWrites ctl33Sfp (lay33Y n) n a ∧
    ¬ sfpWrites ctl33Sfp (lay33X n) n a ∧
    (∀ k', k' ≤ 180 → k' ≠ k → ¬ build33Writes n k' a) ∧
    ¬ rep37Writes n a ∧ ¬ rp31LoopW n a := by
  obtain ⟨hk180, n1, n2, -⟩ := globalSlot33_facts hk
  obtain ⟨e, b⟩ := slot33_bounds n hk180
  have F := lay33_facts n
  have top := repIdTop31 n
  have inR : 27 * seg n ≤ a ∧ a < repIdBase31 n 73 := by omega
  have pk : ∀ j p c, p < seg n → ¬ piece31Writes n j p c a := fun j p c hp ↦
    piece31Writes_keep n j p c a hp (by rw [show segBase n 27 = 27 * seg n from rfl]; omega)
  have stg : ¬ stage33Writes n a := by
    unfold stage33Writes lay31OrdSlot slot33StageSrc slot33StageDst
    rw [e] at h1 h2
    rcases Nat.lt_or_ge k 3 with lt | ge
    · have : k = 0 := by omega
      subst this
      omega
    · have : 3 * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ ge
      omega
  have cls : ¬ classify33Writes n (lay33Route n) a := by
    unfold classify33Writes; omega
  have ty : ¬ type31Writes n a := fun h ↦ pk 0 0 0 (lay31_seg_pos n)
    (type31Writes_sub_piece n 0 0 0 a h)
  refine ⟨fun j p c hp h ↦ ?_, ?_, fun dst h ↦ ty (conv31Writes_sub_type n dst a h),
    fun j p c hp h ↦ ?_, ?_, ?_, ?_, fun k' hk' hne h ↦ ?_, ?_, ?_⟩
  · rcases h with h | h | h
    · exact pk j p c hp h
    · exact cls h
    · exact stg h
  · rintro (h | h | h)
    · exact ty h
    · exact cls h
    · exact stg h
  · have hb := bank74_index (j + 1)
    have hbank : regionBase n (bank74 (j + 1)) = (9 + (j + 1) % 2) * seg n := by
      unfold regionBase segBase; rw [hb]
    have : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n := Nat.mul_le_mul_right _ (by omega)
    unfold ImproveAudit.dr31LW at h
    rw [hbank] at h
    omega
  · unfold symbol33Writes; omega
  · unfold sfpWrites; omega
  · unfold sfpWrites; omega
  · unfold build33Writes at h
    obtain ⟨e', b'⟩ := slot33_bounds n hk'
    rcases Nat.lt_or_gt_of_ne hne with lt | gt
    · have := lay31_ordSlot_le (n := n) lt
      omega
    · have := lay31_ordSlot_le (n := n) gt
      omega
  · unfold rep37Writes rp31W; omega
  · unfold rp31LoopW; omega

public theorem stage33_keep (n : ℕ) {a : ℕ}
    (h : (lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n) ∨
      (lay31OrdSlot n slot33StageDst ≤ a ∧ a < lay31OrdSlot n slot33StageDst + n)) :
    (∀ dst, ¬ conv31Writes n dst a) ∧ ¬ type31Writes n a ∧ ¬ c31PrepW n a ∧
    ¬ classify33Writes n (lay33Route n) a := by
  have F := lay33_facts n
  have top := repIdTop31 n
  unfold lay31OrdSlot slot33StageSrc slot33StageDst at h
  have inR : 27 * seg n ≤ a ∧ a < repIdBase31 n 73 := by omega
  have pk := piece31Writes_keep n 0 0 0 a (lay31_seg_pos n)
    (by rw [show segBase n 27 = 27 * seg n from rfl]; omega)
  have ty : ¬ type31Writes n a := fun t ↦ pk (type31Writes_sub_piece n 0 0 0 a t)
  refine ⟨fun dst c ↦ ty (conv31Writes_sub_type n dst a c), ty, ?_, ?_⟩
  · unfold c31PrepW; omega
  · unfold classify33Writes; omega

public theorem route33_keep (n : ℕ) {a : ℕ} (h1 : lay33Route n ≤ a) (h2 : a < lay33Route n + n) :
    (∀ dst, ¬ conv31Writes n dst a) ∧ ¬ type31Writes n a ∧
    (∀ j p c, p < seg n → ¬ piece31Writes n j p c a) ∧
    (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧ ¬ stage33Writes n a ∧
    ¬ rep37Writes n a ∧ ¬ rp31LoopW n a ∧ ¬ handoff31W n a := by
  have F := lay33_facts n
  have top := repIdTop31 n
  have inR : 27 * seg n ≤ a ∧ a < repIdBase31 n 73 := by omega
  have pk : ∀ j p c, p < seg n → ¬ piece31Writes n j p c a := fun j p c hp ↦
    piece31Writes_keep n j p c a hp (by rw [show segBase n 27 = 27 * seg n from rfl]; omega)
  have ty : ¬ type31Writes n a := fun t ↦ pk 0 0 0 (lay31_seg_pos n)
    (type31Writes_sub_piece n 0 0 0 a t)
  refine ⟨fun dst c ↦ ty (conv31Writes_sub_type n dst a c), ty, pk, fun j p c hp h ↦ ?_, ?_, ?_,
    ?_, ?_⟩
  · have hb := bank74_index (j + 1)
    have hbank : regionBase n (bank74 (j + 1)) = (9 + (j + 1) % 2) * seg n := by
      unfold regionBase segBase; rw [hb]
    have : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n := Nat.mul_le_mul_right _ (by omega)
    unfold ImproveAudit.dr31LW at h
    rw [hbank] at h
    omega
  · unfold stage33Writes lay31OrdSlot slot33StageSrc slot33StageDst; omega
  · unfold rep37Writes rp31W; omega
  · unfold rp31LoopW; omega
  · unfold handoff31W; omega

public theorem lsd33_keep (n a : ℕ) :
    ((lay33X n ≤ a ∧ a < lay33Digit n) ∨ (lay33OrdCtl n ≤ a ∧ a < lay33Route n) →
      ¬ symbol33Writes n a) ∧
    ((lay33Digit n ≤ a ∧ a < lay33Route n) →
      ¬ sfpWrites ctl33Sfp (lay33Y n) n a ∧ ¬ sfpWrites ctl33Sfp (lay33X n) n a) := by
  have F := lay33_facts n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold symbol33Writes; omega
  · unfold sfpWrites; omega

public theorem build33_keep_static (n : ℕ) {k a : ℕ} (hk : k ≤ 180)
    (h : (segBase n 1 ≤ a ∧ a < segBase n 4) ∨ (regionBase n .persist ≤ a ∧ a < segBase n 11) ∨
      (segBase n 27 ≤ a ∧ a < segBase n 28) ∨ (segBase n 30 ≤ a ∧ a < repIdBase31 n 73)) :
    ¬ build33Writes n k a ∧ ¬ symbol33Writes n a := by
  have F := lay33_facts n
  have top := repIdTop31 n
  obtain ⟨e, b⟩ := slot33_bounds n hk
  have s11 : segBase n 11 = 11 * seg n := rfl
  refine ⟨?_, ?_⟩
  · unfold build33Writes; omega
  · unfold symbol33Writes; omega

public theorem rep33_keep (n a : ℕ) (h1 : segBase n 30 ≤ a) (h2 : a < repIdBase31 n 73) :
    (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧ ¬ type33Writes n a ∧
    (∀ dst, ¬ conv31Writes n dst a) ∧ (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧
    (∀ k, k ≤ 180 → ¬ build33Writes n k a) ∧ ¬ symbol33Writes n a ∧
    ¬ sfpWrites ctl33Sfp (lay33Y n) n a ∧ ¬ sfpWrites ctl33Sfp (lay33X n) n a ∧
    ¬ stage33Writes n a ∧ ¬ classify33Writes n (lay33Route n) a ∧ ¬ handoff31W n a := by
  have F := lay33_facts n
  have top := repIdTop31 n
  have inR : 27 * seg n ≤ a ∧ a < repIdBase31 n 73 := by omega
  have pk : ∀ j p c, p < seg n → ¬ piece31Writes n j p c a := fun j p c hp ↦
    piece31Writes_keep n j p c a hp (by rw [show segBase n 27 = 27 * seg n from rfl]; omega)
  have ty : ¬ type31Writes n a := fun t ↦ pk 0 0 0 (lay31_seg_pos n)
    (type31Writes_sub_piece n 0 0 0 a t)
  have stg : ¬ stage33Writes n a := by unfold stage33Writes lay31OrdSlot slot33StageSrc slot33StageDst; omega
  have cls : ¬ classify33Writes n (lay33Route n) a := by unfold classify33Writes; omega
  refine ⟨fun j p c hp h ↦ ?_, ?_, fun dst c ↦ ty (conv31Writes_sub_type n dst a c),
    fun j p c hp h ↦ ?_, fun k hk h ↦ ?_, ?_, ?_, ?_, stg, cls, ?_⟩
  · rcases h with h | h | h
    · exact pk j p c hp h
    · exact cls h
    · exact stg h
  · rintro (h | h | h)
    · exact ty h
    · exact cls h
    · exact stg h
  · have hb := bank74_index (j + 1)
    have hbank : regionBase n (bank74 (j + 1)) = (9 + (j + 1) % 2) * seg n := by
      unfold regionBase segBase; rw [hb]
    have : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n := Nat.mul_le_mul_right _ (by omega)
    unfold ImproveAudit.dr31LW at h
    rw [hbank] at h
    omega
  · obtain ⟨e, b⟩ := slot33_bounds n hk
    unfold build33Writes at h
    omega
  · unfold symbol33Writes; omega
  · unfold sfpWrites; omega
  · unfold sfpWrites; omega
  · unfold handoff31W; omega

public theorem rep37_in_region (n : ℕ) :
    segBase n 30 ≤ lay33RepTab37 n ∧ lay33RepTab37 n + n * n ≤ segBase n 31 ∧
    segBase n 31 ≤ lay33RepId37 n ∧ lay33RepId37 n + (2 * n + 1) ≤ repIdBase31 n 73 := by
  have F := lay33_facts n
  omega

public theorem rep37_keeps_other (n : ℕ) {fi a : ℕ} (hfi : fi < 73) (hne : fi ≠ 37)
    (h : (repIdBase31 n fi ≤ a ∧ a < repIdBase31 n fi + (2 * n + 1)) ∨
      (repTabBase31 n fi ≤ a ∧ a < repTabBase31 n fi + n * n)) :
    ¬ rep37Writes n a := by
  have F := lay33_facts n
  have eI : repIdBase31 n fi = 31 * seg n + fi * (2 * n + 1) := rfl
  have eT : repTabBase31 n fi = 30 * seg n + fi * (n * n) := rfl
  have bI : fi * (2 * n + 1) ≤ 72 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have bT : fi * (n * n) ≤ 72 * (n * n) := Nat.mul_le_mul_right _ (by omega)
  unfold rep37Writes rp31W
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · have cI : (fi + 1) * (2 * n + 1) ≤ 37 * (2 * n + 1) := Nat.mul_le_mul_right _ lt
    have cT : (fi + 1) * (n * n) ≤ 37 * (n * n) := Nat.mul_le_mul_right _ lt
    have dI : (fi + 1) * (2 * n + 1) = fi * (2 * n + 1) + (2 * n + 1) := by ring
    have dT : (fi + 1) * (n * n) = fi * (n * n) + n * n := by ring
    omega
  · have cI : 38 * (2 * n + 1) ≤ fi * (2 * n + 1) := Nat.mul_le_mul_right _ gt
    have cT : 38 * (n * n) ≤ fi * (n * n) := Nat.mul_le_mul_right _ gt
    omega

public theorem roundFrame_off_orders (n : ℕ) {k a : ℕ} (hk : GlobalSlot33 k ∨ k = 1 ∨ k = 2)
    (h1 : lay31OrdSlot n k ≤ a) (h2 : a < lay31OrdSlot n k + 2 * n) :
    ¬ (lay31RoundFrame n ≤ a ∧ a < lay31RoundFrame n + 64) := by
  have hk' : k ≤ 72 ∨ (109 ≤ k ∧ k ≤ 180) := by unfold GlobalSlot33 at hk; omega
  have fr : lay31RoundFrame n = 29 * seg n + 146 * n := by
    unfold lay31RoundFrame lay31Ord segBase; ring
  have e : lay31OrdSlot n k = 29 * seg n + k * (2 * n) := rfl
  rw [fr]
  rw [e] at h1 h2
  rcases hk' with lo | hi
  · have : k * (2 * n) ≤ 72 * (2 * n) := Nat.mul_le_mul_right _ lo
    omega
  · have : 109 * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hi.1
    rcases Nat.eq_zero_or_pos n with z | pos
    · subst z; simp at h2; omega
    · omega

public theorem dir33K_keep (n : ℕ) :
    low74Dir ≤ dir33K ∧ dir33K < cstackBase ∧ ¬ BaselineDirCell dir33K ∧
    ¬ (dir31ConvFrame ≤ dir33K ∧ dir33K ≤ dir31Nu) ∧
    ¬ round31Writes n dir33K ∧ ¬ loop31Writes n dir33K := by
  obtain ⟨r, l⟩ := writes31_keep n dir33K
    (Or.inl ⟨by unfold low74Dir dir33K; omega, by unfold cstackBase dir33K; omega,
      by unfold dir33K dir74Ans; omega⟩)
  refine ⟨by decide, by decide, ?_, ?_, r, l⟩
  · unfold BaselineDirCell dir33K; omega
  · unfold dir31ConvFrame dir31Nu dir33K; omega

end Keep

section Mem

variable {n : ℕ}

public theorem DrawsAt33.of_frame {ctx : Section74Context n} {u : Draws33 ctx}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : DrawsAt33 ctx u m) (f : FrameOn W m m')
    (hW : ∀ a, segBase n 27 ≤ a → a < segBase n 28 → ¬ W a) : DrawsAt33 ctx u m' := by
  obtain ⟨cap, hs⟩ := h
  have F := lay33_facts n
  refine ⟨cap, fun i ↦ holds_frame f (hs i) (by have := i.isLt; omega) (hW _ (by omega)
    (by have := i.isLt; omega))⟩

public theorem DrawsAt33.of_round31 {ctx : Section74Context n} {u : Draws33 ctx}
    {m m' : Mem (wordWidth 96 n)} (h : DrawsAt33 ctx u m)
    (f : FrameOn (round31Writes n) m m' ∨ FrameOn (loop31Writes n) m m') : DrawsAt33 ctx u m' := by
  rcases f with f | f
  · exact h.of_frame f fun a h1 h2 ↦ (draws33_keep n a h1 h2).1
  · exact h.of_frame f fun a h1 h2 ↦ (draws33_keep n a h1 h2).2.1

public theorem drawsAt33_cap (ctx : Section74Context n) (hΔ : ctx.Δ ≤ n + 2) :
    lay33Draws n + ctx.Δ ^ 2 ≤ segBase n 28 := by
  have q := quadratic_le_seg n
  have : ctx.Δ ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hΔ 2
  have e1 : lay33Draws n = 27 * seg n := rfl
  have e2 : segBase n 28 = 28 * seg n := rfl
  omega

public theorem orderWords31_of_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {k : ℕ}
    {ord : Fin n ≃ Fin n} (hk : k ≤ 180) (h : OrderWords31 m (lay31OrdSlot n k) ord)
    (f : FrameOn W m m')
    (hW : ∀ a, lay31OrdSlot n k ≤ a → a < lay31OrdSlot n k + 2 * n → ¬ W a) :
    OrderWords31 m' (lay31OrdSlot n k) ord := by
  obtain ⟨e, b⟩ := slot33_bounds n hk
  have F := lay33_facts n
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun r ↦ holds_frame f (h1 r) (by have := r.isLt; omega)
    (hW _ (by omega) (by have := r.isLt; omega)), fun x ↦ holds_frame f (h2 x)
    (by have := x.isLt; omega) (hW _ (by omega) (by have := x.isLt; omega))⟩

public theorem repWords31_block_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {fi : ℕ} (hfi : fi < 73) {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (h : RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m) (fr : FrameOn W m m')
    (hI : ∀ a, repIdBase31 n fi ≤ a → a < repIdBase31 n fi + (2 * n + 1) → ¬ W a)
    (hT : ∀ a, repTabBase31 n fi ≤ a → a < repTabBase31 n fi + n * n → ¬ W a) :
    RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have qn := repQ31_le ctx raw j f
  obtain ⟨-, I2⟩ := repIdBase31_fits n hfi
  obtain ⟨-, T2⟩ := repTabBase31_fits n hfi
  have hw : segBase n 32 ≤ 2 ^ wordWidth 96 n := by
    have := segments_fit n; unfold segBase; omega
  have s31 : segBase n 31 ≤ segBase n 32 := by unfold segBase; nlinarith
  refine ⟨fun x ↦ holds_frame fr (h1 x) (by have := x.isLt; omega)
      (hI _ (by omega) (by have := x.isLt; omega)),
    fun a ↦ holds_frame fr (h2 a) (by have := a.isLt; omega)
      (hI _ (by omega) (by have := a.isLt; omega)),
    holds_frame fr h3 (by omega) (hI _ (by omega) (by omega)), fun a s ↦ ?_⟩
  have ha := a.isLt
  have hs := s.isLt
  have : ((a : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  have e : ((a : ℕ) + 1) * n = (a : ℕ) * n + n := by ring
  exact holds_frame fr (h4 a s) (by omega) (hT _ (by omega) (by omega))

public theorem repWords37_keep {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : RepWords31 ctx raw j f (lay33RepId37 n) (lay33RepTab37 n) m) (fr : FrameOn W m m')
    (hW : (∃ j' p c, p < seg n ∧ W = piece33Writes n j' p c) ∨ W = type33Writes n ∨
      (∃ k, k ≤ 180 ∧ W = build33Writes n k) ∨ W = stage33Writes n ∨
      W = classify33Writes n (lay33Route n) ∨ W = handoff31W n) :
    RepWords31 ctx raw j f (lay33RepId37 n) (lay33RepTab37 n) m' := by
  refine BeyondImp033Conv.repWords33_frame (fi := 37) (by norm_num) h fr fun a h1 h2 ↦ ?_
  have K := rep33_keep n a h1 h2
  rcases hW with ⟨j', p, c, hp, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact K.1 j' p c hp
  · exact K.2.1
  · exact K.2.2.2.2.1 k hk
  · exact K.2.2.2.2.2.2.2.2.1
  · exact K.2.2.2.2.2.2.2.2.2.1
  · exact K.2.2.2.2.2.2.2.2.2.2

public theorem repWords_other_of_rep37 {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {fi : ℕ} (hfi : fi < 73) (hne : fi ≠ 37) {m m' : Mem (wordWidth 96 n)}
    (h : RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m)
    (fr : FrameOn (rep37Writes n) m m') :
    RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m' :=
  repWords31_block_frame hfi h fr
    (fun _ h1 h2 ↦ rep37_keeps_other n hfi hne (Or.inl ⟨h1, h2⟩))
    (fun _ h1 h2 ↦ rep37_keeps_other n hfi hne (Or.inr ⟨h1, h2⟩))

end Mem

public structure Layout33Ok (n : ℕ) : Prop where

  fit : lay33Route n + n ≤ segBase n 29 ∧ lay31OrdSlot n 181 ≤ segBase n 30 ∧
    lay33RepTab37 n + n * n ≤ segBase n 31 ∧ lay33RepId37 n + (2 * n + 1) ≤ segBase n 32 ∧
    lay33BitB n + n ≤ regionBase n .rows + seg n ∧ segBase n 37 < 2 ^ wordWidth 96 n ∧
    ctl33Sfp + 19 ≤ 176 ∧ dir33K < cstackBase

  drawsCap : ∀ Δ, Δ ≤ n + 2 → lay33Draws n + Δ ^ 2 ≤ segBase n 28

  subRound : ∀ a, (symbol33Writes n a → round31Writes n a) ∧
    (∀ k, k ≤ 180 → build33Writes n k a → round31Writes n a) ∧
    (stage33Writes n a → round31Writes n a) ∧
    (classify33Writes n (lay33Route n) a → round31Writes n a) ∧
    (rep37Writes n a → round31Writes n a) ∧ (handoff31W n a → round31Writes n a) ∧
    (type33Writes n a → round31Writes n a) ∧
    (∀ j p c, p < seg n → piece33Writes n j p c a → round31Writes n a)

  draws : ∀ a, segBase n 27 ≤ a → a < segBase n 28 → ¬ round31Writes n a ∧ ¬ loop31Writes n a

  orders : ∀ k a, GlobalSlot33 k → lay31OrdSlot n k ≤ a → a < lay31OrdSlot n k + 2 * n →
    (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧ ¬ type33Writes n a ∧
    (∀ dst, ¬ conv31Writes n dst a) ∧ (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧
    ¬ symbol33Writes n a ∧ ¬ sfpWrites ctl33Sfp (lay33Y n) n a ∧
    ¬ sfpWrites ctl33Sfp (lay33X n) n a ∧
    (∀ k', k' ≤ 180 → k' ≠ k → ¬ build33Writes n k' a) ∧ ¬ rep37Writes n a ∧ ¬ rp31LoopW n a

  staged : ∀ a, ((lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n) ∨
      (lay31OrdSlot n slot33StageDst ≤ a ∧ a < lay31OrdSlot n slot33StageDst + n)) →
    (∀ dst, ¬ conv31Writes n dst a) ∧ ¬ type31Writes n a ∧ ¬ c31PrepW n a ∧
    ¬ classify33Writes n (lay33Route n) a

  route : ∀ a, lay33Route n ≤ a → a < lay33Route n + n →
    (∀ dst, ¬ conv31Writes n dst a) ∧ ¬ type31Writes n a ∧
    (∀ j p c, p < seg n → ¬ piece31Writes n j p c a) ∧
    (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧ ¬ stage33Writes n a ∧
    ¬ rep37Writes n a ∧ ¬ rp31LoopW n a ∧ ¬ handoff31W n a

  reps : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 →
    (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧ ¬ type33Writes n a ∧
    (∀ k, k ≤ 180 → ¬ build33Writes n k a) ∧ ¬ stage33Writes n a ∧
    ¬ classify33Writes n (lay33Route n) a

  rep37 : ∀ fi a, fi < 73 → fi ≠ 37 →
    ((repIdBase31 n fi ≤ a ∧ a < repIdBase31 n fi + (2 * n + 1)) ∨
      (repTabBase31 n fi ≤ a ∧ a < repTabBase31 n fi + n * n)) → ¬ rep37Writes n a

  lsd : ∀ a, ((lay33X n ≤ a ∧ a < lay33Digit n) ∨ (lay33OrdCtl n ≤ a ∧ a < lay33Route n) →
      ¬ symbol33Writes n a) ∧
    ((lay33Digit n ≤ a ∧ a < lay33Route n) →
      ¬ sfpWrites ctl33Sfp (lay33Y n) n a ∧ ¬ sfpWrites ctl33Sfp (lay33X n) n a)

  buildStatic : ∀ k a, k ≤ 180 →
    ((segBase n 1 ≤ a ∧ a < segBase n 4) ∨ (regionBase n .persist ≤ a ∧ a < segBase n 11) ∨
      (segBase n 27 ≤ a ∧ a < segBase n 28) ∨ (segBase n 30 ≤ a ∧ a < repIdBase31 n 73)) →
    ¬ build33Writes n k a ∧ ¬ symbol33Writes n a

  sfpLay : SfpLayout (wordWidth 96 n) ctl33Sfp (lay33X n) (lay33Digit n) (lay33Y n) n n ∧
    SfpLayout (wordWidth 96 n) ctl33Sfp (lay33Y n) (lay33Digit n) (lay33X n) n n

  report : 128 ≤ ctl33Rep ∧ ctl33Rep + 19 ≤ ctl33Sym ∧ ctl33Sym + 5 ≤ ctl33Sfp ∧
    regionBase n .bfsWork + seg n ≤ lay33BitA n ∧ lay33BitA n + n < 2 ^ wordWidth 96 n ∧
    regionBase n .bfsWork + seg n ≤ lay33BitB n ∧ lay33BitB n + n < 2 ^ wordWidth 96 n

  classify : segBase n 28 ≤ lay33Route n ∧ lay33Route n + n ≤ segBase n 29 ∧
    regionBase n .bfsWork ≤ lay33Route n ∧ lay33Route n + n < 2 ^ wordWidth 96 n

  frame : ∀ k a, (GlobalSlot33 k ∨ k = 1 ∨ k = 2) → lay31OrdSlot n k ≤ a →
    a < lay31OrdSlot n k + 2 * n → ¬ (lay31RoundFrame n ≤ a ∧ a < lay31RoundFrame n + 64)

  dirK : ¬ BaselineDirCell dir33K ∧ ¬ round31Writes n dir33K ∧ ¬ loop31Writes n dir33K

public theorem layout33Ok (n : ℕ) : Layout33Ok n := by
  have F := lay33_facts n
  obtain ⟨-, top⟩ := slot33_top n
  have hrows : regionBase n .rows + seg n ≤ 2 ^ wordWidth 96 n := by omega
  refine ⟨⟨by omega, top, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun Δ hΔ ↦ ?_, writes33_sub_round31 n, fun a h1 h2 ↦ ⟨(draws33_keep n a h1 h2).1,
      (draws33_keep n a h1 h2).2.1⟩, fun k a hk h1 h2 ↦ orders33_keep n hk h1 h2,
    fun a h ↦ stage33_keep n h, fun a h1 h2 ↦ route33_keep n h1 h2, fun a h1 h2 ↦ ?_,
    fun fi a hfi hne h ↦ rep37_keeps_other n hfi hne h, lsd33_keep n,
    fun k a hk h ↦ build33_keep_static n hk h, ⟨?_, ?_⟩, ?_, ?_,
    fun k a hk h1 h2 ↦ roundFrame_off_orders n hk h1 h2, ?_⟩
  · have q := quadratic_le_seg n
    have : Δ ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hΔ 2
    omega
  · obtain ⟨a1, a2, -, -, a5, a6, -, -, -, a10, -⟩ := rep33_keep n a h1 h2
    exact ⟨a1, a2, a5, (rep33_keep n a h1 h2).2.2.2.2.2.2.2.2.1, a10⟩
  · constructor <;> (try omega)
  · constructor <;> (try omega)
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega⟩
  · obtain ⟨-, -, b, -, r, l⟩ := dir33K_keep n
    exact ⟨b, r, l⟩

end BeyondImp033Layout

#print axioms BeyondImp033Layout.ord33Slot_injOn
#print axioms BeyondImp033Layout.ord33Slot_global
#print axioms BeyondImp033Layout.famIdx33_lt
#print axioms BeyondImp033Layout.famIdx33_injOn
#print axioms BeyondImp033Layout.famIdx33_block37
#print axioms BeyondImp033Layout.lay33_facts
#print axioms BeyondImp033Layout.slot33_top
#print axioms BeyondImp033Layout.rowReport_sub_symbol33
#print axioms BeyondImp033Layout.sfp_sub_build33
#print axioms BeyondImp033Layout.symbol_sub_build33
#print axioms BeyondImp033Layout.writes33_sub_round31
#print axioms BeyondImp033Layout.draws33_keep
#print axioms BeyondImp033Layout.orders33_keep
#print axioms BeyondImp033Layout.stage33_keep
#print axioms BeyondImp033Layout.route33_keep
#print axioms BeyondImp033Layout.lsd33_keep
#print axioms BeyondImp033Layout.build33_keep_static
#print axioms BeyondImp033Layout.rep33_keep
#print axioms BeyondImp033Layout.rep37_keeps_other
#print axioms BeyondImp033Layout.roundFrame_off_orders
#print axioms BeyondImp033Layout.dir33K_keep
#print axioms BeyondImp033Layout.DrawsAt33.of_frame
#print axioms BeyondImp033Layout.DrawsAt33.of_round31
#print axioms BeyondImp033Layout.drawsAt33_cap
#print axioms BeyondImp033Layout.orderWords31_of_frame
#print axioms BeyondImp033Layout.repWords31_block_frame
#print axioms BeyondImp033Layout.repWords37_keep
#print axioms BeyondImp033Layout.repWords_other_of_rep37
#print axioms BeyondImp033Layout.layout33Ok
