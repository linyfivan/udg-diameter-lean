module

public import BeyondImp038DynamicOrAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DescSetup
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038Dyn BeyondImp038DynOr

section Adapters
variable {w : ℕ}

public theorem eval_add38 {a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem eval_mul38 {a b : ℕ} :
    evalWordBinary .mul (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a * b))) := by
  simp [evalWordBinary, ofNat_mul_ofNat_eq]

public theorem add38 {m : Mem w} {dst x y a b v : ℕ} (ha : Holds m x a) (hb : Holds m y b)
    (hv : a + b = v) (fx : x < 2 ^ w := by omega) (fy : y < 2 ^ w := by omega)
    (fd : dst < 2 ^ w := by omega) :
    MemSpec (wordOpCells .add dst x y) m (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst hv; exact wordOpCells_spec ha hb eval_add38 fx fy fd

public theorem mul38 {m : Mem w} {dst x y a b v : ℕ} (ha : Holds m x a) (hb : Holds m y b)
    (hv : a * b = v) (fx : x < 2 ^ w := by omega) (fy : y < 2 ^ w := by omega)
    (fd : dst < 2 ^ w := by omega) :
    MemSpec (wordOpCells .mul dst x y) m (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst hv; exact wordOpCells_spec ha hb eval_mul38 fx fy fd

public theorem lt38 {m : Mem w} {dst x y a b : ℕ} (ha : Holds m x a) (hb : Holds m y b)
    (a2 : a < 2 ^ w) (b2 : b < 2 ^ w) (fx : x < 2 ^ w := by omega) (fy : y < 2 ^ w := by omega)
    (fd : dst < 2 ^ w := by omega) :
    MemSpec (wordOpCells .lt dst x y) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (if a < b then 1 else 0))))) :=
  wordOpCells_spec ha hb (eval_lt_ofNat a2 b2) fx fy fd

end Adapters

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel, Nat.add_zero])

local macro "chain_only " h:ident : tactic =>
  `(tactic| (intro i fi ni; unfold $h at ni; simp (disch := omega) only [cellUpdate_other]))

@[expose] public def clogBody38 : Stmt :=
  .seq (wordOpCells .add 125 125 125) (.seq (addConstCell 124 124 1) (wordOpCells .lt 132 125 131))

@[expose] public def clogLoop38 : Stmt :=
  .seq (addConstCell 131 120 2) (.seq (storeConstCell 1 125) (.seq (storeConstCell 0 124)
    (.seq (wordOpCells .lt 132 125 131) (whileCell 132 clogBody38))))

@[expose] public def powers38 : Stmt :=
  .seq (wordOpCells .mul 133 125 125) (.seq (wordOpCells .mul 126 133 125)
  (.seq (wordOpCells .mul 134 133 133) (.seq (wordOpCells .mul 135 134 134)
  (.seq (wordOpCells .mul 127 135 134) (.seq (wordOpCells .mul 128 135 135)
  (.seq (wordOpCells .mul 136 128 128) (.seq (wordOpCells .mul 137 136 136)
  (.seq (wordOpCells .mul 138 137 128) (wordOpCells .mul 129 138 135)))))))))

@[expose] public def base38P : Stmt :=
  .seq (storeConstCell 37 139) (.seq (wordOpCells .mul 139 139 129)
  (.seq (wordOpCells .mul 140 121 125) (.seq (wordOpCells .add 140 140 122)
  (.seq (addConstCell 140 140 1) (.seq (wordOpCells .mul 140 140 128)
    (wordOpCells .add 130 139 140))))))

@[expose] public def nsParams38 : Stmt := .seq clogLoop38 (.seq powers38 base38P)

@[expose] public def PWin38 (a : ℕ) : Prop := 124 ≤ a ∧ a < 141

@[expose] public def PowWin38 (a : ℕ) : Prop := 126 ≤ a ∧ a < 139

@[expose] public def BaseWin38 (a : ℕ) : Prop := a = 130 ∨ (139 ≤ a ∧ a < 141)

section Params
variable {w : ℕ}

private theorem pow_clog_lt {n : ℕ} : 2 ^ Nat.clog 2 (n + 2) < 2 * (n + 2) := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2)).pred := by
    rw [← pow_succ']
    congr 1
  omega

private theorem word_ne_zero_of_holds {m : Mem w} {a v : ℕ} {u : BitVec w} (h : Holds m a v)
    (hu : m (BitVec.ofNat w a) = some (.word u)) (hz : u ≠ 0) : v % 2 ^ w ≠ 0 := by
  intro e
  rw [h] at hu
  simp only [Option.some.injEq, Value.word.injEq] at hu
  apply hz
  rw [← hu]
  apply BitVec.eq_of_toNat_eq
  simp [e]

public theorem clogLoop38_spec {n : ℕ} {m : Mem w} (hN : Holds m 120 n)
    (fit : 2 * (n + 2) ≤ 2 ^ w) (cells : 256 ≤ 2 ^ w) :
    MemSpec clogLoop38 m fun c m' ↦ Holds m' 124 (Nat.clog 2 (n + 2)) ∧
      Holds m' 125 (2 ^ Nat.clog 2 (n + 2)) ∧ Holds m' 131 (n + 2) ∧ Only PWin38 m m' ∧
      c ≤ 24 * Nat.clog 2 (n + 2) + 22 := by
  have zlt : 2 ^ Nat.clog 2 (n + 2) < 2 ^ w := lt_of_lt_of_le pow_clog_lt fit
  have nle := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
  unfold clogLoop38
  mstep addConstCell_spec hN
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep lt38 (a := 1) (b := n + 2) (by hread) (by hread) (by omega) (by omega)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun j m' ↦ Holds m' 125 (2 ^ j) ∧ Holds m' 124 j ∧
      Holds m' 132 (if 2 ^ j < n + 2 then 1 else 0) ∧ Holds m' 131 (n + 2) ∧
      j ≤ Nat.clog 2 (n + 2) ∧ Only PWin38 m m')
    (fun j ↦ Nat.clog 2 (n + 2) - j) (fun j ↦ 24 * (Nat.clog 2 (n + 2) - j)) (by omega)
    (fun j m' h ↦ ⟨_, h.2.2.1⟩) ?_ (g := 0) ?_) ?_
  · rintro j m' v ⟨h125, h124, h132, h131, hj, ho⟩ hv hz
    have hlt : 2 ^ j < n + 2 := by
      by_contra hc
      simp only [hc, ↓reduceIte] at h132
      exact word_ne_zero_of_holds h132 hv hz (by simp)
    have hjl : j < Nat.clog 2 (n + 2) := by
      by_contra hc
      have : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have pj : 2 ^ (j + 1) ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.pow_le_pow_right (by norm_num) hjl
    have e : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    unfold clogBody38
    mstep add38 h125 h125 e
    mstep addConstCell_spec (a := j) (by hread)
    mlast lt38 (a := 2 ^ (j + 1)) (b := n + 2) (by hread) (by hread) (by omega) (by omega)
    refine ⟨j + 1, ⟨by hread, by hread, by hread, by hread, hjl, ?_⟩, by omega, by omega⟩
    exact ((ho.upd (by unfold PWin38; omega) (by omega)).upd (by unfold PWin38; omega)
      (by omega)).upd (by unfold PWin38; omega) (by omega)
  · refine ⟨by hread, by hread, by simp only [pow_zero]; hread, by hread, Nat.zero_le _, ?_⟩
    intro i fi ni
    unfold PWin38 at ni
    simp (disch := omega) only [cellUpdate_other]
  · rintro c m' ⟨j, ⟨h125, h124, h132, h131, hj, ho⟩, h0, hc⟩
    have hge : ¬ 2 ^ j < n + 2 := by
      intro hc'
      simp only [hc', ↓reduceIte] at h132
      rw [h132] at h0
      simp only [Option.some.injEq, Value.word.injEq] at h0
      have := congrArg BitVec.toNat h0
      simp [Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)] at this
    have hjl : j = Nat.clog 2 (n + 2) :=
      le_antisymm hj (Nat.clog_le_of_le_pow (by omega))
    subst hjl
    refine ⟨h124, h125, h131, ?_, by omega⟩
    exact ho

public theorem powers38_spec {Z : ℕ} {m : Mem w} (hZ : Holds m 125 Z) (cells : 256 ≤ 2 ^ w) :
    MemSpec powers38 m fun c m' ↦ Holds m' 125 Z ∧ Holds m' 126 (Z ^ 3) ∧
      Holds m' 127 (Z ^ 12) ∧ Holds m' 128 (Z ^ 16) ∧ Holds m' 129 (Z ^ 88) ∧
      Only PowWin38 m m' ∧ c = 70 := by
  unfold powers38
  mstep mul38 (v := Z ^ 2) hZ hZ (by ring)
  mstep mul38 (a := Z ^ 2) (b := Z) (v := Z ^ 3) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 2) (b := Z ^ 2) (v := Z ^ 4) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 4) (b := Z ^ 4) (v := Z ^ 8) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 8) (b := Z ^ 4) (v := Z ^ 12) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 8) (b := Z ^ 8) (v := Z ^ 16) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 16) (b := Z ^ 16) (v := Z ^ 32) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 32) (b := Z ^ 32) (v := Z ^ 64) (by hread) (by hread) (by ring)
  mstep mul38 (a := Z ^ 64) (b := Z ^ 16) (v := Z ^ 80) (by hread) (by hread) (by ring)
  mlast mul38 (a := Z ^ 80) (b := Z ^ 8) (v := Z ^ 88) (by hread) (by hread) (by ring)
  exact ⟨by hread, by hread, by hread, by hread, by hread, by chain_only PowWin38, rfl⟩

public theorem base38P_spec {t g Z Z16 S : ℕ} {m : Mem w} (hT : Holds m 121 t)
    (hG : Holds m 122 g) (hZ : Holds m 125 Z) (h16 : Holds m 128 Z16) (h88 : Holds m 129 S)
    (cells : 256 ≤ 2 ^ w) :
    MemSpec base38P m fun c m' ↦ Holds m' 130 (37 * S + (t * Z + g + 1) * Z16) ∧
      Only BaseWin38 m m' ∧ c = 44 := by
  unfold base38P
  mstep storeConstCell_spec
  mstep mul38 (a := 37) (b := S) (v := 37 * S) (by hread) (by hread) rfl
  mstep mul38 (a := t) (b := Z) (v := t * Z) (by hread) (by hread) rfl
  mstep add38 (a := t * Z) (b := g) (v := t * Z + g) (by hread) (by hread) rfl
  mstep addConstCell_spec (a := t * Z + g) (by hread)
  mstep mul38 (a := t * Z + g + 1) (b := Z16) (v := (t * Z + g + 1) * Z16) (by hread) (by hread)
    rfl
  mlast add38 (a := 37 * S) (b := (t * Z + g + 1) * Z16) (by hread) (by hread) rfl
  exact ⟨by hread, by chain_only BaseWin38, rfl⟩

public theorem nsBase38_eq (n t g : ℕ) :
    nsBase38 n t g = 37 * zz38 n ^ 88 + (t * zz38 n + g + 1) * zz38 n ^ 16 := by
  unfold nsBase38 segBase arenaSeg38 nsIdx38 stride38
  rw [seg_eq]
  rfl

@[expose] public def ParamOut38 (n t g : ℕ) (m : Mem w) : Prop :=
  Holds m 124 (Nat.clog 2 (n + 2)) ∧ Holds m 125 (zz38 n) ∧ Holds m 126 (zz38 n ^ 3) ∧
    Holds m 127 (zz38 n ^ 12) ∧ Holds m 128 (zz38 n ^ 16) ∧ Holds m 129 (seg n) ∧
    Holds m 130 (nsBase38 n t g)

public theorem nsParams38_spec {n t g : ℕ} {m : Mem w} (hN : Holds m 120 n) (hT : Holds m 121 t)
    (hG : Holds m 122 g) (fit : 2 * (n + 2) ≤ 2 ^ w) (cells : 256 ≤ 2 ^ w) :
    MemSpec nsParams38 m fun c m' ↦ ParamOut38 n t g m' ∧ Only PWin38 m m' ∧
      c ≤ 24 * Nat.clog 2 (n + 2) + 136 := by
  unfold nsParams38
  refine MemSpec.bind (clogLoop38_spec hN fit cells) ?_
  rintro c1 m1 ⟨l1, z1, -, o1, k1⟩
  refine MemSpec.bind (powers38_spec z1 cells) ?_
  rintro c2 m2 ⟨z2, p3, p12, p16, p88, o2, rfl⟩
  have o2' : Only PWin38 m1 m2 := o2.mono fun a h ↦ by unfold PowWin38 at h; unfold PWin38; omega
  have o12 := o1.trans o2'
  have t2 : Holds m2 121 t := (o12 121 (by omega) (by unfold PWin38; omega)).trans hT
  have g2 : Holds m2 122 g := (o12 122 (by omega) (by unfold PWin38; omega)).trans hG
  refine MemSpec.mono (base38P_spec t2 g2 z2 p16 p88 cells) ?_
  rintro c3 m3 ⟨b3, o3, rfl⟩
  have rd : ∀ a, a < 130 → 124 ≤ a → m3 (BitVec.ofNat w a) = m2 (BitVec.ofNat w a) :=
    fun a h1 h2 ↦ o3 a (by omega) (by unfold BaseWin38; omega)
  have l2 : Holds m2 124 (Nat.clog 2 (n + 2)) := (o2 124 (by omega) (by unfold PowWin38; omega)).trans l1
  have ez : zz38 n = 2 ^ Nat.clog 2 (n + 2) := rfl
  refine ⟨⟨(rd 124 (by omega) le_rfl).trans l2, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    o12.trans (o3.mono fun a h ↦ by unfold BaseWin38 at h; unfold PWin38; omega), by omega⟩
  · rw [ez]; exact (rd 125 (by omega) (by omega)).trans z2
  · rw [ez]; exact (rd 126 (by omega) (by omega)).trans p3
  · rw [ez]; exact (rd 127 (by omega) (by omega)).trans p12
  · rw [ez]; exact (rd 128 (by omega) (by omega)).trans p16
  · rw [seg_eq]; exact (rd 129 (by omega) (by omega)).trans p88
  · rw [nsBase38_eq, ez]; exact b3

end Params

@[expose] public def addRun38 (dst src k : ℕ) : ℕ → Stmt
  | 0 => .prim (.wordConst 0 0)
  | c + 1 => .seq (addConstCell dst src k) (addRun38 (dst + 1) src (k + 1) c)

section Run
variable {w : ℕ}

public theorem addRun38_spec {src a : ℕ} (c : ℕ) :
    ∀ (dst k : ℕ) (m : Mem w), Holds m src a → src < 2 ^ w → dst + c ≤ 2 ^ w → k + c < 2 ^ w →
      (src < dst ∨ dst + c ≤ src) →
      MemSpec (addRun38 dst src k c) m fun cost m' ↦
        (∀ i, i < c → Holds m' (dst + i) (a + (k + i))) ∧
        Only (fun x ↦ dst ≤ x ∧ x < dst + c) m m' ∧ cost = 6 * c + 1 := by
  induction c with
  | zero =>
    intro dst k m _ _ _ _ _
    refine MemSpec.mono (Q₁ := fun k m' ↦ k = 1 ∧ m' = m) ?_ ?_
    · intro tape cursor σ hσ
      exact ⟨1, _, Exec.wordConst 0 (Nat.two_pow_pos w), rfl, by simp [hσ]⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨fun i h ↦ absurd h (by omega), fun _ _ _ ↦ rfl, rfl⟩
  | succ c ih =>
    intro dst k m ha fs fd fk hd
    refine MemSpec.bind (addConstCell_spec ha fs (by omega) (by omega)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine MemSpec.mono (ih (dst + 1) (k + 1) _ (by simp only [Holds]; rw [cellUpdate_other _ _ fs (by omega) (by omega)]; exact ha) fs (by omega) (by omega) (by omega)) ?_
    rintro cost m' ⟨hh, ho, rfl⟩
    refine ⟨fun i hi ↦ ?_, fun x fx nx ↦ ?_, by ring⟩
    · rcases i with _ | j
      · simp only [Holds, Nat.add_zero]
        rw [ho dst (by omega) (by omega), cellUpdate_same]
      · have := hh j (by omega)
        rwa [show dst + 1 + j = dst + (j + 1) by omega,
          show a + (k + 1 + j) = a + (k + (j + 1)) by omega] at this
    · rw [ho x fx (by omega), cellUpdate_other _ _ fx (by omega) (by omega)]

end Run

@[expose] public def descHead38 : Stmt :=
  .seq (copyWordCell 123 64) (.seq (wordOpCells .add 65 130 126)
  (.seq (wordOpCells .add 83 130 127) (.seq (wordOpCells .add 101 83 127)
  (.seq (wordOpCells .add 142 130 125) (.seq (wordOpCells .add 142 142 125)
  (.seq (addConstCell 118 142 15) (.seq (storeConstCell 9 141)
  (.seq (wordOpCells .mul 141 141 123) (.seq (wordOpCells .add 141 141 142)
  (.seq (addConstCell 143 141 24) (.seq (addConstCell 144 143 8) (addConstCell 145 143 25))))))))))))

@[expose] public def orDescFill38 : Stmt :=
  .seq descHead38 (.seq (addRun38 66 144 0 17) (.seq (addRun38 84 145 0 17)
    (.seq (addRun38 102 143 0 7) (addRun38 109 142 0 9))))

@[expose] public def HeadWin38 (a : ℕ) : Prop :=
  a = 64 ∨ a = 65 ∨ a = 83 ∨ a = 101 ∨ a = 118 ∨ (141 ≤ a ∧ a < 146)

@[expose] public def FillWin38 (a : ℕ) : Prop := (64 ≤ a ∧ a < 119) ∨ (141 ≤ a ∧ a < 146)

section Fill
variable {w : ℕ} {n t g b : ℕ}

public theorem descHead38_spec {m : Mem w} (P : ParamOut38 n t g m) (hb : Holds m 123 b)
    (cells : 256 ≤ 2 ^ w) :
    MemSpec descHead38 m fun c m' ↦ Holds m' 64 b ∧ Holds m' 65 (nsDictS38 n t g b).Bd ∧
      Holds m' 83 (nsDictS38 n t g b).Bc ∧ Holds m' 101 (nsDictS38 n t g b).inv ∧
      Holds m' 118 (nsS38 n t g) ∧ Holds m' 142 (nsW38 n t g) ∧
      Holds m' 143 (nsDictS38 n t g b).X ∧ Holds m' 144 (nsDictS38 n t g b).Cd ∧
      Holds m' 145 (nsDictS38 n t g b).Cc ∧ Only HeadWin38 m m' ∧ c = 80 := by
  obtain ⟨-, hZ, h3, h12, -, -, hB⟩ := P
  unfold descHead38
  mstep copyWordCell_spec hb
  mstep add38 (a := nsBase38 n t g) (b := zz38 n ^ 3) (v := (nsDictS38 n t g b).Bd)
    (by hread) (by hread) rfl
  mstep add38 (a := nsBase38 n t g) (b := zz38 n ^ 12) (v := (nsDictS38 n t g b).Bc)
    (by hread) (by hread) (by simp only [nsDictS38, regBase38, regStride38]; ring)
  mstep add38 (a := (nsDictS38 n t g b).Bc) (b := zz38 n ^ 12) (v := (nsDictS38 n t g b).inv)
    (by hread) (by hread) (by simp only [nsDictS38, regBase38, regStride38, invBase38]; ring)
  mstep add38 (a := nsBase38 n t g) (b := zz38 n) (v := nsBase38 n t g + zz38 n)
    (by hread) (by hread) rfl
  mstep add38 (a := nsBase38 n t g + zz38 n) (b := zz38 n) (v := nsW38 n t g)
    (by hread) (by hread) (by unfold nsW38; ring)
  mstep addConstCell_spec (a := nsW38 n t g) (by hread)
  mstep storeConstCell_spec
  mstep mul38 (a := 9) (b := b) (v := 9 * b) (by hread) (by hread) rfl
  mstep add38 (a := 9 * b) (b := nsW38 n t g) (v := nsW38 n t g + 9 * b)
    (by hread) (by hread) (by ring)
  mstep addConstCell_spec (a := nsW38 n t g + 9 * b) (by hread)
  mstep addConstCell_spec (a := nsW38 n t g + 9 * b + 24) (by hread)
  mlast addConstCell_spec (a := nsW38 n t g + 9 * b + 24) (by hread)
  have eS : nsS38 n t g = nsW38 n t g + 15 := rfl
  have eX : (nsDictS38 n t g b).X = nsW38 n t g + 9 * b + 24 := rfl
  have eD : (nsDictS38 n t g b).Cd = nsW38 n t g + 9 * b + 24 + 8 := by
    simp only [nsDictS38, nsW38]
  have eC : (nsDictS38 n t g b).Cc = nsW38 n t g + 9 * b + 24 + 25 := by
    simp only [nsDictS38, nsW38]
  rw [eS, eX, eD, eC]
  exact ⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    by chain_only HeadWin38, rfl⟩

public theorem orDescFill38_spec {m : Mem w} (P : ParamOut38 n t g m) (hb : Holds m 123 b)
    (cells : 256 ≤ 2 ^ w) :
    MemSpec orDescFill38 m fun c m' ↦ Desc38 orD38 55 (nsOrVals38 n t g b) m' ∧
      Only FillWin38 m m' ∧ c = 384 := by
  unfold orDescFill38
  refine MemSpec.bind (descHead38_spec P hb cells) ?_
  rintro c0 m0 ⟨f0, f1, f19, f37, f54, hW, hX, hD, hC, o0, rfl⟩
  refine MemSpec.bind (addRun38_spec 17 66 0 m0 hD (by omega) (by omega) (by omega)
    (by omega)) ?_
  rintro c1 m1 ⟨r1, o1, rfl⟩
  refine MemSpec.bind (addRun38_spec 17 84 0 m1
    ((o1 145 (by omega) (by omega)).trans hC) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c2 m2 ⟨r2, o2, rfl⟩
  have o12' : Only (fun x ↦ 66 ≤ x ∧ x < 83 ∨ 84 ≤ x ∧ x < 101) m0 m2 :=
    (o1.mono fun x h ↦ by omega).trans (o2.mono fun x h ↦ by omega)
  refine MemSpec.bind (addRun38_spec 7 102 0 m2
    ((o12' 143 (by omega) (by omega)).trans hX) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c3 m3 ⟨r3, o3, rfl⟩
  have o13 : Only (fun x ↦ 66 ≤ x ∧ x < 83 ∨ 84 ≤ x ∧ x < 101 ∨ 102 ≤ x ∧ x < 109) m0 m3 :=
    (o12'.mono fun x h ↦ by omega).trans (o3.mono fun x h ↦ Or.inr (by omega))
  refine MemSpec.mono (addRun38_spec 9 109 0 m3
    ((o13 142 (by omega) (by omega)).trans hW) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c4 m' ⟨r4, o4, rfl⟩
  have o14 : Only (fun x ↦ 66 ≤ x ∧ x < 83 ∨ 84 ≤ x ∧ x < 101 ∨ 102 ≤ x ∧ x < 118) m0 m' :=
    (o13.mono fun x h ↦ by omega).trans (o4.mono fun x h ↦ by omega)

  have r1' : ∀ i, i < 17 → Holds m' (66 + i) ((nsDictS38 n t g b).Cd + (0 + i)) := fun i hi ↦
    (o4 _ (by omega) (by omega)).trans ((o3 _ (by omega) (by omega)).trans
      ((o2 _ (by omega) (by omega)).trans (r1 i hi)))
  have r2' : ∀ i, i < 17 → Holds m' (84 + i) ((nsDictS38 n t g b).Cc + (0 + i)) := fun i hi ↦
    (o4 _ (by omega) (by omega)).trans ((o3 _ (by omega) (by omega)).trans (r2 i hi))
  have r3' : ∀ i, i < 7 → Holds m' (102 + i) ((nsDictS38 n t g b).X + (0 + i)) := fun i hi ↦
    (o4 _ (by omega) (by omega)).trans (r3 i hi)
  have keep : ∀ a, a = 64 ∨ a = 65 ∨ a = 83 ∨ a = 101 ∨ a = 118 →
      m' (BitVec.ofNat w a) = m0 (BitVec.ofNat w a) := by
    intro a ha
    apply o14 a (by omega)
    dsimp only
    omega
  refine ⟨fun i hi ↦ ?_, (o0.mono fun x h ↦ by unfold HeadWin38 at h; unfold FillWin38; omega).trans
    (o14.mono fun x h ↦ by unfold FillWin38; omega), by omega⟩
  show Holds m' (64 + i) _
  unfold nsOrVals38 orVals38
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · subst h0; exact (keep 64 (by omega)).trans f0
  · subst h1; exact (keep 65 (by omega)).trans f1
  · have := r1' (i - 2) (by omega)
    rwa [show 66 + (i - 2) = 64 + i by omega, show 0 + (i - 2) = i - 2 by omega] at this
  · subst h3; exact (keep 83 (by omega)).trans f19
  · have := r2' (i - 20) (by omega)
    rwa [show 84 + (i - 20) = 64 + i by omega, show 0 + (i - 20) = i - 20 by omega] at this
  · subst h5; exact (keep 101 (by omega)).trans f37
  · have := r3' (i - 38) (by omega)
    rwa [show 102 + (i - 38) = 64 + i by omega, show 0 + (i - 38) = i - 38 by omega] at this
  · have := r4 (i - 45) (by omega)
    rwa [show 109 + (i - 45) = 64 + i by omega, show 0 + (i - 45) = i - 45 by omega] at this
  · rw [show i = 54 by omega]; exact (keep 118 (by omega)).trans f54

end Fill

@[expose] public def trieDescOne38 (D s1 s2 : ℕ) : Stmt :=
  .seq (copyWordCell 64 D) (.seq (addRun38 (D + 1) s1 0 5) (addRun38 (D + 6) s2 0 17))

@[expose] public def trieDescFill38 : Stmt :=
  .seq (trieDescOne38 146 65 66) (trieDescOne38 169 83 84)

@[expose] public def dictInitU38 : Stmt :=
  .seq (storeConstCell 1 141) (.seq (storeWordDeref 141 102 0)
    (.seq (trieInitDyn38 146) (trieInitDyn38 169)))

section TrieDesc
variable {w : ℕ}

public theorem trieDesc_of38 {m : Mem w} {D b base C : ℕ} (h0 : Holds m D b)
    (h1 : ∀ i, i < 5 → Holds m (D + 1 + i) (base + (0 + i)))
    (h2 : ∀ i, i < 17 → Holds m (D + 6 + i) (C + (0 + i))) :
    Desc38 D 23 (trieVals38 b base C) m := by
  intro i hi
  match i, hi with
  | 0, _ => simpa [trieVals38] using h0
  | 1, _ => simpa [trieVals38] using h1 0 (by omega)
  | 2, _ => simpa [trieVals38, Nat.add_assoc] using h1 1 (by omega)
  | 3, _ => simpa [trieVals38, Nat.add_assoc] using h1 2 (by omega)
  | 4, _ => simpa [trieVals38, Nat.add_assoc] using h1 3 (by omega)
  | 5, _ => simpa [trieVals38, Nat.add_assoc] using h1 4 (by omega)
  | j + 6, hj =>
    have := h2 j (by omega)
    rw [show D + 6 + j = D + (j + 6) by omega, Nat.zero_add] at this
    exact this

public theorem trieDescOne38_spec {m : Mem w} {D s1 s2 b base C : ℕ} (h0 : Holds m 64 b)
    (h1 : Holds m s1 base) (h2 : Holds m s2 C) (l1 : s1 < D) (l2 : s2 < D) (l0 : 64 < D)
    (fit : D + 23 ≤ 2 ^ w) :
    MemSpec (trieDescOne38 D s1 s2) m fun c m' ↦ Desc38 D 23 (trieVals38 b base C) m' ∧
      Only (fun a ↦ D ≤ a ∧ a < D + 23) m m' ∧ c = 138 := by
  unfold trieDescOne38
  mstep copyWordCell_spec h0
  refine MemSpec.bind (addRun38_spec 5 (D + 1) 0 _ (by hread) (by omega) (by omega) (by omega)
    (by omega)) ?_
  rintro c1 m1 ⟨r1, o1, rfl⟩
  refine MemSpec.mono (addRun38_spec 17 (D + 6) 0 m1
    ((o1 s2 (by omega) (by omega)).trans (by hread)) (by omega) (by omega) (by omega)
    (by omega)) ?_
  rintro c2 m2 ⟨r2, o2, rfl⟩
  refine ⟨trieDesc_of38 ?_ (fun i hi ↦ (o2 _ (by omega) (by omega)).trans (r1 i hi)) r2, ?_,
    by omega⟩
  · exact (o2 _ (by omega) (by omega)).trans ((o1 _ (by omega) (by omega)).trans (by hread))
  · have o : Only (fun a ↦ D ≤ a ∧ a < D + 23) _ m2 :=
      (o1.mono fun x h ↦ by omega).trans (o2.mono fun x h ↦ by omega)
    intro i fi ni
    rw [o i fi ni]
    beta_reduce at ni
    exact cellUpdate_other _ _ fi (by omega) (by omega)

public theorem trieDescFill38_spec {n t g b : ℕ} {m : Mem w}
    (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m) (cells : 256 ≤ 2 ^ w) :
    MemSpec trieDescFill38 m fun c m' ↦
      Desc38 146 23 (trieVals38 b (nsDictS38 n t g b).Bd (nsDictS38 n t g b).Cd) m' ∧
      Desc38 169 23 (trieVals38 b (nsDictS38 n t g b).Bc (nsDictS38 n t g b).Cc) m' ∧
      Only (fun a ↦ 146 ≤ a ∧ a < 192) m m' ∧ c = 276 := by
  have v0 : Holds m 64 b := dO 0 (by omega)
  have v1 : Holds m 65 (nsDictS38 n t g b).Bd := dO 1 (by omega)
  have v2 : Holds m 66 (nsDictS38 n t g b).Cd := dO 2 (by omega)
  have v19 : Holds m 83 (nsDictS38 n t g b).Bc := dO 19 (by omega)
  have v20 : Holds m 84 (nsDictS38 n t g b).Cc := dO 20 (by omega)
  unfold trieDescFill38
  refine MemSpec.bind (trieDescOne38_spec v0 v1 v2 (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c1 m1 ⟨d1, o1, rfl⟩
  have rd : ∀ a, a < 146 → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a ha ↦ o1 a (by omega) (by omega)
  refine MemSpec.mono (trieDescOne38_spec ((rd 64 (by omega)).trans v0)
    ((rd 83 (by omega)).trans v19) ((rd 84 (by omega)).trans v20) (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro c2 m2 ⟨d2, o2, rfl⟩
  refine ⟨fun i hi ↦ (o2 _ (by omega) (by omega)).trans (d1 i hi), d2,
    (o1.mono fun x h ↦ by omega).trans (o2.mono fun x h ↦ by omega), rfl⟩

end TrieDesc

section Init
variable {n t g b : ℕ}

public theorem dictInitU38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {m : Mem (wordWidth 96 n)} (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m)
    (d1 : Desc38 146 23 (trieVals38 b (nsDictS38 n t g b).Bd (nsDictS38 n t g b).Cd) m)
    (d2 : Desc38 169 23 (trieVals38 b (nsDictS38 n t g b).Bc (nsDictS38 n t g b).Cc) m) :
    MemSpec dictInitU38 m fun c m' ↦ DictRep38 (nsDictS38 n t g b) m' PState.empty 1 1 ∧
      Only (fun a ↦ a = 141 ∨ (nsDictS38 n t g b).X ≤ a) m m' ∧ c ≤ 70 := by
  have lay := nsSOrLay38 (H := 0) hn ht hg hb (Nat.zero_le _)
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, -, -, -, p6⟩ := nsPow38 z
  have eX : (nsDictS38 n t g b).X = nsBase38 n t g + 2 * zz38 n + 9 * b + 24 := rfl
  have low : 9472 ≤ (nsDictS38 n t g b).X := by omega
  have cap1 : 1 ≤ (nsDictS38 n t g b).capD := Nat.one_le_pow _ _ (by omega)
  have cap2 : 1 ≤ (nsDictS38 n t g b).capC := Nat.one_le_pow _ _ (by omega)
  have cap3 : 1 < (nsDictS38 n t g b).capI := by simp only [nsDictS38]; omega
  have vX : Holds m 102 (nsDictS38 n t g b).X := dO 38 (by omega)
  unfold dictInitU38
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat (wordWidth 96 n) 1) (p := (nsDictS38 n t g b).X)
    (by hread) (by hread)
  refine MemSpec.bind (trieInitDyn38_spec (b := b) (D := 146)
    (fun i hi ↦ by simp only [Holds]; simp (disch := omega) only [cellUpdate_other]; exact d1 i hi)
    (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c3 m3 ⟨repD, lowD, keepD, d1', -, hc3⟩
  refine MemSpec.mono (trieInitDyn38_spec (b := b) (D := 169)
    (fun i hi ↦ by
      simp only [Holds]
      rw [lowD.read (by omega) (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact d2 i hi)
    (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c4 m4 ⟨repC, lowC, keepC, -, -, hc4⟩
  refine ⟨{ fresh := ?_, freshPos := Nat.one_pos, freshCap := cap3,
            ids := by simp [PState.empty],
            dict := repD.congr (lowC.read (by omega) (by omega) (by omega))
              fun a h1 h2 ↦ keepC.read (by omega) (by omega) (by omega)
            cache := repC, capD := cap1, capC := cap2, inv := by simp [PState.empty] }, ?_,
    by omega⟩
  · simp only [Holds]
    rw [lowC.read (by omega) (by omega) (by omega), lowD.read (by omega) (by omega) (by omega)]
    hread
  · intro i fi ni
    beta_reduce at ni
    rw [lowC.read fi (by omega) (by omega), lowD.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

end Init

@[expose] public def reqStore38 : Stmt :=
  .seq (storeConstCell 0 141) (.seq (storeConstCell 1 140) (.seq (storeWordDeref 141 109 4)
    (.seq (storeWordDeref 141 109 5) (.seq (storeWordDeref 141 109 6) (storeWordDeref 140 109 7)))))

@[expose] public def orUniformTail38 : Stmt :=
  .seq orDescFill38 (.seq trieDescFill38 (.seq dictInitU38 (.seq reqStore38
    (.seq (orRec38Dyn orD38) (.seq (derefWordCell 109 2 119) (.seq reqStore38
      (orRec38Dyn orD38)))))))

@[expose] public def orUniformDemo38 : Stmt := .seq nsParams38 orUniformTail38

@[expose] public def keyBitsP38 : Stmt :=
  .seq (storeConstCell 7 141) (wordOpCells .mul 123 141 124)

@[expose] public def orUniformDemoK38 : Stmt := .seq nsParams38 (.seq keyBitsP38 orUniformTail38)

section Demo
variable {w : ℕ}

public theorem reqStore38_spec {W : ℕ} {m : Mem w} (hW : Holds m 109 W) (lw : 142 ≤ W)
    (fw : W + 8 ≤ 2 ^ w) :
    MemSpec reqStore38 m fun c m' ↦ Holds m' (W + 4) 0 ∧ Holds m' (W + 5) 0 ∧
      Holds m' (W + 6) 0 ∧ Holds m' (W + 7) 1 ∧
      Only (fun a ↦ a = 140 ∨ a = 141 ∨ (W + 4 ≤ a ∧ a < W + 8)) m m' ∧ c = 34 := by
  unfold reqStore38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 0) (p := W) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w 0) (p := W) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w 0) (p := W) (by hread) (by hread)
  mlast storeWordDeref_spec (v := BitVec.ofNat w 1) (p := W) (by hread) (by hread)
  refine ⟨by hread, by hread, by hread, by hread, ?_, rfl⟩
  intro i fi ni
  beta_reduce at ni
  simp (disch := omega) only [cellUpdate_other]

end Demo

section DemoNs
variable {n t g b : ℕ}

private theorem fit38 (hn : 32 ≤ n) :
    2 * (n + 2) ≤ 2 ^ wordWidth 96 n ∧ 256 ≤ 2 ^ wordWidth 96 n := by
  obtain ⟨z, -, nz, -, -, e⟩ := zz38_facts hn
  obtain ⟨-, -, -, big, s256⟩ := seg38_facts n
  have : zz38 n ^ 2 ≤ zz38 n ^ 96 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 64 * zz38 n ≤ zz38 n * zz38 n := Nat.mul_le_mul_right _ z
  rw [pow_two] at *
  omega

public theorem orUniformTail38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {m : Mem (wordWidth 96 n)} (P : ParamOut38 n t g m)
    (hB : Holds m 123 b) :
    MemSpec orUniformTail38 m fun c m' ↦
      Holds m' 119 1 ∧ Holds m' (nsW38 n t g + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g b) m' orDynSt38 cD cC ∧
        NsBudget38 b 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 n t g b) m' ∧ c ≤ 8400 * b + 4893 := by
  have lay := nsSOrLay38 (H := 0) hn ht hg hb (Nat.zero_le _)
  have ok := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  obtain ⟨-, cells⟩ := fit38 hn
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, -, -, -, p6⟩ := nsPow38 z
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  have eX : (nsDictS38 n t g b).X = nsBase38 n t g + 2 * zz38 n + 9 * b + 24 := rfl
  have eS : nsS38 n t g = nsBase38 n t g + 2 * zz38 n + 15 := rfl
  have lowW : 9472 ≤ nsW38 n t g := by omega
  have topW : nsW38 n t g + 8 ≤ (nsDictS38 n t g b).X := by omega
  have own : ∀ a, Owned38 (nsDictS38 n t g b) a → (nsDictS38 n t g b).X ≤ a := fun a ho ↦ by
    unfold Owned38 at ho; omega
  unfold orUniformTail38

  refine MemSpec.bind (orDescFill38_spec P hB cells) ?_
  rintro c1 m1 ⟨dO1, -, rfl⟩

  refine MemSpec.bind (trieDescFill38_spec dO1 cells) ?_
  rintro c2 m2 ⟨d1, d2, oT, rfl⟩
  have dO2 : Desc38 orD38 55 (nsOrVals38 n t g b) m2 := fun i hi ↦
    (oT (orD38 + i) (by unfold orD38; omega) (by unfold orD38; omega)).trans (dO1 i hi)

  refine MemSpec.bind (dictInitU38_spec hn ht hg hb dO2 d1 d2) ?_
  rintro c3 m3 ⟨R3, oI, hc3⟩
  have dO3 : Desc38 orD38 55 (nsOrVals38 n t g b) m3 := fun i hi ↦
    (oI (orD38 + i) (by unfold orD38; omega) (by unfold orD38; omega)).trans (dO2 i hi)
  have hW3 : Holds m3 109 (nsW38 n t g) := dO3 45 (by omega)

  refine MemSpec.bind (reqStore38_spec hW3 (by omega) (by omega)) ?_
  rintro c4 m4 ⟨i4, i5, i6, i7, oR, rfl⟩
  have R4 : DictRep38 (nsDictS38 n t g b) m4 PState.empty 1 1 :=
    R3.congr ok fun a fa ho ↦ oR a fa (by have := own a ho; omega)
  have dO4 : Desc38 orD38 55 (nsOrVals38 n t g b) m4 := fun i hi ↦
    (oR (orD38 + i) (by unfold orD38; omega) (by unfold orD38; omega)).trans (dO3 i hi)

  refine MemSpec.bind (nsOrRec38Dyn_spec (P := [orDynCall38]) (Q := 0) (H := 0) (h := 0)
    (k := 0) (u := 0) (v := 1) hn ht hg hb (Nat.zero_le _) R4 (PState.empty_good _)
    (nsBudget38_init b) (by simp) (.leaf0 0) (.leaf1 0)
    (by rw [orDyn38_miss.2]; dsimp only; omega) i4 i5 i6 i7 dO4) ?_
  rintro c5 m5 ⟨cD1, cC1, out1, R5, bud5, O5, dO5, hc5⟩
  rw [orDyn38_miss.2] at out1 R5 bud5 hc5
  dsimp only at out1 R5 bud5 hc5
  have hW5 : Holds m5 109 (nsW38 n t g) := dO5 45 (by omega)

  mstep derefWordCell_spec (p := nsW38 n t g) (v := BitVec.ofNat _ 1) hW5 out1

  refine MemSpec.bind (reqStore38_spec (by hread) (by omega) (by omega)) ?_
  rintro c7 m7 ⟨j4, j5, j6, j7, oR7, rfl⟩
  have R7 : DictRep38 (nsDictS38 n t g b) m7 orDynSt38 cD1 cC1 := R5.congr ok fun a fa ho ↦ by
    have := own a ho
    rw [oR7 a fa (by omega), cellUpdate_other _ _ fa (by omega) (by omega)]
  have dO7 : Desc38 orD38 55 (nsOrVals38 n t g b) m7 := fun i hi ↦ by
    have := dO5 i hi
    simp only [Holds, orD38] at this ⊢
    rw [oR7 (64 + i) (by omega) (by omega), cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact this
  have s7 : Holds m7 119 1 := by
    simp only [Holds]
    rw [oR7 119 (by omega) (by omega), cellUpdate_same]

  refine MemSpec.mono (nsOrRec38Dyn_spec (P := [orDynCall38]) (Q := 0 + 3 * 1) (H := 0) (h := 0)
    (k := 0) (u := 0) (v := 1) hn ht hg hb (Nat.zero_le _) R7 orDynSt38_good bud5 (by simp)
    (.leaf0 0) (.leaf1 0) (by rw [orDyn38_hit.2]; dsimp only; omega) j4 j5 j6 j7 dO7) ?_
  rintro c8 m' ⟨cD2, cC2, out2, R8, bud8, O8, dO8, hc8⟩
  rw [orDyn38_hit.2] at out2 R8 bud8 hc8
  dsimp only at out2 R8 bud8 hc8
  refine ⟨(O8 _ (by omega) fun h ↦ by unfold InNs38 at h; omega).trans s7, out2,
    ⟨cD2, cC2, R8, bud8⟩, dO8, ?_⟩
  omega

public theorem orUniformDemo38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n) (hT : Holds m 121 t)
    (hG : Holds m 122 g) (hB : Holds m 123 b) :
    MemSpec orUniformDemo38 m fun c m' ↦
      Holds m' 119 1 ∧ Holds m' (nsW38 n t g + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g b) m' orDynSt38 cD cC ∧
        NsBudget38 b 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 n t g b) m' ∧
      c ≤ 24 * Nat.clog 2 (n + 2) + 8400 * b + 5029 := by
  obtain ⟨fit, cells⟩ := fit38 hn
  unfold orUniformDemo38
  refine MemSpec.bind (nsParams38_spec hN hT hG fit cells) ?_
  rintro c1 m1 ⟨P, o1, k1⟩
  refine MemSpec.mono (orUniformTail38_spec hn ht hg hb P
    ((o1 123 (by omega) (by unfold PWin38; omega)).trans hB)) ?_
  rintro c2 m' ⟨a1, a2, a3, a4, k2⟩
  exact ⟨a1, a2, a3, a4, by omega⟩

public theorem nsBits38_keyBits (hn : 32 ≤ n) : NsBits38 n (keyBits38 n) := by
  obtain ⟨-, -, -, -, hw, -⟩ := zz38_facts hn
  have := ell38 hn
  refine ⟨le_rfl, ?_⟩
  rw [hw]
  unfold keyBits38
  omega

public theorem orUniformDemoK38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n) (hT : Holds m 121 t) (hG : Holds m 122 g) :
    MemSpec orUniformDemoK38 m fun c m' ↦
      Holds m' 119 1 ∧ Holds m' (nsW38 n t g + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g (keyBits38 n)) m' orDynSt38 cD cC ∧
        NsBudget38 (keyBits38 n) 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 n t g (keyBits38 n)) m' ∧
      c ≤ 24 * Nat.clog 2 (n + 2) + 8400 * keyBits38 n + 5039 := by
  obtain ⟨fit, cells⟩ := fit38 hn
  unfold orUniformDemoK38
  refine MemSpec.bind (nsParams38_spec hN hT hG fit cells) ?_
  rintro c1 m1 ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, -, k1⟩
  refine MemSpec.bind (Q₁ := fun c m2 ↦ ParamOut38 n t g m2 ∧ Holds m2 123 (keyBits38 n) ∧
    c = 10) ?_ ?_
  · unfold keyBitsP38
    mstep storeConstCell_spec
    mlast mul38 (a := 7) (b := Nat.clog 2 (n + 2)) (v := keyBits38 n) (by hread) (by hread) rfl
    exact ⟨⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread⟩, by hread, rfl⟩
  rintro c2 m2 ⟨P, hB, rfl⟩
  refine MemSpec.mono (orUniformTail38_spec hn ht hg (nsBits38_keyBits hn) P hB) ?_
  rintro c3 m' ⟨a1, a2, a3, a4, k3⟩
  exact ⟨a1, a2, a3, a4, by omega⟩

end DemoNs

public theorem nsParams38_realFree : nsParams38.RealFree = true := rfl
public theorem orDescFill38_realFree : orDescFill38.RealFree = true := rfl
public theorem trieDescFill38_realFree : trieDescFill38.RealFree = true := rfl
public theorem reqStore38_realFree : reqStore38.RealFree = true := rfl
public theorem keyBitsP38_realFree : keyBitsP38.RealFree = true := rfl

public theorem dictInitU38_realFree : dictInitU38.RealFree = true := by
  simp only [dictInitU38, Stmt.RealFree, trieInitDyn38_realFree, Bool.and_true]
  rfl

public theorem orUniformTail38_realFree : orUniformTail38.RealFree = true := by
  simp only [orUniformTail38, Stmt.RealFree, orRec38Dyn_realFree, orDescFill38_realFree,
    trieDescFill38_realFree, dictInitU38_realFree, reqStore38_realFree, Bool.and_true,
    Bool.true_and]
  rfl

public theorem orUniformDemo38_realFree : orUniformDemo38.RealFree = true := by
  simp only [orUniformDemo38, Stmt.RealFree, nsParams38_realFree, orUniformTail38_realFree,
    Bool.and_true]

public theorem orUniformDemoK38_realFree : orUniformDemoK38.RealFree = true := by
  simp only [orUniformDemoK38, Stmt.RealFree, nsParams38_realFree, keyBitsP38_realFree,
    orUniformTail38_realFree, Bool.and_true]

section Safe
variable {w : ℕ} {n t g b : ℕ}

public theorem nsParams38_safe (U : Catalogue w) {m : Mem w} (hN : Holds m 120 n)
    (hT : Holds m 121 t) (hG : Holds m 122 g) (fit : 2 * (n + 2) ≤ 2 ^ w)
    (cells : 256 ≤ 2 ^ w) : SafeAtG U nsParams38 m :=
  SafeAtG.of_realFree_memSpec nsParams38_realFree (nsParams38_spec hN hT hG fit cells)

public theorem orDescFill38_safe (U : Catalogue w) {m : Mem w} (P : ParamOut38 n t g m)
    (hb : Holds m 123 b) (cells : 256 ≤ 2 ^ w) : SafeAtG U orDescFill38 m :=
  SafeAtG.of_realFree_memSpec orDescFill38_realFree (orDescFill38_spec (b := b) P hb cells)

public theorem trieDescFill38_safe (U : Catalogue w) {m : Mem w}
    (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m) (cells : 256 ≤ 2 ^ w) :
    SafeAtG U trieDescFill38 m :=
  SafeAtG.of_realFree_memSpec trieDescFill38_realFree (trieDescFill38_spec dO cells)

public theorem dictInitU38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {m : Mem (wordWidth 96 n)}
    (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m)
    (d1 : Desc38 146 23 (trieVals38 b (nsDictS38 n t g b).Bd (nsDictS38 n t g b).Cd) m)
    (d2 : Desc38 169 23 (trieVals38 b (nsDictS38 n t g b).Bc (nsDictS38 n t g b).Cc) m) :
    SafeAtG U dictInitU38 m :=
  SafeAtG.of_realFree_memSpec dictInitU38_realFree (dictInitU38_spec hn ht hg hb dO d1 d2)

public theorem orUniformDemo38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n)
    (hT : Holds m 121 t) (hG : Holds m 122 g) (hB : Holds m 123 b) :
    SafeAtG U orUniformDemo38 m :=
  SafeAtG.of_realFree_memSpec orUniformDemo38_realFree
    (orUniformDemo38_spec hn ht hg hb hN hT hG hB)

public theorem orUniformDemoK38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n)
    (hT : Holds m 121 t) (hG : Holds m 122 g) : SafeAtG U orUniformDemoK38 m :=
  SafeAtG.of_realFree_memSpec orUniformDemoK38_realFree
    (orUniformDemoK38_spec hn ht hg hN hT hG)

end Safe

#print axioms eval_add38
#print axioms eval_mul38
#print axioms add38
#print axioms mul38
#print axioms lt38
#print axioms clogLoop38_spec
#print axioms powers38_spec
#print axioms base38P_spec
#print axioms nsBase38_eq
#print axioms nsParams38_spec
#print axioms addRun38_spec
#print axioms descHead38_spec
#print axioms orDescFill38_spec
#print axioms trieDesc_of38
#print axioms trieDescOne38_spec
#print axioms trieDescFill38_spec
#print axioms dictInitU38_spec
#print axioms reqStore38_spec
#print axioms orUniformTail38_spec
#print axioms orUniformDemo38_spec
#print axioms nsBits38_keyBits
#print axioms orUniformDemoK38_spec
#print axioms nsParams38_realFree
#print axioms orDescFill38_realFree
#print axioms trieDescFill38_realFree
#print axioms reqStore38_realFree
#print axioms keyBitsP38_realFree
#print axioms dictInitU38_realFree
#print axioms orUniformTail38_realFree
#print axioms orUniformDemo38_realFree
#print axioms orUniformDemoK38_realFree
#print axioms nsParams38_safe
#print axioms orDescFill38_safe
#print axioms trieDescFill38_safe
#print axioms dictInitU38_safe
#print axioms orUniformDemo38_safe
#print axioms orUniformDemoK38_safe

end BeyondImp038DescSetup
