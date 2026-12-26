module

public import BeyondImp038CallSetupAudit
public import BeyondImp037StageAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038NsInit
open Finset BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038Dyn BeyondImp038DynOr BeyondImp038DescSetup
  BeyondImp038CallSetup BeyondImp038DenseCallSpec BeyondImp036Loop BeyondImp036Partition
  BeyondImp036Driver BeyondImp035Spec BeyondImp037Driver BeyondImp037Stage

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel, Nat.add_zero])

@[expose] public def zeroBody38 : Stmt :=
  .seq (storeWordDeref 146 147 0) (.seq (addConstCell 147 147 1) (subConstCell 148 148 1))

@[expose] public def zeroV38 : Stmt :=
  .seq (storeConstCell 0 146) (.seq (copyWordCell 130 147) (.seq (copyWordCell 125 148)
    (whileCell 148 zeroBody38)))

@[expose] public def dictInitC38 : Stmt :=
  .seq (storeConstCell 1 141) (.seq (storeWordDeref 141 102 0)
    (.seq (trieInitDyn38 704) (trieInitDyn38 727)))

@[expose] public def nsInitOne38 : Stmt :=
  .seq nsParams38 (.seq keyBitsP38 (.seq orDescFill38 (.seq trieDescFillC38
    (.seq dictInitC38 zeroV38))))

@[expose] public def gBody38 : Stmt :=
  .seq (copyWordCell 122 181) (.seq flag36 (.seq (iteCell 69 nsInitOne38 skipStmt)
    (.seq (addConstCell 122 122 1) (wordOpCells .lt 151 122 206))))

@[expose] public def gLoop38 : Stmt :=
  .seq (storeConstCell 0 122) (.seq (wordOpCells .lt 151 122 206) (whileCell 151 gBody38))

@[expose] public def tBody38 : Stmt :=
  .seq gLoop38 (.seq (addConstCell 121 121 1) (wordOpCells .lt 150 121 152))

@[expose] public def nsInitAll38 : Stmt :=
  .seq (copyWordCell 193 120) (.seq (storeConstCell 36 152) (.seq (storeConstCell 0 121)
    (.seq (wordOpCells .lt 150 121 152) (whileCell 150 tBody38))))

section Defs
variable {n : ℕ}

@[expose] public def OneW38 (n t g a : ℕ) : Prop :=
  (64 ≤ a ∧ a < 120) ∨ (123 ≤ a ∧ a < 149) ∨ (704 ≤ a ∧ a < 750) ∨ InNs38 n t g a

@[expose] public def BodyW38 (n t g a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 120) ∨ (122 ≤ a ∧ a < 149) ∨ a = 151 ∨ a = 181 ∨ (704 ≤ a ∧ a < 750) ∨
    InNs38 n t g a

@[expose] public def GW38 (n t a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 120) ∨ (122 ≤ a ∧ a < 149) ∨ a = 151 ∨ a = 181 ∨ (704 ≤ a ∧ a < 750) ∨
    ∃ g, g < zz38 n ∧ InNs38 n t g a

@[expose] public def NsInitW38 (n a : ℕ) : Prop :=
  a < 192 ∨ (704 ≤ a ∧ a < 750) ∨ ∃ t g, t < 36 ∧ g < zz38 n ∧ InNs38 n t g a

@[expose] public def nsOneCost38 (n : ℕ) : ℕ := 24 * Nat.clog 2 (n + 2) + 23 * zz38 n + 890

@[expose] public def gCost38 (n : ℕ) (L : StaticData74 n) (D x : ℕ) : ℕ :=
  if h : x < L.G then (if DenseGrp L D ⟨x, h⟩ then 106 + nsOneCost38 n else 106) else 0

@[expose] public def nsInitCost38 (n : ℕ) (L : StaticData74 n) (D : ℕ) : ℕ :=
  36 * (106 * L.G + nsOneCost38 n * (denseGroups L D).card + 30) + 20

end Defs

section Help
variable {w : ℕ}

theorem holds_ne_zero38 {m : Mem w} {a x : ℕ} {v : BitVec w} (h : Holds m a x)
    (hv : m (BitVec.ofNat w a) = some (.word v)) (hz : v ≠ 0) (hx : x < 2 ^ w) : x ≠ 0 := by
  intro e
  subst e
  rw [h] at hv
  simp only [Option.some.injEq, Value.word.injEq] at hv
  exact hz (by rw [← hv]; rfl)

theorem holds_eq_zero38 {m : Mem w} {a x : ℕ} (h : Holds m a x)
    (hv : m (BitVec.ofNat w a) = some (.word 0)) (hx : x < 2 ^ w) : x = 0 := by
  rw [h] at hv
  simp only [Option.some.injEq, Value.word.injEq] at hv
  have := congrArg BitVec.toNat hv
  simpa [Nat.mod_eq_of_lt hx] using this

theorem only_of_sk38 {c lo hi : ℕ} {m m' : Mem w} (s : Same 0 c m m')
    (k : Keeps (c + 1) lo hi m m') : Only (fun a ↦ a = c ∨ (lo ≤ a ∧ a < hi)) m m' := by
  intro i fi ni
  by_cases h : i < c
  · exact s i fi (Nat.zero_le _) h
  · exact k i fi (by omega) (by omega)

end Help

section Width
variable {n : ℕ}

theorem width38 (n : ℕ) : 65536 ≤ 2 ^ wordWidth 96 n ∧ 2 * (n + 2) ≤ 2 ^ wordWidth 96 n ∧
    2 ^ 88 ≤ seg n ∧ 256 * seg n ≤ 2 ^ wordWidth 96 n := by
  have f := segments_fit n
  have l := low_le_seg n
  have s := seg_big38 n
  refine ⟨by omega, by omega, s, f⟩

theorem nsInitW38_bound (hn : 32 ≤ n) {a : ℕ} (h : NsInitW38 n a) :
    a < 192 ∨ (704 ≤ a ∧ a < 750) ∨ (37 * seg n ≤ a ∧ a < 38 * seg n) := by
  rcases h with h | h | ⟨t, g, ht, hg, hin⟩
  · omega
  · omega
  · obtain ⟨lo, hi, -⟩ := inNs38_arena hn ht hg hin
    obtain ⟨e37, e38, -⟩ := seg38_facts n
    rw [e37] at lo; rw [e38] at hi
    right; right; omega

theorem static_nsInit38 (hn : 32 ≤ n) {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (F : FrameOn W m m')
    (hW : ∀ a, W a → NsInitW38 n a) : Static74 m' ctx L := by
  have big := (width38 n).2.2.1
  refine pc_static st F fun a ha ↦ ?_
  have h := hW a ha
  have hb := nsInitW38_bound hn h
  omega

theorem nsPhys38_keep (hn : 32 ≤ n) {t' g' : ℕ} (ht' : t' < 36) (hg' : g' < zz38 n)
    {s : NsGhost38} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : NsPhys38 n t' g' s m)
    (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 750 ∨ ∃ t g, g < zz38 n ∧ (t ≠ t' ∨ g ≠ g') ∧ InNs38 n t g a) :
    NsPhys38 n t' g' s m' := by
  refine nsPhys38_frame hn ht' hg' h F fun a ha hw ↦ ?_
  have lo := (inNs38_arena hn ht' hg' ha).1
  obtain ⟨e37, -⟩ := seg38_facts n
  have big := (width38 n).2.2.1
  rcases hW a hw with h | ⟨t, g, hg, ne, hin⟩
  · omega
  · obtain ⟨e1, e2⟩ := inNs38_unique hg hg' hin ha
    omega

end Width

section One
variable {w : ℕ}

public theorem zeroV38_spec {B Z : ℕ} {m : Mem w} (hB : Holds m 130 B) (hZ : Holds m 125 Z)
    (lo : 149 ≤ B) (fit : B + Z < 2 ^ w) :
    MemSpec zeroV38 m fun c m' ↦ (∀ r < Z, Holds m' (B + r) 0) ∧
      Only (fun a ↦ (146 ≤ a ∧ a < 149) ∨ (B ≤ a ∧ a < B + Z)) m m' ∧ c ≤ 23 * Z + 14 := by
  unfold zeroV38
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by hread)
  mstep copyWordCell_spec (by hread)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun i m' ↦ Holds m' 146 0 ∧ Holds m' 147 (B + i) ∧ Holds m' 148 (Z - i) ∧ i ≤ Z ∧
      (∀ r < i, Holds m' (B + r) 0) ∧
      Only (fun a ↦ (146 ≤ a ∧ a < 149) ∨ (B ≤ a ∧ a < B + Z)) m m')
    (fun i ↦ Z - i) (fun i ↦ 23 * (Z - i)) (by omega) (fun i m' h ↦ ⟨_, h.2.2.1⟩) ?_ (g := 0)
    ?_) ?_
  · rintro i m' v ⟨h146, h147, h148, hi, hr, ho⟩ hv hz
    have hiZ : i < Z := by
      have := holds_ne_zero38 h148 hv hz (by omega)
      omega
    unfold zeroBody38
    mstep storeWordDeref_spec (p := B + i) h146 h147
    mstep addConstCell_spec (a := B + i) (by hread)
    mlast subConstCell_spec (a := Z - i) (by hread)
    have e : Z - i - 1 = Z - (i + 1) := by omega
    rw [e]
    refine ⟨i + 1, ⟨by hread, by hread, by hread, by omega, fun r hr' ↦ ?_, ?_⟩, by omega,
      by omega⟩
    · by_cases hri : r < i
      · have := hr r hri
        simp only [Holds] at this ⊢
        simp (disch := omega) only [cellUpdate_other]
        exact this
      · rw [show r = i by omega]
        hread
    · exact ((ho.upd (Or.inr ⟨by omega, by omega⟩) (by omega)).upd (by omega) (by omega)).upd
        (by omega) (by omega)
  · refine ⟨by hread, by hread, by hread, by omega, fun r hr ↦ absurd hr (by omega), ?_⟩
    intro i fi ni
    simp (disch := omega) only [cellUpdate_other]
  · rintro c m' ⟨i, ⟨-, -, h148, hi, hr, ho⟩, h0, hc⟩
    have := holds_eq_zero38 h148 h0 (by omega)
    have hiZ : i = Z := by omega
    subst hiZ
    exact ⟨hr, ho, by omega⟩

public theorem keyBitsP38_spec {l : ℕ} {m : Mem w} (h : Holds m 124 l) (cells : 256 ≤ 2 ^ w) :
    MemSpec keyBitsP38 m fun c m' ↦ Holds m' 123 (7 * l) ∧
      Only (fun a ↦ a = 123 ∨ a = 141) m m' ∧ c = 10 := by
  unfold keyBitsP38
  mstep storeConstCell_spec
  mlast mul38 (a := 7) (b := l) (v := 7 * l) (by hread) (by hread) rfl
  refine ⟨by hread, ?_, rfl⟩
  intro i fi ni
  simp (disch := omega) only [cellUpdate_other]

theorem paramOut38_frame {n t g : ℕ} {m m' : Mem w} {P : ℕ → Prop} (h : ParamOut38 n t g m)
    (o : Only P m m') (off : ∀ a, 124 ≤ a → a < 131 → ¬ P a) (cells : 256 ≤ 2 ^ w) :
    ParamOut38 n t g m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(o _ (by omega) (off _ (by omega) (by omega))).trans h1,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h2,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h3,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h4,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h5,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h6,
    (o _ (by omega) (off _ (by omega) (by omega))).trans h7⟩

end One

section OneNs
variable {n t g b : ℕ}

theorem dictInit_inNs38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {a : ℕ} (h : a = (nsDictS38 n t g b).X ∨ a = (nsDictS38 n t g b).Cd + 7 ∨
      a = (nsDictS38 n t g b).Cc + 7 ∨
      ((nsDictS38 n t g b).Bd ≤ a ∧ a < (nsDictS38 n t g b).Bd + 4) ∨
      ((nsDictS38 n t g b).Bc ≤ a ∧ a < (nsDictS38 n t g b).Bc + 4)) : InNs38 n t g a := by
  refine nsSOwned38_inNs hn ht hg hb.2 ?_
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, -⟩ := nsNum38 hn ht hg hb.2
  simp only [OwnedNs38, nsDictS38, e1, e2] at h ⊢
  omega

public theorem dictInitC38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {m : Mem (wordWidth 96 n)} (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m)
    (d1 : Desc38 704 23 (trieVals38 b (nsDictS38 n t g b).Bd (nsDictS38 n t g b).Cd) m)
    (d2 : Desc38 727 23 (trieVals38 b (nsDictS38 n t g b).Bc (nsDictS38 n t g b).Cc) m) :
    MemSpec dictInitC38 m fun c m' ↦ DictRep38 (nsDictS38 n t g b) m' PState.empty 1 1 ∧
      Only (fun a ↦ a = 141 ∨ InNs38 n t g a) m m' ∧ c ≤ 70 := by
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
  have inX := dictInit_inNs38 hn ht hg hb (Or.inl rfl)
  unfold dictInitC38
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat (wordWidth 96 n) 1) (p := (nsDictS38 n t g b).X)
    (by hread) (by hread)
  refine MemSpec.bind (trieInitDyn38_spec (b := b) (D := 704)
    (fun i hi ↦ by simp only [Holds]; simp (disch := omega) only [cellUpdate_other]; exact d1 i hi)
    (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c3 m3 ⟨repD, lowD, keepD, -, -, hc3⟩
  refine MemSpec.mono (trieInitDyn38_spec (b := b) (D := 727)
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
  · have oD := only_of_sk38 lowD keepD
    have oC := only_of_sk38 lowC keepC
    have o0 : Only (fun a ↦ a = 141 ∨ InNs38 n t g a) m
        (cellUpdate (cellUpdate m 141 (.word (BitVec.ofNat _ 1))) (nsDictS38 n t g b).X
          (.word (BitVec.ofNat _ 1))) := by
      intro i fi ni
      have : i ≠ (nsDictS38 n t g b).X := fun e ↦ ni (Or.inr (e ▸ inX))
      simp (disch := omega) only [cellUpdate_other]
    refine o0.trans ((oD.mono fun a h ↦ Or.inr (dictInit_inNs38 hn ht hg hb ?_)).trans
      (oC.mono fun a h ↦ Or.inr (dictInit_inNs38 hn ht hg hb ?_)))
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end OneNs

section OneSpec
variable {n t g : ℕ}

public theorem nsInitOne38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n) (hT : Holds m 121 t) (hG : Holds m 122 g) :
    MemSpec nsInitOne38 m fun c m' ↦ NsPhys38 n t g (CacheFamily38.init t g) m' ∧
      Only (OneW38 n t g) m m' ∧ c ≤ nsOneCost38 n := by
  obtain ⟨c64, fit, big, -⟩ := width38 n
  have hb := (nsHyp38_sat hn).1
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  obtain ⟨-, -, -, -, a5, -, -, -, es, top⟩ := nsNum38 hn ht hg hb.2
  obtain ⟨z, -⟩ := zz38_facts hn
  have zs : zz38 n ≤ zz38 n ^ 16 := Nat.le_self_pow (by norm_num) _
  have z3 : zz38 n ≤ zz38 n ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold nsInitOne38
  refine MemSpec.bind (nsParams38_spec hN hT hG fit (by omega)) ?_
  rintro c1 m1 ⟨P1, o1, k1⟩
  refine MemSpec.bind (keyBitsP38_spec P1.1 (by omega)) ?_
  rintro c2 m2 ⟨hb2, o2, rfl⟩
  have P2 := paramOut38_frame P1 o2 (fun a h1 h2 ↦ by omega) (by omega)
  refine MemSpec.bind (orDescFill38_spec (b := keyBits38 n) P2 hb2 (by omega)) ?_
  rintro c3 m3 ⟨dO, o3, rfl⟩
  have P3 := paramOut38_frame P2 o3 (fun a h1 h2 ↦ by unfold FillWin38; omega) (by omega)
  refine MemSpec.bind (trieDescFillC38_spec dO (by omega)) ?_
  rintro c4 m4 ⟨d1, d2, o4, rfl⟩
  have P4 := paramOut38_frame P3 o4 (fun a h1 h2 ↦ by omega) (by omega)
  have eo : orD38 = 64 := rfl
  have dO4 : Desc38 orD38 55 (nsOrVals38 n t g (keyBits38 n)) m4 := fun i hi ↦
    (o4 _ (by omega) (by omega)).trans (dO i hi)
  refine MemSpec.bind (dictInitC38_spec hn ht hg hb dO4 d1 d2) ?_
  rintro c5 m5 ⟨rep, o5, k5⟩
  have P5 : Holds m5 130 (nsBase38 n t g) ∧ Holds m5 125 (zz38 n) := by
    refine ⟨(o5 _ (by omega) ?_).trans P4.2.2.2.2.2.2, (o5 _ (by omega) ?_).trans P4.2.1⟩ <;>
      · rintro (h | h)
        · omega
        · unfold InNs38 at h; omega
  refine MemSpec.mono (zeroV38_spec P5.1 P5.2 (by omega) (by omega)) ?_
  rintro c6 m6 ⟨zr, o6, k6⟩
  refine ⟨⟨dictRep38_congrNs (nsDictS38_ok hn ht hg hb) rep fun a fa ho ↦ o6 a fa ?_, ?_⟩,
    ?_, ?_⟩
  · have h0 := nsSHead38 hn hb.2
    obtain ⟨-, -, -, -, -, e1, e2, -⟩ := nsNum38 hn ht hg hb.2
    simp only [OwnedNs38, nsDictS38, e1, e2] at ho
    omega
  · intro r hr
    exact zr r hr
  · refine (((((o1.mono fun a h ↦ ?_).trans (o2.mono fun a h ↦ ?_)).trans
      (o3.mono fun a h ↦ ?_)).trans (o4.mono fun a h ↦ ?_)).trans (o5.mono fun a h ↦ ?_)).trans
      (o6.mono fun a h ↦ ?_)
    · unfold PWin38 at h; unfold OneW38; omega
    · unfold OneW38; omega
    · unfold FillWin38 at h; unfold OneW38; omega
    · unfold OneW38; omega
    · unfold OneW38; rcases h with h | h
      · omega
      · exact Or.inr (Or.inr (Or.inr h))
    · unfold OneW38; rcases h with h | h
      · omega
      · right; right; right; unfold InNs38; omega
  · have := ell38 hn
    unfold nsOneCost38
    omega

end OneSpec

section Loops
variable {n : ℕ}

theorem low_not_inNs38 (hn : 32 ≤ n) {t g a : ℕ} (ht : t < 36) (hg : g < zz38 n) (ha : a < 750) :
    ¬ InNs38 n t g a := fun h ↦ by
  have := (inNs38_arena hn ht hg h).1
  obtain ⟨e37, -⟩ := seg38_facts n
  have := (width38 n).2.2.1
  omega

public theorem gSum38_eq (L : StaticData74 n) (D : ℕ) :
    ∑ x ∈ range L.G, gCost38 n L D x = 106 * L.G + nsOneCost38 n * (denseGroups L D).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun x ↦ gCost38 n L D x)]
  have h : ∀ x : Fin L.G, gCost38 n L D x = 106 + (if DenseGrp L D x then nsOneCost38 n else 0) := by
    intro x
    unfold gCost38
    simp only [x.isLt, ↓reduceDIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ ↦ h x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul]
  unfold denseGroups
  ring

public theorem gBody38_spec {ctx : Section74Context n} {L : StaticData74 n} (hn : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) {t g : ℕ} (ht : t < 36) (hgG : g < L.G) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (hN : Holds m 120 n) (hT : Holds m 121 t) (hG : Holds m 122 g) :
    MemSpec gBody38 m fun c m' ↦ Holds m' 122 (g + 1) ∧
      Holds m' 151 (if g + 1 < L.G then 1 else 0) ∧ Only (BodyW38 n t g) m m' ∧
      (DenseGrp L ctx.Δ ⟨g, hgG⟩ → NsPhys38 n t g (CacheFamily38.init t g) m') ∧
      c + 4 ≤ gCost38 n L ctx.Δ g := by
  obtain ⟨c64, fit, big, -⟩ := width38 n
  have hGn : L.G ≤ n := st.sizes.2.2
  obtain ⟨z, -, hnz, -⟩ := zz38_facts hn
  have hgz : g < zz38 n := by omega
  have d206 : Holds m 206 L.G := st.dirs.groups
  have nI : ∀ a, a < 750 → ¬ InNs38 n t g a := fun a ha ↦ low_not_inNs38 hn ht hgz ha
  unfold gBody38
  mstep copyWordCell_spec hG
  have F1 : FrameOn (fun a ↦ a = 181) m (cellUpdate m 181 (.word (BitVec.ofNat _ g))) := by
    intro i fi ni; simp (disch := omega) only [cellUpdate_other]
  have st1 := static_nsInit38 hn st F1 (fun a h ↦ Or.inl (by omega))
  refine MemSpec.bind (flag36_spec (g := ⟨g, hgG⟩) st1 hΔ (by hread)) ?_
  rintro c2 m2 ⟨h69, F2, k2⟩
  have r2 : ∀ a v, a < 2 ^ wordWidth 96 n → a ≠ 181 → ¬ (40 ≤ a ∧ a < 70) → Holds m a v →
      Holds m2 a v := fun a v fa n1 n2 h ↦ holds_frame F2 (by hread) fa n2
  refine MemSpec.bind (Q₁ := fun c3 m3 ↦ Only (OneW38 n t g) m2 m3 ∧
      (DenseGrp L ctx.Δ ⟨g, hgG⟩ → NsPhys38 n t g (CacheFamily38.init t g) m3) ∧
      c3 ≤ (if DenseGrp L ctx.Δ ⟨g, hgG⟩ then 4 + nsOneCost38 n else 4)) ?_ ?_
  · by_cases hd : DenseGrp L ctx.Δ ⟨g, hgG⟩
    · have hle : ¬ L.groupSize ⟨g, hgG⟩ * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hd; omega
      simp only [hle, ↓reduceIte] at h69
      refine MemSpec.iteCell_zero (by rw [h69]; rfl) ?_
      refine MemSpec.mono (nsInitOne38_spec hn ht hgz (r2 _ _ (by omega) (by omega) (by omega) hN)
        (r2 _ _ (by omega) (by omega) (by omega) hT) (r2 _ _ (by omega) (by omega) (by omega) hG))
        ?_
      rintro c3 m3 ⟨ph, o, k⟩
      exact ⟨o, fun _ ↦ ph, by simp only [hd, ↓reduceIte]; omega⟩
    · have hle : L.groupSize ⟨g, hgG⟩ * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hd; omega
      simp only [hle, ↓reduceIte] at h69
      refine MemSpec.iteCell_nonzero h69 (ofNat_word_ne_zero (by omega) (by omega)) ?_
      refine MemSpec.mono (skipStmt_spec m2) ?_
      rintro c3 m3 ⟨rfl, rfl⟩
      exact ⟨Only.refl _ _, fun h ↦ absurd h hd, by simp only [hd, ↓reduceIte]; omega⟩
  rintro c3 m3 ⟨o3, ph3, k3⟩
  have r3 : ∀ a v, a < 2 ^ wordWidth 96 n → a ≠ 181 → ¬ (40 ≤ a ∧ a < 70) → ¬ OneW38 n t g a →
      Holds m a v → Holds m3 a v := fun a v fa n1 n2 n3 h ↦
    (o3 a fa n3).trans (r2 a v fa n1 n2 h)
  have nW : ∀ a, (a = 122 ∨ a = 206) → ¬ OneW38 n t g a := fun a ha h ↦ by
    unfold OneW38 at h
    rcases h with h | h | h | h
    · omega
    · omega
    · omega
    · exact nI a (by omega) h
  mstep addConstCell_spec (a := g) (r3 _ _ (by omega) (by omega) (by omega) (nW _ (by omega)) hG)
  mlast lt38 (a := g + 1) (b := L.G) (by hread)
    (by simp only [Holds]; simp (disch := omega) only [cellUpdate_other]
        exact r3 _ _ (by omega) (by omega) (by omega) (nW _ (by omega)) d206) (by omega) (by omega)
  have F4 : FrameOn (fun a ↦ a = 122 ∨ a = 151) m3 (cellUpdate (cellUpdate m3 122
      (.word (BitVec.ofNat _ (g + 1)))) 151
      (.word (BitVec.ofNat _ (if g + 1 < L.G then 1 else 0)))) := by
    intro i fi ni; simp (disch := omega) only [cellUpdate_other]
  refine ⟨by hread, by hread, ?_, fun hd ↦ nsPhys38_keep hn ht hgz (ph3 hd) F4
    (fun a h ↦ Or.inl (by omega)), ?_⟩
  · refine ((F1.mono fun a h ↦ ?_).trans ((F2.mono fun a h ↦ ?_).trans
      ((o3.mono fun a h ↦ ?_).trans (F4.mono fun a h ↦ ?_))))
    · unfold BodyW38; omega
    · unfold BodyW38; omega
    · unfold OneW38 at h; unfold BodyW38
      rcases h with h | h | h | h
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · unfold BodyW38; omega
  · unfold gCost38
    simp only [hgG, ↓reduceDIte]
    split_ifs at k3 ⊢ <;> omega

theorem bodyW_gW38 {t g a : ℕ} (hg : g < zz38 n) (h : BodyW38 n t g a) : GW38 n t a := by
  unfold BodyW38 at h; unfold GW38
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, hg, h⟩))))

theorem gW_nsInitW38 {t a : ℕ} (ht : t < 36) (h : GW38 n t a) : NsInitW38 n a := by
  unfold GW38 at h; unfold NsInitW38
  rcases h with h | h | h | h | h | ⟨g, hg, h⟩
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨t, g, ht, hg, h⟩)

end Loops

section Loops2
variable {n : ℕ}

public theorem gLoop38_spec {ctx : Section74Context n} {L : StaticData74 n} (hn : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) {t : ℕ} (ht : t < 36) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (hN : Holds m 120 n) (hT : Holds m 121 t) :
    MemSpec gLoop38 m fun c m' ↦ Only (GW38 n t) m m' ∧
      (∀ g (h : g < L.G), DenseGrp L ctx.Δ ⟨g, h⟩ →
        NsPhys38 n t g (CacheFamily38.init t g) m') ∧
      c ≤ (∑ x ∈ range L.G, gCost38 n L ctx.Δ x) + 13 := by
  obtain ⟨c64, fit, big, -⟩ := width38 n
  have hGn : L.G ≤ n := st.sizes.2.2
  obtain ⟨z, -, hnz, -⟩ := zz38_facts hn
  have d206 : Holds m 206 L.G := st.dirs.groups
  have nI : ∀ g a, g < zz38 n → a < 750 → ¬ InNs38 n t g a := fun g a hg ha ↦
    low_not_inNs38 hn ht hg ha
  unfold gLoop38
  mstep storeConstCell_spec
  mstep lt38 (a := 0) (b := L.G) (by hread) (by hread) (by omega) (by omega)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun g m' ↦ g ≤ L.G ∧ Holds m' 120 n ∧ Holds m' 121 t ∧ Holds m' 122 g ∧
      Holds m' 151 (if g < L.G then 1 else 0) ∧ Only (GW38 n t) m m' ∧
      (∀ x (h : x < L.G), x < g → DenseGrp L ctx.Δ ⟨x, h⟩ →
        NsPhys38 n t x (CacheFamily38.init t x) m'))
    (fun g ↦ L.G - g) (fun g ↦ ∑ x ∈ Ico g L.G, gCost38 n L ctx.Δ x) (by omega)
    (fun g m' h ↦ ⟨_, h.2.2.2.2.1⟩) ?_ (g := 0) ?_) ?_
  · rintro g m' v ⟨hgle, h120, h121, h122, h151, ho, hd⟩ hv hz
    have hgG : g < L.G := by
      have := holds_ne_zero38 h151 hv hz (by split_ifs <;> omega)
      by_contra hc
      simp only [hc, ↓reduceIte] at this
      exact this rfl
    have st' := static_nsInit38 hn st ho fun a h ↦ gW_nsInitW38 ht h
    refine MemSpec.mono (gBody38_spec hn hΔ ht hgG st' h120 h121 h122) ?_
    rintro c m'' ⟨h122', h151', ob, phg, hc⟩
    have nB : ∀ a, (a = 120 ∨ a = 121) → ¬ BodyW38 n t g a := fun a ha h ↦ by
      unfold BodyW38 at h
      rcases h with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact nI g a (by omega) (by omega) h
    refine ⟨g + 1, ⟨by omega, (ob _ (by omega) (nB _ (by omega))).trans h120,
      (ob _ (by omega) (nB _ (by omega))).trans h121, h122', h151',
      ho.trans (ob.mono fun a h ↦ bodyW_gW38 (by omega) h), fun x h hx hdx ↦ ?_⟩, by omega, ?_⟩
    · by_cases e : x = g
      · subst e; exact phg hdx
      · exact nsPhys38_keep hn ht (by omega) (hd x h (by omega) hdx) ob fun a ha ↦ by
          unfold BodyW38 at ha
          rcases ha with ha | ha | ha | ha | ha | ha
          · left; omega
          · left; omega
          · left; omega
          · left; omega
          · left; omega
          · exact Or.inr ⟨t, g, by omega, Or.inr (Ne.symm e), ha⟩
    · rw [Finset.sum_eq_sum_Ico_succ_bot hgG]
      omega
  · refine ⟨by omega, by hread, by hread, by hread, by hread, ?_, fun x h hx ↦ absurd hx (by omega)⟩
    intro i fi ni
    simp (disch := (unfold GW38 at ni; omega)) only [cellUpdate_other]
  · rintro c m' ⟨g, ⟨hgle, -, -, -, h151, ho, hd⟩, h0, hc⟩
    have h00 := holds_eq_zero38 h151 h0 (by split_ifs <;> omega)
    have hgG : g = L.G := by
      by_contra hne
      simp [show g < L.G by omega] at h00
    subst hgG
    refine ⟨ho, fun x h hdx ↦ hd x h h hdx, ?_⟩
    rw [Finset.range_eq_Ico]
    omega

public theorem nsInitAll38_spec {ctx : Section74Context n} {L : StaticData74 n} (hn : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) :
    MemSpec nsInitAll38 m fun c m' ↦ CacheFamilyOK38 ctx L CacheFamily38.init m' ∧
      Static74 m' ctx L ∧ FrameOn (NsInitW38 n) m m' ∧ c ≤ nsInitCost38 n L ctx.Δ := by
  obtain ⟨c64, fit, big, -⟩ := width38 n
  have hGn : L.G ≤ n := st.sizes.2.2
  obtain ⟨z, -, hnz, -⟩ := zz38_facts hn
  have d193 : Holds m 193 n := st.dirs.dir.1
  set S := ∑ x ∈ range L.G, gCost38 n L ctx.Δ x with hS
  unfold nsInitAll38
  mstep copyWordCell_spec d193
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep lt38 (a := 0) (b := 36) (by hread) (by hread) (by omega) (by omega)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun t m' ↦ t ≤ 36 ∧ Holds m' 120 n ∧ Holds m' 121 t ∧
      Holds m' 150 (if t < 36 then 1 else 0) ∧ Holds m' 152 36 ∧ FrameOn (NsInitW38 n) m m' ∧
      (∀ t' < t, ∀ g (h : g < L.G), DenseGrp L ctx.Δ ⟨g, h⟩ →
        NsPhys38 n t' g (CacheFamily38.init t' g) m'))
    (fun t ↦ 36 - t) (fun t ↦ (36 - t) * (S + 30)) (by omega)
    (fun t m' h ↦ ⟨_, h.2.2.2.1⟩) ?_ (g := 0) ?_) ?_
  · rintro t m' v ⟨htle, h120, h121, h150, h152, ho, hd⟩ hv hz
    have ht : t < 36 := by
      have := holds_ne_zero38 h150 hv hz (by split_ifs <;> omega)
      by_contra hc
      simp only [hc, ↓reduceIte] at this
      exact this rfl
    have st' := static_nsInit38 hn st ho fun a h ↦ h
    unfold tBody38
    refine MemSpec.bind (gLoop38_spec hn hΔ ht st' h120 h121) ?_
    rintro c1 m1 ⟨og, phg, kg⟩
    have nG : ∀ a, (a = 120 ∨ a = 121 ∨ a = 152) → ¬ GW38 n t a := fun a ha h ↦ by
      unfold GW38 at h
      rcases h with h | h | h | h | h | ⟨g, hg, h⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact low_not_inNs38 hn ht hg (by omega) h
    mstep addConstCell_spec (a := t) ((og _ (by omega) (nG _ (by omega))).trans h121)
    mlast lt38 (a := t + 1) (b := 36) (by hread)
      (by simp only [Holds]; simp (disch := omega) only [cellUpdate_other]
          exact (og _ (by omega) (nG _ (by omega))).trans h152) (by omega) (by omega)
    have F2 : FrameOn (fun a ↦ a = 121 ∨ a = 150) m1 (cellUpdate (cellUpdate m1 121
        (.word (BitVec.ofNat _ (t + 1)))) 150
        (.word (BitVec.ofNat _ (if t + 1 < 36 then 1 else 0)))) := by
      intro i fi ni; simp (disch := omega) only [cellUpdate_other]
    have e : (36 - t) * (S + 30) = (36 - (t + 1)) * (S + 30) + (S + 30) := by
      rw [show 36 - t = (36 - (t + 1)) + 1 by omega]; ring
    refine ⟨t + 1, ⟨by omega, ?_, by hread, by hread, ?_, ?_, fun t' ht' g h hdg ↦ ?_⟩, by omega,
      by omega⟩
    · simp only [Holds]; simp (disch := omega) only [cellUpdate_other]
      exact (og _ (by omega) (nG _ (by omega))).trans h120
    · simp only [Holds]; simp (disch := omega) only [cellUpdate_other]
      exact (og _ (by omega) (nG _ (by omega))).trans h152
    · exact ho.trans ((og.mono fun a h ↦ gW_nsInitW38 ht h).trans
        (F2.mono fun a h ↦ Or.inl (by omega)))
    · have hgz : g < zz38 n := by omega
      refine nsPhys38_keep hn (by omega) hgz ?_ F2 fun a h ↦ Or.inl (by omega)
      by_cases e : t' = t
      · subst e; exact phg g h hdg
      · exact nsPhys38_keep hn (by omega) hgz (hd t' (by omega) g h hdg) og fun a ha ↦ by
          unfold GW38 at ha
          rcases ha with ha | ha | ha | ha | ha | ⟨g', hg', ha⟩
          · left; omega
          · left; omega
          · left; omega
          · left; omega
          · left; omega
          · exact Or.inr ⟨t, g', hg', Or.inl (Ne.symm e), ha⟩
  · refine ⟨by omega, by hread, by hread, by hread, by hread, ?_, fun t' ht' ↦ absurd ht' (by omega)⟩
    intro i fi ni
    simp (disch := (unfold NsInitW38 at ni; omega)) only [cellUpdate_other]
  · rintro c m' ⟨t, ⟨htle, -, -, h150, -, ho, hd⟩, h0, hc⟩
    have h00 := holds_eq_zero38 h150 h0 (by split_ifs <;> omega)
    have ht : t = 36 := by
      by_contra hne
      simp [show t < 36 by omega] at h00
    subst ht
    have hσ := st.sigma_eq
    refine ⟨⟨hn, by omega, by omega, fun t g _ ↦ nsGhostOK38_init ctx L t g,
      fun t g hdg ↦ hd t (by have := t.isLt; omega) g g.isLt hdg⟩,
      static_nsInit38 hn st ho fun a h ↦ h, ho, ?_⟩
    have := gSum38_eq L ctx.Δ
    unfold nsInitCost38
    rw [← hS] at this
    omega

end Loops2

section Insert
variable {n : ℕ}
open BeyondImp037Wrap BeyondImp035RoundSpec BeyondImp033Layout

public theorem roundState36_nsInit38 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m m' : Mem (wordWidth 96 n)} (hn : 32 ≤ n)
    (hj : (j : ℕ) = 0)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m)
    (F : FrameOn (NsInitW38 n) m m') :
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have big := (width38 n).2.2.1
  have nW : ∀ a, 192 ≤ a → (a < 704 ∨ 750 ≤ a) → a < 37 * seg n → ¬ NsInitW38 n a :=
    fun a h1 h2 h3 hw ↦ by have := nsInitW38_bound hn hw; omega
  have e1 : low74Dir = 192 := rfl
  have e2 : dir74Ans = 208 := rfl
  have e3 : cstackBase = 256 := rfl
  have e4 : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have ep : lay31Pos n = 32 * seg n := rfl
  refine ⟨static_nsInit38 hn rs.static F fun a h ↦ h, ?_, ⟨rs.bits.1, fun x ↦ ?_⟩, ?_, ?_, ?_,
    holds_frame F rs.answer (by omega) (nW _ (by omega) (by omega) (by omega)),
    fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · exact bfsReady74_ansFrame ctx m m' rs.ready
      (F.same fun a l u ↦ nW a (by omega) (by omega) (by omega))
      (F.same fun a l u ↦ nW a (by omega) (by omega) (by omega))
      (F.same fun a l u ↦ nW a (by omega) (by omega) (by omega))
      (F.same fun a l u ↦ nW a (by omega) (by omega) (by omega))
      (F.same fun a l u ↦ nW a (by omega) (by omega) (by omega))
  · have hb := rs.bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega)
      (nW _ (by omega) (by omega) (by omega))).trans (rs.bits.2 x)
  · exact Dir31Extra.of_same rs.dir (F.same (lo := 211) (hi := 221) fun a l u ↦
      nW a (by omega) (by omega) (by omega)) le_rfl le_rfl (by omega)
  · exact DrawsAt33.of_frame rs.draws F fun a h1 h2 ↦ nW a (by omega) (by omega) (by omega)
  · exact cw_clean_frame rs.posClean F (fun i h1 h2 ↦ nW i (by omega) (by omega) (by omega))
      (by omega)

public theorem nsInit_rounds37 {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)) (hn : 32 ≤ n)
    (hj : (j0 : ℕ) = 0) (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m) :
    MemSpec (.seq nsInitAll38 rounds37) m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      CacheFamilyOK38 ctx L CacheFamily38.init m' ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a) m m' ∧
      k ≤ nsInitCost38 n L ctx.Δ + loop37Cost (Kof n) cS cg ctx L u := by
  refine MemSpec.bind (nsInitAll38_spec hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, -, F1, hk1⟩
  refine MemSpec.mono (hspec ctx L raw u j0 ans0 m1 hn hj hans hΔ
    (roundState36_nsInit38 hn hj rs F1)) ?_
  rintro k2 m2 ⟨hans2, st2, F2, hk2⟩
  refine ⟨hans2, st2, ⟨ok.n32, ok.sig, ok.grp, ok.ghost, fun t g hd ↦ ?_⟩,
    (F1.mono fun a h ↦ Or.inl h).trans (F2.mono fun a h ↦ Or.inr h), by omega⟩
  obtain ⟨ht, hg⟩ := ok.idx t g
  exact nsPhys38_frame hn ht hg (ok.phys t g hd) F2 fun a ha ↦
    (inNs38_arena hn ht hg ha).2.2.2.2.2.1

public theorem nsInitCost38_le (L : StaticData74 n) {D : ℕ} (hD : 0 < D) (hG : L.G ≤ n) :
    nsInitCost38 n L D ≤ 40000 * (D ^ 2 + 1) * (n + 1) := by
  have hc := card_denseGroups_lt L hD
  have hz : zz38 n < 2 * (n + 2) := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
    have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2)).pred := by
      rw [← pow_succ']; congr 1
    unfold zz38; omega
  have hl : Nat.clog 2 (n + 2) < zz38 n := Nat.lt_two_pow_self
  have h1 : nsOneCost38 n ≤ 1078 * (n + 1) := by unfold nsOneCost38; omega
  have h2 : nsOneCost38 n * (denseGroups L D).card ≤ 1078 * (n + 1) * D ^ 2 :=
    Nat.mul_le_mul h1 hc.le
  unfold nsInitCost38
  nlinarith

end Insert

public theorem zeroV38_realFree : zeroV38.RealFree = true := rfl
public theorem dictInitC38_realFree : dictInitC38.RealFree = true := by
  simp only [dictInitC38, Stmt.RealFree, trieInitDyn38_realFree, Bool.and_true]
  rfl
public theorem nsInitOne38_realFree : nsInitOne38.RealFree = true := by
  simp only [nsInitOne38, Stmt.RealFree, nsParams38_realFree, keyBitsP38_realFree,
    orDescFill38_realFree, trieDescFillC38_realFree, dictInitC38_realFree, zeroV38_realFree,
    Bool.and_true]
public theorem gBody38_realFree : gBody38.RealFree = true := by
  simp only [gBody38, iteCell, Stmt.RealFree, nsInitOne38_realFree, Bool.true_and]
  rfl
public theorem nsInitAll38_realFree : nsInitAll38.RealFree = true := by
  simp only [nsInitAll38, tBody38, gLoop38, whileCell, Stmt.RealFree, gBody38_realFree,
    Bool.true_and]
  rfl

public theorem nsInitOne38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n)
    (hT : Holds m 121 t) (hG : Holds m 122 g) : SafeAtG U nsInitOne38 m :=
  SafeAtG.of_realFree_memSpec nsInitOne38_realFree (nsInitOne38_spec hn ht hg hN hT hG)

public theorem nsInitAll38_safe {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (hΔ : ctx.Δ ^ 2 ≤ n)
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) : SafeAtG U nsInitAll38 m :=
  SafeAtG.of_realFree_memSpec nsInitAll38_realFree (nsInitAll38_spec hn hΔ st)

end BeyondImp038NsInit

#print axioms BeyondImp038NsInit.zeroV38_spec
#print axioms BeyondImp038NsInit.keyBitsP38_spec
#print axioms BeyondImp038NsInit.dictInitC38_spec
#print axioms BeyondImp038NsInit.nsInitOne38_spec
#print axioms BeyondImp038NsInit.gSum38_eq
#print axioms BeyondImp038NsInit.gBody38_spec
#print axioms BeyondImp038NsInit.gLoop38_spec
#print axioms BeyondImp038NsInit.nsInitAll38_spec
#print axioms BeyondImp038NsInit.roundState36_nsInit38
#print axioms BeyondImp038NsInit.nsInit_rounds37
#print axioms BeyondImp038NsInit.nsInitCost38_le
#print axioms BeyondImp038NsInit.nsInitAll38_realFree
#print axioms BeyondImp038NsInit.nsInitOne38_safe
#print axioms BeyondImp038NsInit.nsInitAll38_safe
