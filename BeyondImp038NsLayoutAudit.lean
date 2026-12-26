module

public import BeyondImp038ArenaLayoutAudit
public import BeyondImp038OrMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038NsLayout
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038Arena

@[expose] public def nsDict38 (n t g b : ℕ) : DictLayout38 :=
  { b := b, X := nsBase38 n t g + 8 * b + 17, Cd := nsBase38 n t g + 8 * b + 25,
    Cc := nsBase38 n t g + 8 * b + 42, Bd := nsBase38 n t g + zz38 n ^ 3, capD := trieCap38 n,
    Bc := regBase38 n t g 1, capC := trieCap38 n, inv := invBase38 n t g,
    capI := 4 * zz38 n ^ 6 }

@[expose] public def NsBits38 (n b : ℕ) : Prop := keyBits38 n ≤ b ∧ b < wordWidth 96 n

@[expose] public def InNs38 (n t g a : ℕ) : Prop :=
  nsBase38 n t g ≤ a ∧ a < nsBase38 n t g + stride38 n

@[expose] public def OwnedNs38 (L : DictLayout38) (a : ℕ) : Prop :=
  a = L.X ∨ a = L.Cd + 7 ∨ a = L.Cc + 7 ∨ (L.Bd ≤ a ∧ a < L.inv + 2 * L.capI)

public theorem nsPow38 {Z : ℕ} (hZ : 64 ≤ Z) :
    4096 * Z ≤ Z ^ 3 ∧ Z ^ 3 + 4 * Z ^ 11 ≤ Z ^ 12 ∧ 8 * Z ^ 6 ≤ Z ^ 7 ∧
      1 + 2304 * Z ^ 7 ≤ Z ^ 11 ∧ Z ^ 7 ≤ Z ^ 12 ∧ 3 * Z ^ 12 ≤ Z ^ 16 ∧ 64 ≤ Z ^ 6 := by
  have zz : 64 * 64 ≤ Z * Z := Nat.mul_le_mul hZ hZ
  have e3 : Z ^ 3 = (Z * Z) * Z := by ring
  have h3 : 4096 * Z ≤ Z ^ 3 := by rw [e3]; exact Nat.mul_le_mul_right _ (by omega)
  have e12 : Z ^ 12 = Z ^ 11 * Z := pow_succ Z 11
  have m12 : Z ^ 11 * 64 ≤ Z ^ 11 * Z := Nat.mul_le_mul_left _ hZ
  have p311 : Z ^ 3 ≤ Z ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e7 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have m7 : Z ^ 6 * 64 ≤ Z ^ 6 * Z := Nat.mul_le_mul_left _ hZ
  have e11 : Z ^ 11 = Z ^ 7 * (Z * Z * (Z * Z)) := by ring
  have z4 : 64 * 64 * (64 * 64) ≤ Z * Z * (Z * Z) := Nat.mul_le_mul zz zz
  have m11 : Z ^ 7 * 2305 ≤ Z ^ 7 * (Z * Z * (Z * Z)) := Nat.mul_le_mul_left _ (by omega)
  have p7 : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ (by omega)
  have p6 : 64 ≤ Z ^ 6 := le_trans hZ (Nat.le_self_pow (by norm_num) Z)
  obtain ⟨-, h712, h16, -⟩ := zpow38 hZ
  refine ⟨h3, by omega, by omega, by omega, h712, h16, p6⟩

public theorem ell38 {n : ℕ} (hn : 32 ≤ n) : 6 ≤ Nat.clog 2 (n + 2) := by
  obtain ⟨z, -⟩ := zz38_facts hn
  by_contra h
  have : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold zz38 at z
  norm_num at this
  omega

public theorem capI38_le {n b : ℕ} (hn : 32 ≤ n) (hb : keyBits38 n ≤ b) :
    4 * zz38 n ^ 6 ≤ 2 ^ b := by
  have l6 := ell38 hn
  have e : 4 * zz38 n ^ 6 = 2 ^ (6 * Nat.clog 2 (n + 2) + 2) := by
    unfold zz38
    rw [← pow_mul, pow_add]
    ring
  rw [e]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold keyBits38 at hb
  omega

section Layout
variable {n t g b : ℕ}

public theorem nsNum38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : b < wordWidth 96 n) :
    8 * b + 59 ≤ zz38 n ^ 3 ∧ zz38 n ^ 3 + 4 * zz38 n ^ 11 ≤ zz38 n ^ 12 ∧
      8 * zz38 n ^ 6 ≤ zz38 n ^ 7 ∧ zz38 n ^ 7 ≤ zz38 n ^ 12 ∧
      3 * zz38 n ^ 12 ≤ zz38 n ^ 16 ∧
      regBase38 n t g 1 = nsBase38 n t g + zz38 n ^ 12 ∧
      invBase38 n t g = nsBase38 n t g + 2 * zz38 n ^ 12 ∧
      trieCap38 n = zz38 n ^ 11 ∧ stride38 n = zz38 n ^ 16 ∧
      nsBase38 n t g + zz38 n ^ 16 < 2 ^ wordWidth 96 n := by
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨h3, h12, h67, -, h712, h16, -⟩ := nsPow38 z
  obtain ⟨-, b2, b3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨-, e38, -, big, -⟩ := seg38_facts n
  have er1 : regBase38 n t g 1 = nsBase38 n t g + zz38 n ^ 12 := by
    unfold regBase38 regStride38; ring
  have er2 : invBase38 n t g = nsBase38 n t g + 2 * zz38 n ^ 12 := by
    unfold invBase38 regBase38 regStride38; ring
  have es : stride38 n = zz38 n ^ 16 := rfl
  refine ⟨by omega, h12, h67, h712, h16, er1, er2, rfl, es, by omega⟩

public theorem nsDict38_ok (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) :
    (nsDict38 n t g b).OK (wordWidth 96 n) := by
  obtain ⟨hk, hw⟩ := hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, top⟩ := nsNum38 hn ht hg hw
  have ci := capI38_le hn hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ci⟩ <;> simp only [nsDict38, e1, e2, e3] <;> omega

public theorem nsOrLay38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ b) :
    OrLay38 (wordWidth 96 n) (nsDict38 n t g b) (nsBase38 n t g) (nsBase38 n t g + 9) H :=
  ⟨nsDict38_ok hn ht hg hb, le_rfl, by simp only [nsDict38]; omega, hH⟩

public theorem nsWr38_in (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : b < wordWidth 96 n)
    {a : ℕ} (h : Wr38 (nsDict38 n t g b) (nsBase38 n t g) a) :
    nsBase38 n t g ≤ a ∧ a < nsBase38 n t g + 3 * zz38 n ^ 12 := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, -⟩ := nsNum38 hn ht hg hb
  simp only [Wr38, nsDict38, e1, e2, e3] at h
  rcases h with h | h | h | h <;> omega

public theorem nsOwned38_in (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} (h : OwnedNs38 (nsDict38 n t g b) a) :
    nsBase38 n t g ≤ a ∧ a < nsBase38 n t g + 3 * zz38 n ^ 12 := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, -⟩ := nsNum38 hn ht hg hb
  simp only [OwnedNs38, nsDict38, e1, e2, e3] at h
  rcases h with h | h | h | h <;> omega

public theorem nsWr38_inNs (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} (h : Wr38 (nsDict38 n t g b) (nsBase38 n t g) a) :
    InNs38 n t g a := by
  obtain ⟨-, -, -, -, a5, -, -, -, es, -⟩ := nsNum38 hn ht hg hb
  have := nsWr38_in hn ht hg hb h
  unfold InNs38
  omega

public theorem nsOwned38_inNs (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} (h : OwnedNs38 (nsDict38 n t g b) a) :
    InNs38 n t g a := by
  obtain ⟨-, -, -, -, a5, -, -, -, es, -⟩ := nsNum38 hn ht hg hb
  have := nsOwned38_in hn ht hg hb h
  unfold InNs38
  omega

public theorem nsDict38_regions (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} :
    ((nsDict38 n t g b).Bc ≤ a → a < (nsDict38 n t g b).Bc + 4 * (nsDict38 n t g b).capC →
      InReg38 n t g 1 a) ∧
    ((nsDict38 n t g b).inv ≤ a → a < (nsDict38 n t g b).inv + 2 * (nsDict38 n t g b).capI →
      InReg38 n t g 2 a) ∧
    (nsBase38 n t g ≤ a → a < (nsDict38 n t g b).Bd + 4 * (nsDict38 n t g b).capD →
      regBase38 n t g 0 ≤ a ∧ a < regBase38 n t g 1) := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, -⟩ := nsNum38 hn ht hg hb
  have e0 : regBase38 n t g 0 = nsBase38 n t g := by unfold regBase38; ring
  have ei : invBase38 n t g = regBase38 n t g 2 := rfl
  have s1 : regSize38 n 1 = 32 + 4 * trieCap38 n := by simp [regSize38]
  have s2 : regSize38 n 2 = zz38 n ^ 7 := by simp [regSize38, invCap38]
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · simp only [nsDict38, e3] at h1 h2
    unfold InReg38; rw [s1, e3]; omega
  · simp only [nsDict38] at h1 h2
    unfold InReg38; rw [s2, ← ei, e2]; rw [e2] at h1 h2; omega
  · simp only [nsDict38, e3] at h2
    rw [e0, e1]; omega

public theorem inNs38_unique {t' g' a : ℕ} (hg : g < zz38 n) (hg' : g' < zz38 n)
    (h : InNs38 n t g a) (h' : InNs38 n t' g' a) : t = t' ∧ g = g' := by
  apply nsIdx38_inj hg hg'
  rcases lt_trichotomy (nsIdx38 n t g) (nsIdx38 n t' g') with c | c | c
  · have := nsBase38_le_of_lt c
    unfold InNs38 at h h'
    omega
  · exact c
  · have := nsBase38_le_of_lt c
    unfold InNs38 at h h'
    omega

public theorem inNs38_arena (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) {a : ℕ}
    (h : InNs38 n t g a) :
    segBase n arenaSeg38 + stride38 n ≤ a ∧ a < segBase n wsSeg38 ∧ a < 2 ^ wordWidth 96 n ∧
      ¬ InHeader38 n a ∧ ¬ InWs38 n a ∧ ¬ loop31Writes n a ∧ ¬ round31Writes n a ∧
      ¬ type31Writes n a ∧ (∀ dst, ¬ conv31Writes n dst a) ∧
      (∀ dst, ¬ BeyondImp037MaskedConv.mcMidW n dst a) ∧ ¬ mn31W n a := by
  obtain ⟨b1, b2, b3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨-, e38, e39, big, -⟩ := seg38_facts n
  unfold InNs38 at h
  have lo : segBase n arenaSeg38 ≤ a := by omega
  obtain ⟨nl, nr, -, nt, nc, nm, nmn⟩ := arena38_not_037 lo
  refine ⟨by omega, by omega, by omega, ?_, ?_, nl, nr, nt, nc, nm, nmn⟩
  · unfold InHeader38; omega
  · unfold InWs38 wsBase38; omega

end Layout

public theorem dictRep38_congrNs {w : ℕ} {L : DictLayout38} {m m' : Mem w} {st : PState}
    {cD cC : ℕ} (ok : L.OK w) (h : DictRep38 L m st cD cC)
    (same : ∀ a, a < 2 ^ w → OwnedNs38 L a → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) :
    DictRep38 L m' st cD cC := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ok
  have hc := h.capD
  have hc' := h.capC
  have hf := h.freshCap
  exact {
    fresh := (same _ (by omega) (Or.inl rfl)).trans h.fresh
    freshPos := h.freshPos
    freshCap := h.freshCap
    ids := h.ids
    dict := h.dict.congr (same _ (by omega) (Or.inr (Or.inl rfl)))
      fun a h1 h2 ↦ same a (by omega) (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))
    cache := h.cache.congr (same _ (by omega) (Or.inr (Or.inr (Or.inl rfl))))
      fun a h1 h2 ↦ same a (by omega) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    capD := h.capD
    capC := h.capC
    inv := fun e he ↦ by
      have := (h.ids e he).2
      exact ⟨(same _ (by omega) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans
          (h.inv e he).1,
        (same _ (by omega) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans
          (h.inv e he).2⟩ }

public theorem ownedNs38_cut {L : DictLayout38} {a : ℕ} :
    (OwnedNs38 L a → Owned38 L a) ∧ (Owned38 L a → a < L.inv + 2 * L.capI → OwnedNs38 L a) := by
  unfold OwnedNs38 Owned38
  refine ⟨?_, ?_⟩
  · rintro (h | h | h | ⟨h1, -⟩)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h1))]
  · rintro (h | h | h | h) hlt
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr ⟨h, hlt⟩))]

section Frames
variable {n t g b : ℕ}

public theorem nsDictRep38_frame (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {P : ℕ → Prop} {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (rep : DictRep38 (nsDict38 n t g b) m st cD cC) (f : Only P m m')
    (hP : ∀ a, InNs38 n t g a → ¬ P a) : DictRep38 (nsDict38 n t g b) m' st cD cC :=
  dictRep38_congrNs (nsDict38_ok hn ht hg hb) rep fun a fa ho ↦
    f a fa (hP a (nsOwned38_inNs hn ht hg hb.2 ho))

public theorem nsDictRep38_other (hn : 32 ≤ n) {t' g' b' : ℕ} (ht : t < 36) (hg : g < zz38 n)
    (ht' : t' < 36) (hg' : g' < zz38 n) (hb : b < wordWidth 96 n) (hb' : NsBits38 n b')
    (ne : (t, g) ≠ (t', g')) {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (f : Only (Wr38 (nsDict38 n t g b) (nsBase38 n t g)) m m')
    (rep : DictRep38 (nsDict38 n t' g' b') m st cD cC) :
    DictRep38 (nsDict38 n t' g' b') m' st cD cC :=
  nsDictRep38_frame hn ht' hg' hb' rep f fun a ha hw ↦ by
    obtain ⟨e1, e2⟩ := inNs38_unique hg hg' (nsWr38_inNs hn ht hg hb hw) ha
    exact ne (Prod.ext e1 e2)

public theorem nsDictRep38_loop31 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (rep : DictRep38 (nsDict38 n t g b) m st cD cC) (f : FrameOn (loop31Writes n) m m') :
    DictRep38 (nsDict38 n t g b) m' st cD cC :=
  nsDictRep38_frame (P := loop31Writes n) hn ht hg hb rep f fun _ ha ↦
    (inNs38_arena hn ht hg ha).2.2.2.2.2.1

public theorem nsDictRep38_mn31 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (rep : DictRep38 (nsDict38 n t g b) m st cD cC) (f : FrameOn (mn31W n) m m') :
    DictRep38 (nsDict38 n t g b) m' st cD cC :=
  nsDictRep38_frame (P := mn31W n) hn ht hg hb rep f fun _ ha ↦
    (inNs38_arena hn ht hg ha).2.2.2.2.2.2.2.2.2.2

public theorem nsDictRep38_ws (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (rep : DictRep38 (nsDict38 n t g b) m st cD cC) (f : FrameOn (InWs38 n) m m') :
    DictRep38 (nsDict38 n t g b) m' st cD cC :=
  nsDictRep38_frame (P := InWs38 n) hn ht hg hb rep f fun _ ha ↦
    (inNs38_arena hn ht hg ha).2.2.2.2.1

end Frames

@[expose] public def NsBudget38 (b Q cD cC : ℕ) (st : PState) : Prop :=
  cD ≤ 1 + 4 * b * Q ∧ cC ≤ 1 + 8 * b * Q ∧ st.fresh ≤ 1 + Q

public theorem nsBudget38_init (b : ℕ) : NsBudget38 b 0 1 1 PState.empty := by
  simp [NsBudget38, PState.empty]

private theorem internPair_fresh_le (h k l r : ℕ) (st : PState) :
    (internPair h k l r st).2.fresh ≤ st.fresh + 1 := by
  unfold internPair
  split_ifs
  · simp
  · cases dLook h k l r st.dict <;> simp

public theorem orRec_fresh_le : ∀ (h k u v : ℕ) (st : PState),
    (orRec h k u v st).st.fresh ≤ st.fresh + (orRec h k u v st).cnt
  | 0, k, u, v, st => by
    simp only [orRec]
    split <;> simp [addCache]
  | h + 1, k, u, v, st => by
    simp only [orRec]
    split
    · simp
    · have i0 := orRec_fresh_le h (2 * k) (kids st.dict (h + 1) k u).1
        (kids st.dict (h + 1) k v).1 st
      have i1 := orRec_fresh_le h (2 * k + 1) (kids st.dict (h + 1) k u).2
        (kids st.dict (h + 1) k v).2 (orRec h (2 * k) (kids st.dict (h + 1) k u).1
          (kids st.dict (h + 1) k v).1 st).st
      have ip := internPair_fresh_le (h + 1) k (orRec h (2 * k) (kids st.dict (h + 1) k u).1
          (kids st.dict (h + 1) k v).1 st).out
        (orRec h (2 * k + 1) (kids st.dict (h + 1) k u).2 (kids st.dict (h + 1) k v).2
          (orRec h (2 * k) (kids st.dict (h + 1) k u).1 (kids st.dict (h + 1) k v).1 st).st).out
        (orRec h (2 * k + 1) (kids st.dict (h + 1) k u).2 (kids st.dict (h + 1) k v).2
          (orRec h (2 * k) (kids st.dict (h + 1) k u).1 (kids st.dict (h + 1) k v).1 st).st).st
      simp only [addCache]
      omega

section Capacity
variable {n t g b : ℕ}

public theorem nsCap38 (hn : 32 ≤ n) (hb : b < wordWidth 96 n) {Q cnt cD cC : ℕ} {st : PState}
    (bud : NsBudget38 b Q cD cC st) (hQ : Q + 3 * cnt ≤ 3 * zz38 n ^ 6) :
    cD + 12 * b * cnt ≤ (nsDict38 n t g b).capD ∧ cC + 24 * b * cnt ≤ (nsDict38 n t g b).capC ∧
      st.fresh + 3 * cnt < (nsDict38 n t g b).capI := by
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, p11, -, -, p6⟩ := nsPow38 z
  obtain ⟨d1, d2, d3⟩ := bud
  have m1 : b * (Q + 3 * cnt) ≤ (96 * zz38 n) * (3 * zz38 n ^ 6) := Nat.mul_le_mul (by omega) hQ
  have e3 : (96 * zz38 n) * (3 * zz38 n ^ 6) = 288 * zz38 n ^ 7 := by ring
  have g1 : 4 * b * Q = 4 * (b * Q) := by ring
  have g2 : 8 * b * Q = 8 * (b * Q) := by ring
  have g3 : 12 * b * cnt = 12 * (b * cnt) := by ring
  have g4 : 24 * b * cnt = 24 * (b * cnt) := by ring
  have g5 : b * (Q + 3 * cnt) = b * Q + 3 * (b * cnt) := by ring
  rw [g1] at d1
  rw [g2] at d2
  simp only [nsDict38, trieCap38]
  rw [g3, g4]
  refine ⟨by omega, by omega, by omega⟩

public theorem nsQ38_lifetime (hn : 32 ≤ n) {A Δ V I Q : ℕ} (hA : A ≤ 5 * Δ + 1) (hΔ : Δ ≤ n)
    (hV : V ≤ visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (hI : I ≤ A * V) (hQ : Q ≤ 3 * I) :
    Q ≤ 3 * zz38 n ^ 6 := by
  have := lifetime38_main hn hA hΔ hV hI
  omega

set_option maxHeartbeats 400000 in

public theorem nsOrRec38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ b) {m : Mem (wordWidth 96 n)} {P : List Call} {st : PState}
    {cD cC Q : ℕ} (rep : DictRep38 (nsDict38 n t g b) m st cD cC) (good : Good P st)
    (bud : NsBudget38 b Q cD cC st) {h k u v : ℕ} (hhk : h ≤ H ∧ k < 2 ^ (H - h))
    {x y : List Bool} (hu : Rep st.dict h k u x) (hv : Rep st.dict h k v y)
    (hQ : Q + 3 * (orRec h k u v st).cnt ≤ 3 * zz38 n ^ 6)
    (c4 : Holds m (nsBase38 n t g + 4) h) (c5 : Holds m (nsBase38 n t g + 5) k)
    (c6 : Holds m (nsBase38 n t g + 6) u) (c7 : Holds m (nsBase38 n t g + 7) v) :
    MemSpec (orRec38 (nsDict38 n t g b) (nsBase38 n t g) (nsBase38 n t g + 9)) m fun c m' ↦
      ∃ cD' cC', Holds m' (nsBase38 n t g + 2) (orRec h k u v st).out ∧
        DictRep38 (nsDict38 n t g b) m' (orRec h k u v st).st cD' cC' ∧
        NsBudget38 b (Q + 3 * (orRec h k u v st).cnt) cD' cC' (orRec h k u v st).st ∧
        Only (InNs38 n t g) m m' ∧ c ≤ (2100 * b + 960) * (orRec h k u v st).cnt + 62 := by
  have lay := nsOrLay38 hn ht hg hb hH
  obtain ⟨cap1, cap2, cap3⟩ := nsCap38 (t := t) (g := g) hn hb.2 bud hQ
  refine MemSpec.mono (orRec38_spec lay rep good hhk hu hv cap1 cap2 cap3 c4 c5 c6 c7) ?_
  rintro c m' ⟨cD', cC', out, rep', -, hi1, -, hi2, only, cost⟩
  have eb : (nsDict38 n t g b).b = b := rfl
  rw [eb] at hi1 hi2 cost
  have fr := orRec_fresh_le h k u v st
  obtain ⟨d1, d2, d3⟩ := bud
  have f1 : 4 * b * (Q + 3 * (orRec h k u v st).cnt) =
      4 * b * Q + 12 * b * (orRec h k u v st).cnt := by ring
  have f2 : 8 * b * (Q + 3 * (orRec h k u v st).cnt) =
      8 * b * Q + 24 * b * (orRec h k u v st).cnt := by ring
  refine ⟨cD', cC', out, rep', ⟨by omega, by omega, by omega⟩, ?_, cost⟩
  exact only.mono fun i hi ↦ nsWr38_inNs hn ht hg hb.2 hi

end Capacity

public theorem nsHyp38_sat {n : ℕ} (hn : 32 ≤ n) :
    NsBits38 n (keyBits38 n) ∧ Nat.clog 2 (n + 2) ≤ keyBits38 n := by
  have := ell38 hn
  obtain ⟨-, -, -, -, hw, -⟩ := zz38_facts hn
  unfold NsBits38 keyBits38
  rw [hw]
  omega

public theorem ns38_numeric :
    zz38 32 = 64 ∧ Nat.clog 2 34 = 6 ∧ keyBits38 32 = 42 ∧ NsBits38 32 42 ∧
      ∀ t g, (nsDict38 32 t g 42).X = nsBase38 32 t g + 353 ∧
        (nsDict38 32 t g 42).Bd = nsBase38 32 t g + 262144 ∧
        (nsDict38 32 t g 42).capI = 4 * 64 ^ 6 := by
  have h := (nsHyp38_sat (n := 32) (by norm_num)).1
  have k : keyBits38 32 = 42 := by decide
  have z : zz38 32 = 64 := by decide
  rw [k] at h
  refine ⟨z, by decide, k, h, fun t g ↦ ⟨?_, ?_, ?_⟩⟩
  · show nsBase38 32 t g + 8 * 42 + 17 = nsBase38 32 t g + 353
    omega
  · show nsBase38 32 t g + zz38 32 ^ 3 = nsBase38 32 t g + 262144
    rw [z]
    norm_num
  · show 4 * zz38 32 ^ 6 = 4 * 64 ^ 6
    rw [z]

example : OrLay38 (wordWidth 96 32) (nsDict38 32 35 63 42) (nsBase38 32 35 63)
    (nsBase38 32 35 63 + 9) 6 :=
  nsOrLay38 (by norm_num) (by norm_num) (by decide) ns38_numeric.2.2.2.1 (by norm_num)

example {n t g cnt : ℕ} (hn : 32 ≤ n) (hc : cnt ≤ zz38 n ^ 6) :
    1 + 12 * keyBits38 n * cnt ≤ (nsDict38 n t g (keyBits38 n)).capD ∧
      1 + 24 * keyBits38 n * cnt ≤ (nsDict38 n t g (keyBits38 n)).capC ∧
      PState.empty.fresh + 3 * cnt < (nsDict38 n t g (keyBits38 n)).capI :=
  nsCap38 hn (nsHyp38_sat hn).1.2 (nsBudget38_init _) (by omega)

@[expose] public def nsOrDemo (n t g b : ℕ) : Stmt :=
  .seq (dictInit38 (nsDict38 n t g b))
  (.seq (storeConstCell 0 (nsBase38 n t g + 4))
  (.seq (storeConstCell 0 (nsBase38 n t g + 5))
  (.seq (storeConstCell 0 (nsBase38 n t g + 6))
  (.seq (storeConstCell 0 (nsBase38 n t g + 7))
    (orRec38 (nsDict38 n t g b) (nsBase38 n t g) (nsBase38 n t g + 9))))))

public theorem demo_or0 : orRec 0 0 0 0 PState.empty = ⟨0, addCache 0 0 0 0 0 PState.empty, 1⟩ :=
  rfl

set_option maxHeartbeats 1000000 in

public theorem nsOrDemo_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (nsOrDemo n t g (keyBits38 n)) m fun _ m' ↦
      Holds m' (nsBase38 n t g + 2) 0 ∧ ∃ cD cC,
        DictRep38 (nsDict38 n t g (keyBits38 n)) m' (addCache 0 0 0 0 0 PState.empty) cD cC ∧
        NsBudget38 (keyBits38 n) 3 cD cC (addCache 0 0 0 0 0 PState.empty) := by
  have hb := (nsHyp38_sat hn).1
  have ok := nsDict38_ok hn ht hg hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, p11, -, -, p6⟩ := nsPow38 z
  have p11' : 1 ≤ zz38 n ^ 11 := by omega
  unfold nsOrDemo
  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDict38, e3]; omega)
    (by simp only [nsDict38, e3]; omega) (by simp only [nsDict38]; omega)) ?_
  rintro c0 m0 ⟨R0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.mono (nsOrRec38_spec (P := []) (Q := 0) (h := 0) (k := 0) (u := 0) (v := 0)
    hn ht hg hb (Nat.zero_le _) (dictRep38_congrNs ok R0 fun i fi ho ↦ by
      simp only [OwnedNs38, nsDict38] at ho
      rcases ho with rfl | rfl | rfl | ⟨hb1, -⟩ <;> simp (disch := omega) only [cellUpdate_other])
    (PState.empty_good []) (nsBudget38_init _) (by simp)
    (rep_zero _ 0 0) (rep_zero _ 0 0) (by rw [demo_or0]; dsimp only; omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds])) ?_
  rintro c m' ⟨cD, cC, out, R', bud, -, -⟩
  rw [demo_or0] at out R' bud
  exact ⟨out, cD, cC, R', bud⟩

end BeyondImp038NsLayout

#print axioms BeyondImp038NsLayout.nsPow38
#print axioms BeyondImp038NsLayout.ell38
#print axioms BeyondImp038NsLayout.capI38_le
#print axioms BeyondImp038NsLayout.nsNum38
#print axioms BeyondImp038NsLayout.nsDict38_ok
#print axioms BeyondImp038NsLayout.nsOrLay38
#print axioms BeyondImp038NsLayout.nsWr38_in
#print axioms BeyondImp038NsLayout.nsOwned38_in
#print axioms BeyondImp038NsLayout.nsWr38_inNs
#print axioms BeyondImp038NsLayout.nsOwned38_inNs
#print axioms BeyondImp038NsLayout.nsDict38_regions
#print axioms BeyondImp038NsLayout.inNs38_unique
#print axioms BeyondImp038NsLayout.inNs38_arena
#print axioms BeyondImp038NsLayout.dictRep38_congrNs
#print axioms BeyondImp038NsLayout.ownedNs38_cut
#print axioms BeyondImp038NsLayout.nsDictRep38_frame
#print axioms BeyondImp038NsLayout.nsDictRep38_other
#print axioms BeyondImp038NsLayout.nsDictRep38_loop31
#print axioms BeyondImp038NsLayout.nsDictRep38_mn31
#print axioms BeyondImp038NsLayout.nsDictRep38_ws
#print axioms BeyondImp038NsLayout.nsBudget38_init
#print axioms BeyondImp038NsLayout.orRec_fresh_le
#print axioms BeyondImp038NsLayout.nsCap38
#print axioms BeyondImp038NsLayout.nsQ38_lifetime
#print axioms BeyondImp038NsLayout.nsOrRec38_spec
#print axioms BeyondImp038NsLayout.nsHyp38_sat
#print axioms BeyondImp038NsLayout.ns38_numeric
#print axioms BeyondImp038NsLayout.demo_or0
#print axioms BeyondImp038NsLayout.nsOrDemo_spec
