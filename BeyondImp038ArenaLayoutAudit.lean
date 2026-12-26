module

public import BeyondImp038TrieAudit
public import Imp13MainAudit
public import BeyondImp037MaskedConvAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038Arena
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie

@[expose] public def zz38 (n : ℕ) : ℕ := 2 ^ Nat.clog 2 (n + 2)

public theorem zz38_facts {n : ℕ} (hn : 32 ≤ n) :
    64 ≤ zz38 n ∧ Nat.clog 2 (n + 2) < zz38 n ∧ n < zz38 n ∧ seg n = zz38 n ^ 88 ∧
      wordWidth 96 n = 96 * Nat.clog 2 (n + 2) ∧ 2 ^ wordWidth 96 n = zz38 n ^ 96 := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have l6 : 6 ≤ Nat.clog 2 (n + 2) := by
    by_contra h
    have : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have z64 : 2 ^ 6 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.pow_le_pow_right (by norm_num) l6
  norm_num at z64
  refine ⟨by unfold zz38; omega, Nat.lt_two_pow_self, by unfold zz38; omega, seg_eq n, rfl, ?_⟩
  unfold wordWidth zz38
  rw [← pow_mul, mul_comm]

public theorem zpow38 {Z : ℕ} (hZ : 64 ≤ Z) :
    32 + 4 * Z ^ 11 ≤ Z ^ 12 ∧ Z ^ 7 ≤ Z ^ 12 ∧ 3 * Z ^ 12 ≤ Z ^ 16 ∧
      (36 * Z + 1) * Z ^ 16 ≤ Z ^ 18 ∧ Z ^ 18 ≤ Z ^ 88 ∧ 1 ≤ Z ^ 11 := by
  have Z1 : 1 ≤ Z := by omega
  have p11 : 1 ≤ Z ^ 11 := Nat.one_le_pow _ _ (by omega)
  have e12 : Z ^ 12 = Z ^ 11 * Z := pow_succ Z 11
  have e16 : Z ^ 16 = Z ^ 12 * Z ^ 4 := by rw [← pow_add]
  have e18 : Z ^ 18 = Z ^ 2 * Z ^ 16 := by rw [← pow_add]
  have z4 : Z ≤ Z ^ 4 := Nat.le_self_pow (by norm_num) Z
  refine ⟨?_, Nat.pow_le_pow_right Z1 (by norm_num), ?_, ?_, Nat.pow_le_pow_right Z1 (by norm_num),
    p11⟩
  · have : Z ^ 11 * 64 ≤ Z ^ 11 * Z := Nat.mul_le_mul_left _ hZ
    omega
  · have : Z ^ 12 * 3 ≤ Z ^ 12 * Z ^ 4 := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [e18]
    apply Nat.mul_le_mul_right
    have : 64 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ
    rw [pow_two]
    omega

@[expose] public def arenaSeg38 : ℕ := 37

@[expose] public def wsSeg38 : ℕ := 38

@[expose] public def stride38 (n : ℕ) : ℕ := zz38 n ^ 16

@[expose] public def nsIdx38 (n t g : ℕ) : ℕ := t * zz38 n + g + 1

@[expose] public def nsBase38 (n t g : ℕ) : ℕ := segBase n arenaSeg38 + nsIdx38 n t g * stride38 n

@[expose] public def regStride38 (n : ℕ) : ℕ := zz38 n ^ 12

@[expose] public def regBase38 (n t g r : ℕ) : ℕ := nsBase38 n t g + r * regStride38 n

@[expose] public def trieCap38 (n : ℕ) : ℕ := zz38 n ^ 11

@[expose] public def trieCtl38 (n t g j : ℕ) : ℕ := regBase38 n t g j

@[expose] public def trieBase38 (n t g j : ℕ) : ℕ := regBase38 n t g j + 32

@[expose] public def invRec38 : ℕ := 8

@[expose] public def invCap38 (n : ℕ) : ℕ := zz38 n ^ 7

@[expose] public def invBase38 (n t g : ℕ) : ℕ := regBase38 n t g 2

@[expose] public def regSize38 (n r : ℕ) : ℕ :=
  if r = 2 then invCap38 n else 32 + 4 * trieCap38 n

@[expose] public def InReg38 (n t g r a : ℕ) : Prop :=
  regBase38 n t g r ≤ a ∧ a < regBase38 n t g r + regSize38 n r

@[expose] public def ValidReg38 (n t g r : ℕ) : Prop := t < 36 ∧ g < zz38 n ∧ r < 3

@[expose] public def InHeader38 (n a : ℕ) : Prop :=
  segBase n arenaSeg38 ≤ a ∧ a < segBase n arenaSeg38 + stride38 n

@[expose] public def wsBase38 (n : ℕ) : ℕ := segBase n wsSeg38

@[expose] public def InWs38 (n a : ℕ) : Prop := wsBase38 n ≤ a ∧ a < segBase n (wsSeg38 + 1)

section Layout
variable {n : ℕ}

public theorem seg38_facts (n : ℕ) :
    segBase n arenaSeg38 = 37 * seg n ∧ segBase n wsSeg38 = 38 * seg n ∧
      segBase n (wsSeg38 + 1) = 39 * seg n ∧ 39 * seg n < 2 ^ wordWidth 96 n ∧ 256 ≤ seg n := by
  have fit := segments_fit n
  have low := low_le_seg n
  refine ⟨rfl, rfl, rfl, by omega, by omega⟩

public theorem regSize38_le (hn : 32 ≤ n) (r : ℕ) : regSize38 n r ≤ regStride38 n := by
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨a1, a2, -⟩ := zpow38 z
  unfold regSize38 regStride38 invCap38 trieCap38
  split_ifs <;> omega

public theorem nsIdx38_inj {t g t' g' : ℕ} (hg : g < zz38 n) (hg' : g' < zz38 n)
    (h : nsIdx38 n t g = nsIdx38 n t' g') : t = t' ∧ g = g' := by
  unfold nsIdx38 at h
  rcases lt_trichotomy t t' with c | c | c
  · have : (t + 1) * zz38 n ≤ t' * zz38 n := Nat.mul_le_mul_right _ c
    have e : (t + 1) * zz38 n = t * zz38 n + zz38 n := by ring
    omega
  · subst c
    omega
  · have : (t' + 1) * zz38 n ≤ t * zz38 n := Nat.mul_le_mul_right _ c
    have e : (t' + 1) * zz38 n = t' * zz38 n + zz38 n := by ring
    omega

public theorem nsBase38_le_of_lt {t g t' g' : ℕ} (h : nsIdx38 n t g < nsIdx38 n t' g') :
    nsBase38 n t g + stride38 n ≤ nsBase38 n t' g' := by
  unfold nsBase38
  have : (nsIdx38 n t g + 1) * stride38 n ≤ nsIdx38 n t' g' * stride38 n :=
    Nat.mul_le_mul_right _ h
  have e : (nsIdx38 n t g + 1) * stride38 n = nsIdx38 n t g * stride38 n + stride38 n := by ring
  omega

public theorem nsBase38_bounds (hn : 32 ≤ n) {t g : ℕ} (ht : t < 36) (hg : g < zz38 n) :
    segBase n arenaSeg38 + stride38 n ≤ nsBase38 n t g ∧
      nsBase38 n t g + stride38 n ≤ segBase n arenaSeg38 + zz38 n ^ 18 ∧
      segBase n arenaSeg38 + zz38 n ^ 18 ≤ segBase n wsSeg38 := by
  obtain ⟨z, -, -, hs, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, h36, h18, -⟩ := zpow38 z
  unfold nsBase38 stride38
  have lo : 1 * zz38 n ^ 16 ≤ nsIdx38 n t g * zz38 n ^ 16 :=
    Nat.mul_le_mul_right _ (by unfold nsIdx38; omega)
  have tz : t * zz38 n ≤ 35 * zz38 n := Nat.mul_le_mul_right _ (by omega)
  have hi : (nsIdx38 n t g + 1) * zz38 n ^ 16 ≤ (36 * zz38 n + 1) * zz38 n ^ 16 :=
    Nat.mul_le_mul_right _ (by unfold nsIdx38; omega)
  have e : (nsIdx38 n t g + 1) * zz38 n ^ 16 = nsIdx38 n t g * zz38 n ^ 16 + zz38 n ^ 16 := by
    ring
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have e38 : segBase n wsSeg38 = 38 * seg n := rfl
  refine ⟨by omega, by omega, by omega⟩

public theorem reg38_in_ns (hn : 32 ≤ n) {t g r : ℕ} (hr : r < 3) :
    nsBase38 n t g ≤ regBase38 n t g r ∧
      regBase38 n t g r + regSize38 n r ≤ nsBase38 n t g + stride38 n := by
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, h3, -⟩ := zpow38 z
  have s := regSize38_le hn r
  have rr : r * regStride38 n ≤ 2 * regStride38 n := Nat.mul_le_mul_right _ (by omega)
  unfold regBase38
  unfold regStride38 stride38 at *
  omega

public theorem inReg38_arena (hn : 32 ≤ n) {t g r a : ℕ} (v : ValidReg38 n t g r)
    (h : InReg38 n t g r a) :
    segBase n arenaSeg38 + stride38 n ≤ a ∧ a < segBase n wsSeg38 ∧ a < 2 ^ wordWidth 96 n ∧
      ¬ InHeader38 n a ∧ ¬ InWs38 n a := by
  obtain ⟨ht, hg, hr⟩ := v
  obtain ⟨b1, b2, b3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨r1, r2⟩ := reg38_in_ns hn (t := t) (g := g) hr
  obtain ⟨-, e38, -, big, -⟩ := seg38_facts n
  unfold InReg38 at h
  unfold InHeader38 InWs38 wsBase38
  omega

public theorem inReg38_unique (hn : 32 ≤ n) {t g r t' g' r' a : ℕ} (v : ValidReg38 n t g r)
    (v' : ValidReg38 n t' g' r') (h : InReg38 n t g r a) (h' : InReg38 n t' g' r' a) :
    t = t' ∧ g = g' ∧ r = r' := by
  obtain ⟨ht, hg, hr⟩ := v
  obtain ⟨ht', hg', hr'⟩ := v'
  obtain ⟨r1, r2⟩ := reg38_in_ns hn (t := t) (g := g) hr
  obtain ⟨r1', r2'⟩ := reg38_in_ns hn (t := t') (g := g') hr'
  have hidx : nsIdx38 n t g = nsIdx38 n t' g' := by
    rcases lt_trichotomy (nsIdx38 n t g) (nsIdx38 n t' g') with c | c | c
    · have := nsBase38_le_of_lt c
      unfold InReg38 at h h'
      omega
    · exact c
    · have := nsBase38_le_of_lt c
      unfold InReg38 at h h'
      omega
  obtain ⟨rfl, rfl⟩ := nsIdx38_inj hg hg' hidx
  refine ⟨rfl, rfl, ?_⟩
  have s := regSize38_le hn r
  have s' := regSize38_le hn r'
  unfold InReg38 regBase38 at h h'
  interval_cases r <;> interval_cases r' <;> omega

public theorem inReg38_disjoint (hn : 32 ≤ n) {t g r t' g' r' a : ℕ} (v : ValidReg38 n t g r)
    (v' : ValidReg38 n t' g' r') (ne : (t, g, r) ≠ (t', g', r')) (h : InReg38 n t g r a) :
    ¬ InReg38 n t' g' r' a := fun h' ↦ by
  obtain ⟨rfl, rfl, rfl⟩ := inReg38_unique hn v v' h h'
  exact ne rfl

public theorem ws38_fit (hn : 32 ≤ n) :
    (∀ a, InWs38 n a → a < 2 ^ wordWidth 96 n ∧ ¬ (segBase n arenaSeg38 ≤ a ∧
      a < segBase n wsSeg38)) ∧
    ∀ c k, c ≤ zz38 n → k ≤ 87 → c * zz38 n ^ k ≤ seg n := by
  obtain ⟨z, -, -, hs, -⟩ := zz38_facts hn
  obtain ⟨-, e38, e39, big, -⟩ := seg38_facts n
  refine ⟨fun a h ↦ ?_, fun c k hc hk ↦ ?_⟩
  · unfold InWs38 wsBase38 at h
    have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
    omega
  · calc c * zz38 n ^ k ≤ zz38 n * zz38 n ^ k := Nat.mul_le_mul_right _ hc
      _ = zz38 n ^ (k + 1) := by ring
      _ ≤ zz38 n ^ 88 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = seg n := hs.symm

public theorem trie38_layout (hn : 32 ≤ n) {t g j : ℕ} (ht : t < 36) (hg : g < zz38 n)
    (hj : j < 2) :
    trieCtl38 n t g j + 17 ≤ trieBase38 n t g j ∧
      trieBase38 n t g j + 4 * trieCap38 n < 2 ^ wordWidth 96 n ∧
      trieBase38 n t g j + 4 * trieCap38 n = regBase38 n t g j + regSize38 n j ∧
      1 ≤ trieCap38 n := by
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, -, -, p11⟩ := zpow38 z
  have hs : regSize38 n j = 32 + 4 * trieCap38 n := by
    unfold regSize38
    split_ifs with h2
    · omega
    · rfl
  obtain ⟨b1, b2, b3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨r1, r2⟩ := reg38_in_ns hn (t := t) (g := g) (r := j) (by omega)
  obtain ⟨-, e38, -, big, -⟩ := seg38_facts n
  unfold trieCtl38 trieBase38
  unfold trieCap38 at *
  refine ⟨by omega, by omega, by omega, p11⟩

end Layout

section Capacity
variable {n : ℕ}

public theorem trieCap38_room (hn : 32 ≤ n) {b I : ℕ} (hb : b ≤ wordWidth 96 n)
    (hI : I ≤ zz38 n ^ 6) : 1 + 4 * b * I ≤ trieCap38 n := by
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  rw [hw] at hb
  unfold trieCap38
  set Z := zz38 n
  set ℓ := Nat.clog 2 (n + 2)
  have p7 : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h1 : b * I ≤ (96 * ℓ) * Z ^ 6 := Nat.mul_le_mul hb hI
  have h2 : ℓ * Z ^ 6 ≤ Z * Z ^ 6 := Nat.mul_le_mul_right _ hl.le
  have e7 : Z * Z ^ 6 = Z ^ 7 := by ring
  have e96 : (96 * ℓ) * Z ^ 6 = 96 * (ℓ * Z ^ 6) := by ring
  have e4 : 4 * b * I = 4 * (b * I) := by ring
  have zz : 64 * 64 ≤ Z * Z := Nat.mul_le_mul z z
  have h3 : Z ^ 7 * (64 * 64) ≤ Z ^ 7 * (Z * Z) := Nat.mul_le_mul_left _ zz
  have h4 : Z ^ 7 * (Z * Z) ≤ Z ^ 11 := by
    calc Z ^ 7 * (Z * Z) = Z ^ 9 := by ring
      _ ≤ Z ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

public theorem trieCap38_call (hn : 32 ≤ n) {b I k cnt : ℕ} (hb : b ≤ wordWidth 96 n)
    (hI : I ≤ zz38 n ^ 6) (hk : k < I) (hcnt : cnt ≤ 1 + 4 * b * k) :
    cnt + 4 * b ≤ trieCap38 n := by
  have room := trieCap38_room hn hb hI
  have : 4 * b * (k + 1) ≤ 4 * b * I := Nat.mul_le_mul_left _ hk
  have e : 4 * b * (k + 1) = 4 * b * k + 4 * b := by ring
  omega

public theorem nsTrie38_lookupOrInsert_spec (hn : 32 ≤ n) {t g j b I k cnt pv : ℕ}
    {F : Key → Option ℕ} {m : Mem (wordWidth 96 n)} {key : Key}
    (ht : t < 36) (hg : g < zz38 n) (hj : j < 2)
    (hb : b ≤ wordWidth 96 n) (hI : I ≤ zz38 n ^ 6) (hk : k < I)
    (rep : TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m F cnt)
    (hcnt : cnt ≤ 1 + 4 * b * k) (hkey : InRange b key) (hpv : pv < 2 ^ wordWidth 96 n)
    (k1 : Holds m (trieCtl38 n t g j) key.1) (k2 : Holds m (trieCtl38 n t g j + 1) key.2.1)
    (k3 : Holds m (trieCtl38 n t g j + 2) key.2.2.1)
    (k4 : Holds m (trieCtl38 n t g j + 3) key.2.2.2)
    (pvCell : Holds m (trieCtl38 n t g j + 4) pv) :
    MemSpec (trieLookupOrInsert b (trieBase38 n t g j) (trieCtl38 n t g j)) m fun c m' ↦ ∃ cnt',
      Holds m' (trieCtl38 n t g j + 5) (if (F key).isSome then 1 else 0) ∧
      Holds m' (trieCtl38 n t g j + 6) ((F key).getD pv) ∧
      TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m'
        (Function.update F key (some ((F key).getD pv))) cnt' ∧
      cnt' ≤ 1 + 4 * b * (k + 1) ∧ cnt' ≤ trieCap38 n ∧
      FrameOn (InReg38 n t g j) m m' ∧ c ≤ 348 * b + 81 := by
  obtain ⟨lay, capFit, hEnd, -⟩ := trie38_layout hn ht hg hj
  have capOK := trieCap38_call hn hb hI hk hcnt
  refine MemSpec.mono (trieLookupOrInsert_spec rep lay capOK capFit hb hkey hpv k1 k2 k3 k4
    pvCell) ?_
  rintro c m' ⟨cnt', h5, h6, hr, -, hhi, -, hs, hkp, hc⟩
  have e : 4 * b * (k + 1) = 4 * b * k + 4 * b := by ring
  have eC : trieCtl38 n t g j = regBase38 n t g j := rfl
  have eB : trieBase38 n t g j = regBase38 n t g j + 32 := rfl
  refine ⟨cnt', h5, h6, hr, by omega, by omega, fun i hi hnot ↦ ?_, hc⟩
  unfold InReg38 at hnot
  by_cases lo : i < trieCtl38 n t g j + 5
  · exact hs i hi (Nat.zero_le _) lo
  · exact hkp i hi (by omega) (Or.inr (by omega))

public theorem nsTrie38_init_spec (hn : 32 ≤ n) {t g j b : ℕ} {m : Mem (wordWidth 96 n)}
    (ht : t < 36) (hg : g < zz38 n) (hj : j < 2) :
    MemSpec (trieInit (trieBase38 n t g j) (trieCtl38 n t g j)) m fun c m' ↦
      TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m' (fun _ ↦ none) 1 ∧
      FrameOn (InReg38 n t g j) m m' ∧ c = 15 := by
  obtain ⟨lay, capFit, hEnd, p⟩ := trie38_layout hn ht hg hj
  refine MemSpec.mono (trieInit_spec (b := b) (by omega) (by omega)) ?_
  rintro c m' ⟨hr, hs, hkp, hc⟩
  have eC : trieCtl38 n t g j = regBase38 n t g j := rfl
  have eB : trieBase38 n t g j = regBase38 n t g j + 32 := rfl
  refine ⟨hr, fun i hi hnot ↦ ?_, hc⟩
  unfold InReg38 at hnot
  by_cases lo : i < trieCtl38 n t g j + 7
  · exact hs i hi (Nat.zero_le _) lo
  · exact hkp i hi (by omega) (Or.inr (by omega))

public theorem trieRep38_frame (hn : 32 ≤ n) {t g j b cnt : ℕ} {F : Key → Option ℕ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (ht : t < 36) (hg : g < zz38 n) (hj : j < 2)
    (rep : TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m F cnt)
    (hcap : cnt ≤ trieCap38 n) (f : FrameOn W m m') (hW : ∀ a, InReg38 n t g j a → ¬ W a) :
    TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m' F cnt := by
  obtain ⟨lay, capFit, hEnd, -⟩ := trie38_layout hn ht hg hj
  have eC : trieCtl38 n t g j = regBase38 n t g j := rfl
  have eB : trieBase38 n t g j = regBase38 n t g j + 32 := rfl
  have keep : ∀ a, regBase38 n t g j ≤ a → a < regBase38 n t g j + regSize38 n j →
      m' (BitVec.ofNat (wordWidth 96 n) a) = m (BitVec.ofNat (wordWidth 96 n) a) :=
    fun a h1 h2 ↦ f a (by omega) (hW a ⟨h1, h2⟩)
  obtain ⟨hcur, N, cells⟩ := rep
  exact ⟨(keep _ (by omega) (by omega)).trans hcur,
    N, cells.congr fun a h1 h2 ↦ keep a (by omega) (by omega)⟩

public theorem trieRep38_other (hn : 32 ≤ n) {t g j t' g' r' b cnt : ℕ} {F : Key → Option ℕ}
    {m m' : Mem (wordWidth 96 n)} (ht : t < 36) (hg : g < zz38 n) (hj : j < 2)
    (v' : ValidReg38 n t' g' r') (ne : (t, g, j) ≠ (t', g', r'))
    (rep : TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m F cnt)
    (hcap : cnt ≤ trieCap38 n) (f : FrameOn (InReg38 n t' g' r') m m') :
    TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m' F cnt :=
  trieRep38_frame hn ht hg hj rep hcap f fun _ h ↦
    inReg38_disjoint hn ⟨ht, hg, by omega⟩ v' ne h

@[expose] public def keyBits38 (n : ℕ) : ℕ := 7 * Nat.clog 2 (n + 2)

public theorem ident38_fit (hn : 32 ≤ n) {t g id idc I R f : ℕ}
    (hid : id < idc) (hidc : idc ≤ I + R) (hI : I ≤ zz38 n ^ 6) (hR : R ≤ zz38 n ^ 6)
    (hf : f < invRec38) :
    keyBits38 n ≤ wordWidth 96 n ∧ 2 ^ keyBits38 n = zz38 n ^ 7 ∧ id < 2 ^ keyBits38 n ∧
      id < 2 ^ wordWidth 96 n ∧ InReg38 n t g 2 (invBase38 n t g + invRec38 * id + f) := by
  obtain ⟨z, -, -, -, hw, -⟩ := zz38_facts hn
  have kb : 2 ^ keyBits38 n = zz38 n ^ 7 := by
    unfold keyBits38 zz38
    rw [← pow_mul, mul_comm]
  have kw : keyBits38 n ≤ wordWidth 96 n := by rw [hw]; unfold keyBits38; omega
  have e7 : zz38 n ^ 7 = zz38 n ^ 6 * zz38 n := pow_succ _ 6
  have m16 : zz38 n ^ 6 * 16 ≤ zz38 n ^ 6 * zz38 n := Nat.mul_le_mul_left _ (by omega)
  have lt7 : id < zz38 n ^ 7 := by omega
  refine ⟨kw, kb, kb ▸ lt7, ?_, ?_⟩
  · exact lt_of_lt_of_le (kb ▸ lt7) (Nat.pow_le_pow_right (by norm_num) kw)
  · have hs : regSize38 n 2 = zz38 n ^ 7 := by simp [regSize38, invCap38]
    unfold InReg38 invBase38
    unfold invRec38 at *
    rw [hs]
    omega

end Capacity

@[expose] public def visitBound38 (Z H : ℕ) : ℕ := 4 * Z ^ 2 * (1 + 2 * H) + Z * (2 * Z - 1)

public theorem visitBound38_le {Z H : ℕ} (hH : H < Z) :
    visitBound38 Z H ≤ 8 * Z ^ 3 ∧ visitBound38 Z H ≤ 14 * Z ^ 3 := by
  have e1 : 4 * Z ^ 2 * (1 + 2 * H) = 4 * Z ^ 2 + 8 * (H * Z ^ 2) := by ring
  have e2 : Z ^ 3 = Z * Z ^ 2 := by ring
  have h1 : (H + 1) * Z ^ 2 ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ hH
  have e3 : (H + 1) * Z ^ 2 = H * Z ^ 2 + Z ^ 2 := by ring
  have h2 : Z * (2 * Z - 1) ≤ Z * (2 * Z) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have e4 : Z * (2 * Z) = 2 * Z ^ 2 := by ring
  unfold visitBound38
  omega

public theorem runs38_le {Z : ℕ} (rows : List ℕ) (hlen : rows.length ≤ Z)
    (hrow : ∀ x ∈ rows, x ≤ Z) : rows.sum ≤ Z * Z := by
  have := List.sum_le_length_nsmul rows Z hrow
  rw [smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hlen)

public theorem visits38_le {Z H ev roots visits : ℕ} (rowsA rowsB : List ℕ)
    (hA : rowsA.length ≤ Z) (hA' : ∀ x ∈ rowsA, x ≤ Z)
    (hB : rowsB.length ≤ Z) (hB' : ∀ x ∈ rowsB, x ≤ Z)
    (hev : ev ≤ 2 * rowsA.sum + 2 * rowsB.sum) (hroots : roots ≤ Z)
    (hvis : visits ≤ ev * (1 + 2 * H) + roots * (2 * Z - 1)) :
    visits ≤ visitBound38 Z H := by
  have sA := runs38_le rowsA hA hA'
  have sB := runs38_le rowsB hB hB'
  have hev' : ev ≤ 4 * Z ^ 2 := by rw [pow_two]; omega
  have m1 : ev * (1 + 2 * H) ≤ 4 * Z ^ 2 * (1 + 2 * H) := Nat.mul_le_mul_right _ hev'
  have m2 : roots * (2 * Z - 1) ≤ Z * (2 * Z - 1) := Nat.mul_le_mul_right _ hroots
  unfold visitBound38
  omega

public theorem lifetime38_lt {Z A V I : ℕ} (hZ : 16 ≤ Z) (hA : A ≤ 5 * Z + 1)
    (hV : V ≤ 14 * Z ^ 3) (hI : I ≤ A * V) : I < Z ^ 6 := by
  have h1 : A * V ≤ (5 * Z + 1) * (14 * Z ^ 3) := Nat.mul_le_mul hA hV
  have e1 : (5 * Z + 1) * (14 * Z ^ 3) = (70 * Z + 14) * Z ^ 3 := by ring
  have e6 : Z ^ 6 = Z ^ 3 * Z ^ 3 := by ring
  have e3 : Z ^ 3 = Z * Z ^ 2 := by ring
  have z2 : 16 * 16 ≤ Z ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hZ hZ
  have z3 : Z * 256 ≤ Z * Z ^ 2 := Nat.mul_le_mul_left _ z2
  have c : 70 * Z + 14 < Z ^ 3 := by omega
  have pos : 0 < Z ^ 3 := by positivity
  have h2 : (70 * Z + 14) * Z ^ 3 < Z ^ 3 * Z ^ 3 := Nat.mul_lt_mul_of_pos_right c pos
  omega

public theorem lifetime38_main {n A Δ V I : ℕ} (hn : 32 ≤ n) (hA : A ≤ 5 * Δ + 1) (hΔ : Δ ≤ n)
    (hV : V ≤ visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (hI : I ≤ A * V) :
    I < zz38 n ^ 6 := by
  obtain ⟨z, hl, hnz, -⟩ := zz38_facts hn
  exact lifetime38_lt (by omega) (by omega) (hV.trans (visitBound38_le hl).2) hI

section Disjoint037
variable {n : ℕ}

public theorem arena38_not_037 {a : ℕ} (h : segBase n arenaSeg38 ≤ a) :
    ¬ loop31Writes n a ∧ ¬ round31Writes n a ∧
      (∀ j p c, p < seg n → ¬ piece31Writes n j p c a) ∧ ¬ type31Writes n a ∧
      (∀ dst, ¬ conv31Writes n dst a) ∧ (∀ dst, ¬ BeyondImp037MaskedConv.mcMidW n dst a) ∧
      ¬ mn31W n a := by
  have low := low_le_seg n
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  have e28 : segBase n 28 = 28 * seg n := rfl
  have e37' : segBase n 37 = 37 * seg n := rfl
  have d1 : low74Dir = 192 := rfl
  have d2 : dir74Ans = 208 := rfl
  have d3 : cstackBase = 256 := rfl
  have nl : ¬ loop31Writes n a := by
    unfold loop31Writes
    omega
  have nr : ¬ round31Writes n a := fun hr ↦ nl (round31Writes_sub_loop n a hr)
  have np : ∀ j p c, p < seg n → ¬ piece31Writes n j p c a :=
    fun j p c hp hq ↦ nr (piece31Writes_sub_round n j p c a hp hq)
  have hs0 : 0 < seg n := by omega
  have nt : ¬ type31Writes n a := fun ht ↦ np 0 0 0 hs0 (type31Writes_sub_piece n 0 0 0 a ht)
  have nc : ∀ dst, ¬ conv31Writes n dst a := fun dst hc ↦ nt (conv31Writes_sub_type n dst a hc)
  refine ⟨nl, nr, np, nt, nc, fun dst hm ↦ nc dst (BeyondImp037MaskedConv.mcMidW_sub dst hm), ?_⟩
  unfold mn31W
  omega

public theorem reg38_ws38_not_037 (hn : 32 ≤ n) {a : ℕ}
    (h : (∃ t g r, ValidReg38 n t g r ∧ InReg38 n t g r a) ∨ InWs38 n a) :
    ¬ loop31Writes n a ∧ ¬ round31Writes n a ∧ ¬ mn31W n a := by
  have lo : segBase n arenaSeg38 ≤ a := by
    rcases h with ⟨t, g, r, v, hr⟩ | hw
    · have := (inReg38_arena hn v hr).1
      omega
    · unfold InWs38 wsBase38 at hw
      have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
      have e38 : segBase n wsSeg38 = 38 * seg n := rfl
      omega
  obtain ⟨nl, nr, -, -, -, -, nm⟩ := arena38_not_037 lo
  exact ⟨nl, nr, nm⟩

public theorem trieRep38_loop31 (hn : 32 ≤ n) {t g j b cnt : ℕ} {F : Key → Option ℕ}
    {m m' : Mem (wordWidth 96 n)} (ht : t < 36) (hg : g < zz38 n) (hj : j < 2)
    (rep : TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m F cnt)
    (hcap : cnt ≤ trieCap38 n) (f : FrameOn (loop31Writes n) m m') :
    TrieRep b (trieBase38 n t g j) (trieCtl38 n t g j) m' F cnt :=
  trieRep38_frame hn ht hg hj rep hcap f fun _ h ↦
    (reg38_ws38_not_037 hn (Or.inl ⟨t, g, j, ⟨ht, hg, by omega⟩, h⟩)).1

end Disjoint037

end BeyondImp038Arena

#print axioms BeyondImp038Arena.zz38_facts
#print axioms BeyondImp038Arena.zpow38
#print axioms BeyondImp038Arena.seg38_facts
#print axioms BeyondImp038Arena.regSize38_le
#print axioms BeyondImp038Arena.nsIdx38_inj
#print axioms BeyondImp038Arena.nsBase38_le_of_lt
#print axioms BeyondImp038Arena.nsBase38_bounds
#print axioms BeyondImp038Arena.reg38_in_ns
#print axioms BeyondImp038Arena.inReg38_arena
#print axioms BeyondImp038Arena.inReg38_unique
#print axioms BeyondImp038Arena.inReg38_disjoint
#print axioms BeyondImp038Arena.ws38_fit
#print axioms BeyondImp038Arena.trie38_layout
#print axioms BeyondImp038Arena.trieCap38_room
#print axioms BeyondImp038Arena.trieCap38_call
#print axioms BeyondImp038Arena.nsTrie38_lookupOrInsert_spec
#print axioms BeyondImp038Arena.nsTrie38_init_spec
#print axioms BeyondImp038Arena.trieRep38_frame
#print axioms BeyondImp038Arena.trieRep38_other
#print axioms BeyondImp038Arena.ident38_fit
#print axioms BeyondImp038Arena.visitBound38_le
#print axioms BeyondImp038Arena.runs38_le
#print axioms BeyondImp038Arena.visits38_le
#print axioms BeyondImp038Arena.lifetime38_lt
#print axioms BeyondImp038Arena.lifetime38_main
#print axioms BeyondImp038Arena.arena38_not_037
#print axioms BeyondImp038Arena.reg38_ws38_not_037
#print axioms BeyondImp038Arena.trieRep38_loop31
