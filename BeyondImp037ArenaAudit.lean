module

public import BeyondImp037TreeBuildAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Arena

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath BeyondImp037PairRank
  BeyondImp033Conv BeyondImp037Level BeyondImp037TreeBuild

@[expose] public def tcW (W0 S h : ℕ) : ℕ := if h % 2 = 0 then W0 else W0 + S

public theorem tcW_cases (W0 S h : ℕ) :
    (tcW W0 S h = W0 ∧ tcW W0 S (h + 1) = W0 + S) ∨
      (tcW W0 S h = W0 + S ∧ tcW W0 S (h + 1) = W0) := by
  unfold tcW; split_ifs <;> omega

public theorem tcW_add_two (W0 S h : ℕ) : tcW W0 S (h + 2) = tcW W0 S h := by
  unfold tcW; split_ifs <;> omega

public theorem tcW_zero (W0 S : ℕ) : tcW W0 S 0 = W0 := by simp [tcW]

public theorem tcW_one (W0 S : ℕ) : tcW W0 S 1 = W0 + S := by simp [tcW]

@[expose] public def arenaSz (R : ℕ → List (ℕ × ℕ)) (H h0 : ℕ) : ℕ :=
  ∑ h ∈ range h0, (dictAt R H h).card

public theorem arenaSz_zero (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : arenaSz R H 0 = 0 := by
  simp [arenaSz]

public theorem arenaSz_succ (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) :
    arenaSz R H (h + 1) = arenaSz R H h + (dictAt R H h).card := by
  simp [arenaSz, sum_range_succ]

public theorem arenaSz_mono (R : ℕ → List (ℕ × ℕ)) (H : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    arenaSz R H h ≤ arenaSz R H h' :=
  sum_le_sum_of_subset (range_mono hh)

public theorem dictAt_card_le_next (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) :
    (dictAt R H h).card ≤ 1 + ∑ k ∈ range (2 ^ (H - (h + 1))), (lvl R H (h + 1) k).length := by
  unfold dictAt dict
  refine (card_insert_le _ _).trans ?_
  have hb := card_biUnion_le (s := range (2 ^ (H - (h + 1))))
    (t := fun k ↦ ((pairEv (lvl R H h) k).map Prod.snd).toFinset)
  have hl : ∀ k, ((pairEv (lvl R H h) k).map Prod.snd).toFinset.card ≤ (lvl R H (h + 1) k).length :=
    fun k ↦ by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, lvl_succ, relabel, List.length_map]
  have := sum_le_sum fun k (_ : k ∈ range (2 ^ (H - (h + 1)))) ↦ hl k
  omega

public theorem arenaSz_le_tree (R : ℕ → List (ℕ × ℕ)) (H : ℕ) :
    arenaSz R H H ≤ H + treeRecords R H := by
  have h1 : arenaSz R H H ≤ ∑ h ∈ range H,
      (1 + ∑ k ∈ range (2 ^ (H - (h + 1))), (lvl R H (h + 1) k).length) :=
    sum_le_sum fun h _ ↦ dictAt_card_le_next R H h
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h1
  have h2 : treeRecords R H = ∑ h ∈ range H,
      ∑ k ∈ range (2 ^ (H - (h + 1))), (lvl R H (h + 1) k).length +
        ∑ k ∈ range (2 ^ (H - 0)), (lvl R H 0 k).length := by
    unfold treeRecords
    exact sum_range_succ' (fun h ↦ ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length) H
  omega

public theorem arenaSz_le_Ls {R : ℕ → List (ℕ × ℕ)} {m H : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) : arenaSz R H H ≤ H * (1 + 2 * Ls R m) := by
  have : arenaSz R H H ≤ ∑ h ∈ range H, (1 + 2 * Ls R m) :=
    sum_le_sum fun h hh ↦ dictAt_card_le hpad hm (by simp at hh; omega)
  simpa [sum_const, card_range, smul_eq_mul] using this

public theorem arenaSz_lt {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {N : ℕ}
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (H : ℕ) : arenaSz R H H < H + 2 ^ (H + 1) * (N + 1) := by
  have := arenaSz_le_tree R H
  have := treeRecords_lt hR hN H
  omega

public theorem tc_footprint {DIR ET EI HS HL W0 AR cap M H L A : ℕ}
    (e1 : ET = DIR + 2 * H) (e2 : EI = ET + 2 * L) (e3 : HS = EI + 2 * L) (e4 : HL = HS + M)
    (e5 : W0 = HL + M) (e6 : AR = W0 + 2 * tbS cap M) :
    AR + 2 * A - DIR = 2 * H + (4 * L + 2 * M) + 2 * (11 * cap + 2 * M + 6) + 2 * A := by
  unfold tbS at e6; omega

@[expose] public def ArenaC37 {w : ℕ} (m : Mem w) (DIR AR : ℕ) (R : ℕ → List (ℕ × ℕ))
    (H h0 : ℕ) : Prop :=
  ∀ h, h < h0 → Holds m (DIR + 2 * h) (AR + 2 * arenaSz R H h) ∧
    Holds m (DIR + 2 * h + 1) (AR + 2 * arenaSz R H h + (dictAt R H h).card) ∧
    ∀ c, c < (dictAt R H h).card →
      Holds m (AR + 2 * arenaSz R H h + c) (unrk (dictAt R H h) c).1 ∧
      Holds m (AR + 2 * arenaSz R H h + (dictAt R H h).card + c) (unrk (dictAt R H h) c).2

public theorem ArenaC37.arenaOk {w : ℕ} {m : Mem w} {DIR AR : ℕ} {R : ℕ → List (ℕ × ℕ)} {H : ℕ}
    (h : ArenaC37 m DIR AR R H H) : ArenaOk37 m DIR R H :=
  fun h' hh ↦ ⟨AR + 2 * arenaSz R H h', AR + 2 * arenaSz R H h' + (dictAt R H h').card,
    (h h' hh).1, (h h' hh).2.1, (h h' hh).2.2⟩

public theorem ArenaC37.congr {w : ℕ} {DIR AR H h0 : ℕ} {R : ℕ → List (ℕ × ℕ)} {m m' : Mem w}
    (h : ArenaC37 m DIR AR R H h0) (fits : AR + 2 * arenaSz R H h0 ≤ 2 ^ w)
    (fd : DIR + 2 * h0 ≤ 2 ^ w)
    (agree : ∀ x, x < 2 ^ w → (DIR ≤ x ∧ x < DIR + 2 * h0) ∨
      (AR ≤ x ∧ x < AR + 2 * arenaSz R H h0) → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) :
    ArenaC37 m' DIR AR R H h0 := by
  intro h' hh
  obtain ⟨a, b, c⟩ := h h' hh
  have hs := arenaSz_succ R H h'
  have hm := arenaSz_mono R H (show h' + 1 ≤ h0 by omega)
  refine ⟨(agree _ (by omega) (Or.inl ⟨by omega, by omega⟩)).trans a,
    (agree _ (by omega) (Or.inl ⟨by omega, by omega⟩)).trans b, fun x hx ↦ ?_⟩
  obtain ⟨c1, c2⟩ := c x hx
  exact ⟨(agree _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans c1,
    (agree _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans c2⟩

@[expose] public def arenaCopy37 (X K S1 S2 D : ℕ) : Stmt :=
  .seq (copyWordCell K X)
  (.seq (copyWordCell S1 (X + 1))
  (.seq (copyWordCell D (X + 2))
  (.seq (moveWordsUp X)
  (.seq (copyWordCell K X)
  (.seq (copyWordCell S2 (X + 1))
  (.seq (bumpCell (X + 2) D K 1) (moveWordsUp X)))))))

@[expose] public def tcTail37 (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 99) (C + 87) 0)
  (.seq (bumpCell (C + 4) (C + 99) (C + 57) 1)
  (.seq (storeWordDeref (C + 4) (C + 87) 1)
  (.seq (addConstCell (C + 87) (C + 87) 2)
  (.seq (bumpCell (C + 99) (C + 4) (C + 57) 1)
  (.seq (copyWordCell (C + 82) (C + 78))
  (.seq (copyWordCell (C + 94) (C + 79))
  (.seq (copyWordCell (C + 88) (C + 80))
  (.seq (copyWordCell (C + 89) (C + 81))
  (.seq (copyWordCell (C + 82) (C + 4))
  (.seq (copyWordCell (C + 98) (C + 82))
  (.seq (copyWordCell (C + 4) (C + 98))
  (.seq (halveCell (C + 77) (C + 77)) (subConstCell (C + 76) (C + 76) 1)))))))))))))

@[expose] public def tcStep37 (C : ℕ) : Stmt :=
  .seq (tbPtrs37 C) (.seq (tbLoad37 C) (.seq (level37 C)
    (.seq (arenaCopy37 C (C + 57) (C + 96) (C + 97) (C + 99)) (tcTail37 C))))

@[expose] public def treeBuild37c (C : ℕ) : Stmt :=
  .seq (tbInit37 C) (.seq (leaf37 C) (whileCell (C + 76) (tcStep37 C)))

section Pieces

variable {w : ℕ}

private theorem hw {m : Mem w} {X A B : ℕ} (h : Holds m X A) (e : A = B) : Holds m X B := e ▸ h

public theorem arenaCopy37_spec {X K S1 S2 D k s1 s2 d : ℕ} {a b : ℕ → ℕ} {mm : Mem w}
    (hK : X + 4 ≤ K) (hS1 : X + 4 ≤ S1) (hS2 : X + 4 ≤ S2) (hD : X + 4 ≤ D)
    (uK : K < d) (uS1 : S1 < d) (uS2 : S2 < d) (uD : D < d) (hs1 : X + 4 ≤ s1) (hs2 : X + 4 ≤ s2)
    (l1 : s1 + k ≤ d) (l2 : s2 + k ≤ d) (fits : d + 2 * k < 2 ^ w)
    (dK : Holds mm K k) (d1 : Holds mm S1 s1) (d2 : Holds mm S2 s2) (dD : Holds mm D d)
    (va : ∀ j, j < k → Holds mm (s1 + j) (a j)) (vb : ∀ j, j < k → Holds mm (s2 + j) (b j)) :
    MemSpec (arenaCopy37 X K S1 S2 D) mm fun c m' ↦
      (∀ j, j < k → Holds m' (d + j) (a j) ∧ Holds m' (d + k + j) (b j)) ∧
      Keeps (X + 4) d (d + 2 * k) mm m' ∧ Same 0 X mm m' ∧ c ≤ 72 * k + 66 := by
  unfold arenaCopy37
  mstep copyWordCell_spec (dst := X) dK
  mstep copyWordCell_spec (dst := X + 1) (by cell_read)
  mstep copyWordCell_spec (dst := X + 2) (by cell_read)
  refine MemSpec.bind (moveWordsUp_spec (C := X) (src := s1) (dst := d) (len := k)
    (v := fun j ↦ BitVec.ofNat w (a j)) (by omega) (by omega) (by omega) (by cell_read)
    (by cell_read) (by cell_read) (fun j hj ↦ by have := va j hj; cell_read)) ?_
  rintro c₁ m₁ ⟨o1, k1, s1', hc₁⟩
  have rd : ∀ x v, X + 4 ≤ x → x < d → Holds mm x v → Holds m₁ x v := fun x v h1 h2 hv ↦ by
    unfold Holds
    rw [k1.read (by omega) h1 (Or.inl h2)]
    cell_read
  mstep copyWordCell_spec (dst := X) (rd _ _ hK uK dK)
  mstep copyWordCell_spec (dst := X + 1) (by have := rd _ _ hS2 uS2 d2; cell_read)
  mstep bumpCell_spec (dst := X + 2) (mult := 1) (by have := rd _ _ hD uD dD; cell_read)
    (by have := rd _ _ hK uK dK; cell_read)
  refine MemSpec.mono (moveWordsUp_spec (C := X) (src := s2) (dst := d + k) (len := k)
    (v := fun j ↦ BitVec.ofNat w (b j)) (by omega) (by omega) (by omega) (by cell_read)
    (by cell_read) (by cell_read)
    (fun j hj ↦ by have := rd _ _ (by omega) (by omega) (vb j hj); cell_read)) ?_
  rintro c₂ m₂ ⟨o2, k2, s2', hc₂⟩
  refine ⟨fun j hj ↦ ⟨?_, o2 j hj⟩, ?_, ?_, by omega⟩
  · unfold Holds
    rw [k2.read (by omega) (by omega) (Or.inl (by omega))]
    have := o1 j hj
    cell_read
  · have a1 : Keeps (X + 4) d (d + 2 * k) mm m₁ :=
      Keeps.trans (by keeps_chain) (k1.mono le_rfl le_rfl (by omega))
    exact Keeps.trans (by keeps_chain) (k2.mono le_rfl (by omega) (by omega))
  · have b1 : Same 0 X mm m₁ := Same.trans (by same_chain) s1'
    exact Same.trans (by same_chain) s2'

public theorem tcTail37_spec {C p q cur b b' Jb HSp HLp K i : ℕ} {mm : Mem w}
    (fits : C + 100 < 2 ^ w) (hp : C + 100 ≤ p) (pf : p + 2 < 2 ^ w) (hK : K < 2 ^ w)
    (d57 : Holds mm (C + 57) q) (d76 : Holds mm (C + 76) (i + 1)) (d77 : Holds mm (C + 77) K)
    (d82 : Holds mm (C + 82) b) (d87 : Holds mm (C + 87) p) (d88 : Holds mm (C + 88) HSp)
    (d89 : Holds mm (C + 89) HLp) (d94 : Holds mm (C + 94) Jb) (d98 : Holds mm (C + 98) b')
    (d99 : Holds mm (C + 99) cur) :
    MemSpec (tcTail37 C) mm fun c m' ↦
      Holds m' p cur ∧ Holds m' (p + 1) (cur + q) ∧ Holds m' (C + 87) (p + 2) ∧
      Holds m' (C + 99) (cur + q + q) ∧ Holds m' (C + 78) b ∧ Holds m' (C + 79) Jb ∧
      Holds m' (C + 80) HSp ∧ Holds m' (C + 81) HLp ∧ Holds m' (C + 82) b' ∧
      Holds m' (C + 98) b ∧ Holds m' (C + 77) (K / 2) ∧ Holds m' (C + 76) i ∧
      Same (C + 83) (C + 87) mm m' ∧ Same 0 (C + 4) mm m' ∧
      Keeps (C + 100) p (p + 2) mm m' ∧ c = 76 := by
  unfold tcTail37
  mstep storeWordDeref_spec (p := p) (off := 0) d99 d87
  mstep bumpCell_spec (dst := C + 4) (mult := 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 87) (by cell_read)
  mstep bumpCell_spec (dst := C + 99) (mult := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := C + 78) (by cell_read)
  mstep copyWordCell_spec (dst := C + 79) (by cell_read)
  mstep copyWordCell_spec (dst := C + 80) (by cell_read)
  mstep copyWordCell_spec (dst := C + 81) (by cell_read)
  mstep copyWordCell_spec (dst := C + 4) (by cell_read)
  mstep copyWordCell_spec (dst := C + 82) (by cell_read)
  mstep copyWordCell_spec (dst := C + 98) (by cell_read)
  mstep halveCell_spec (dst := C + 77) (by cell_read)
  mlast subConstCell_spec (dst := C + 76) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds, show i + 1 - 1 = i by omega], by same_chain, by same_chain,
    by keeps_chain, rfl⟩

end Pieces

section Loop

variable {w : ℕ}

private theorem hw' {m : Mem w} {X A B : ℕ} (h : Holds m X A) (e : A = B) : Holds m X B := e ▸ h

@[expose] public def TcState (C DIR W0 AR cap M U Rd H : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (h : ℕ) (mm : Mem w) : Prop :=
  Holds mm (C + 77) (2 ^ (H - h) / 2) ∧ Holds mm (C + 82) (tcW W0 (tbS cap M) h) ∧
  Holds mm (C + 98) (tcW W0 (tbS cap M) (h + 1)) ∧
  Holds mm (C + 83) cap ∧ Holds mm (C + 84) M ∧ Holds mm (C + 85) U ∧ Holds mm (C + 86) Rd ∧
  Holds mm (C + 87) (DIR + 2 * h) ∧ Holds mm (C + 99) (AR + 2 * arenaSz R H h) ∧
  (∃ ET EI HS HL Ein lo hi : ℕ, ∃ s : ℕ → ℕ,
    Holds mm (C + 78) ET ∧ Holds mm (C + 79) EI ∧ Holds mm (C + 80) HS ∧ Holds mm (C + 81) HL ∧
    DIR + 2 * H ≤ lo ∧ lo ≤ ET ∧ ET + Ein ≤ hi ∧ lo ≤ EI ∧ EI + Ein ≤ hi ∧ lo ≤ HS ∧
    HS + 2 ^ (H - h) ≤ hi ∧ lo ≤ HL ∧ HL + 2 ^ (H - h) ≤ hi ∧ hi ≤ AR ∧
    (hi ≤ tcW W0 (tbS cap M) h ∨ tcW W0 (tbS cap M) h + tbS cap M ≤ lo) ∧
    LvAt37 mm ET EI HS HL (2 ^ (H - h)) Ein (lvl R H h) s ∧
    (0 < h → ET = tcW W0 (tbS cap M) (h + 1) ∧
      EI = tcW W0 (tbS cap M) (h + 1) + 5 * cap + 2 * M + 6 ∧
      HL = tcW W0 (tbS cap M) (h + 1) + cap + M ∧ s 0 = 1)) ∧
  ArenaC37 mm DIR AR R H h ∧
  Keeps (C + 100) DIR (AR + 2 * arenaSz R H H) m0 mm ∧ Same 0 C m0 mm

@[expose] public def TcInv (C DIR W0 AR cap M U Rd H : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ H ∧ Holds mm (C + 76) i ∧ TcState C DIR W0 AR cap M U Rd H R m0 (H - i) mm

@[expose] public def tcStepCost (i E Rd : ℕ) : ℕ :=
  171 * 2 ^ i + (20 * E + 43) * Rd + 572 * E + 909

set_option maxHeartbeats 400000 in

public theorem tcStep_step {C DIR W0 AR cap M U Rd H m : ℕ} {R : ℕ → List (ℕ × ℕ)}
    {m0 mm : Mem w} {i : ℕ} (fits : AR + 2 * arenaSz R H H < 2 ^ w) (hC : C + 100 ≤ DIR)
    (hD : DIR + 2 * H ≤ W0) (hA : W0 + 2 * tbS cap M ≤ AR)
    (hM : M = 2 ^ H) (hcap : 2 * Ls R m + 1 ≤ cap) (hpad : ∀ t, m ≤ t → R t = [])
    (hm : m ≤ 2 ^ H) (hU : 0 < U)
    (vals : ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ x ∈ lvl R H h k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (2 * Ls R m + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (hI : TcInv C DIR W0 AR cap M U Rd H R m0 (i + 1) mm) :
    MemSpec (tcStep37 C) mm fun c m' ↦
      TcInv C DIR W0 AR cap M U Rd H R m0 i m' ∧ c ≤ tcStepCost i (2 * Ls R m) Rd := by
  obtain ⟨hiH, d76, d77, d82, d98, d83, d84, d85, d86, d87, d99, ⟨ET, EI, HS, HL, Ein, lo, hi, s,
    d78, d79, d80, d81, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, inp, -⟩, arena, kp, sp⟩ := hI
  obtain ⟨h, eh⟩ : ∃ h, H - (i + 1) = h := ⟨_, rfl⟩
  have e1 : H - h = i + 1 := by omega
  rw [eh] at d82 d98 d87 d99 l11 arena
  rw [eh, e1] at d77 l7 l9 inp
  have eK2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hdiv : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [eK2]; omega
  rw [hdiv] at d77
  have hKM : 2 ^ i ≤ M := hM ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS : tbS cap M = 11 * cap + 2 * M + 6 := rfl
  have hHi : H - (h + 1) = i := by omega
  have hE : lvE (lvl R H h) (2 ^ i) ≤ 2 * Ls R m := by
    have := lvE_lvl_le hpad hm (show h + 1 ≤ H by omega)
    rwa [hHi] at this
  have hcl := cat37_length_le (lvl R H h) (2 ^ i)
  have hKw : 2 ^ i < 2 ^ w := by omega

  have hcase := tcW_cases W0 (tbS cap M) h
  obtain ⟨b, hbdef⟩ : ∃ b, tcW W0 (tbS cap M) h = b := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', tcW W0 (tbS cap M) (h + 1) = b' := ⟨_, rfl⟩
  rw [hbdef, hb'def] at hcase
  rw [hbdef] at d82 l11
  rw [hb'def] at d98
  have hbb : W0 ≤ b ∧ b + (11 * cap + 2 * M + 6) ≤ AR ∧ W0 ≤ b' ∧
      b' + (11 * cap + 2 * M + 6) ≤ AR ∧
      (b + (11 * cap + 2 * M + 6) = b' ∨ b' + (11 * cap + 2 * M + 6) = b) := by
    rw [hS] at hcase hA; omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hbb

  have hq := arenaSz_succ R H h
  have hqH := arenaSz_mono R H (show h + 1 ≤ H by omega)
  have hqc : (dictAt R H h).card ≤ 1 + 2 * Ls R m := dictAt_card_le hpad hm (by omega)
  obtain ⟨cur, hcur⟩ : ∃ cur, AR + 2 * arenaSz R H h = cur := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, (dictAt R H h).card = q := ⟨_, rfl⟩
  rw [hcur] at d99
  rw [hqdef] at hq hqc
  have fC : C + 100 < 2 ^ w := by omega
  unfold tcStep37
  refine MemSpec.bind (tbPtrs37_spec fC d82 d83 d84) ?_
  rintro c₁ m₁ ⟨p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, sA, sB, rfl⟩
  refine MemSpec.bind (tbLoad37_spec fC (d77.of_same sA (by omega) (by omega) (by omega))
    (d78.of_same sA (by omega) (by omega) (by omega)) (d79.of_same sA (by omega) (by omega) (by omega))
    (d80.of_same sA (by omega) (by omega) (by omega)) (d81.of_same sA (by omega) (by omega) (by omega))
    (d82.of_same sA (by omega) (by omega) (by omega)) (d85.of_same sA (by omega) (by omega) (by omega))
    (d86.of_same sA (by omega) (by omega) (by omega)) p88 p89 p90 p91 p92 p93 p94 p95 p96 p97) ?_
  rintro c₂ m₂ ⟨q16, q17, q18, q19, q20, q22, q23, q24, q25, q26, q41, q44, q45, q46, q47, q54, q55,
    q56, sC, sD, rfl⟩
  have sm : Same lo hi mm m₂ := fun x fx _ _ ↦
    (sD.read fx (by omega) fx).trans (sB.read fx (by omega) fx)
  have inp₂ := inp.congr l2 l3 l4 l5 l6 l7 l8 l9 (by omega) sm
  refine MemSpec.bind (level37_spec (C := C) (ET := ET) (EI := EI) (HS := HS) (HL := HL) (PT := b)
    (HSp := b + cap) (HLp := b + cap + M) (PL := b + cap + 2 * M) (PR := b + 2 * cap + 2 * M)
    (ra := b + 3 * cap + 2 * M + 1) (rb := b + 4 * cap + 2 * M + 4)
    (Jb := b + 5 * cap + 2 * M + 6) (out := b + 6 * cap + 2 * M + 6)
    (Lb := b + 9 * cap + 2 * M + 6) (Rb := b + 10 * cap + 2 * M + 6)
    (ilo := lo) (ihi := hi) (K := 2 ^ i) (Ein := Ein) (cap := cap) (U := U) (R := Rd)
    (lv := lvl R H h) (s := s)
    (by unfold LvLayout; omega) (by omega) hU
    (fun k hk x hx ↦ vals h (by omega) k (by rw [e1, eK2]; exact hk) x hx)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) room) digits
    (fun k hk ↦ inp₂ k (by rw [eK2]; exact hk))
    q16 q17 q18 q19 q20 q22 q23 q24 q25 q26 q41 q44 q45 q46 q47 q54 q55 q56) ?_
  rintro c₃ m₃ ⟨outS, q57, dictE, -, -, kL, sL, hc₃⟩
  have eD : dict (lvl R H h) (2 ^ i) = dictAt R H h := by rw [dictAt, hHi]
  rw [eD, hqdef] at q57
  rw [eD] at dictE

  have tr : ∀ a v, C + 76 ≤ a → a < C + 88 → Holds mm a v → Holds m₃ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((sD.read (by omega) (by omega) (by omega)).trans ((sA.read (by omega) (by omega) h2).trans hv))
  have trT : ∀ a v, C + 98 ≤ a → a < C + 100 → Holds mm a v → Holds m₃ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((sD.read (by omega) (by omega) (by omega)).trans ((sB.read (by omega) h1 (by omega)).trans hv))
  have tr' : ∀ a v, C + 88 ≤ a → a < C + 100 → Holds m₁ a v → Holds m₃ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((sD.read (by omega) (by omega) (by omega)).trans hv)
  refine MemSpec.bind (arenaCopy37_spec (X := C) (K := C + 57) (S1 := C + 96) (S2 := C + 97)
    (D := C + 99) (k := q) (s1 := b + 9 * cap + 2 * M + 6) (s2 := b + 10 * cap + 2 * M + 6)
    (d := cur) (a := fun c ↦ (unrk (dictAt R H h) c).1) (b := fun c ↦ (unrk (dictAt R H h) c).2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) q57
    (tr' _ _ (by omega) (by omega) p96) (tr' _ _ (by omega) (by omega) p97)
    (trT _ _ (by omega) (by omega) d99)
    (fun j hj ↦ (dictE j (by omega)).1) (fun j hj ↦ (dictE j (by omega)).2)) ?_
  rintro c₄ m₄ ⟨cpy, kC, sC4, hc₄⟩
  have trC : ∀ a v, C + 4 ≤ a → a < cur → Holds m₃ a v → Holds m₄ a v := fun a v h1 h2 hv ↦
    (kC.read (by omega) h1 (Or.inl h2)).trans hv
  refine MemSpec.mono (tcTail37_spec (p := DIR + 2 * h) (q := q) (cur := cur) (b := b) (b' := b')
    (Jb := b + 5 * cap + 2 * M + 6) (HSp := b + cap) (HLp := b + cap + M) (K := 2 ^ i) (i := i)
    fC (by omega) (by omega) hKw
    (trC _ _ (by omega) (by omega) q57)
    (trC _ _ (by omega) (by omega) (tr _ _ (by omega) (by omega) d76))
    (trC _ _ (by omega) (by omega) (tr _ _ (by omega) (by omega) d77))
    (trC _ _ (by omega) (by omega) (tr _ _ (by omega) (by omega) d82))
    (trC _ _ (by omega) (by omega) (tr _ _ (by omega) (by omega) d87))
    (trC _ _ (by omega) (by omega) (tr' _ _ (by omega) (by omega) p88))
    (trC _ _ (by omega) (by omega) (tr' _ _ (by omega) (by omega) p89))
    (trC _ _ (by omega) (by omega) (tr' _ _ (by omega) (by omega) p94))
    (trC _ _ (by omega) (by omega) (trT _ _ (by omega) (by omega) d98))
    (trC _ _ (by omega) (by omega) (trT _ _ (by omega) (by omega) d99))) ?_
  rintro c₅ m₅ ⟨t0, t1, t87, t99, t78, t79, t80, t81, t82, t98, t77, t76, sE, sF, kT, rfl⟩
  have eL : (fun k ↦ relabel (dict (lvl R H h) (2 ^ i)) (pairEv (lvl R H h) k)) =
      lvl R H (h + 1) := funext fun k ↦ by rw [lvl_succ, eD]

  have agree : ∀ x, x < 2 ^ w → C + 100 ≤ x → (x < b ∨ b + (11 * cap + 2 * M + 6) ≤ x) →
      x < cur → (x < DIR + 2 * h ∨ DIR + 2 * h + 2 ≤ x) →
      m₅ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) := fun x fx cx bx ux dx ↦
    (kT.read fx cx dx).trans ((kC.read fx (by omega) (Or.inl ux)).trans
      ((kL.read fx (by omega) (by omega)).trans
        ((sD.read fx (by omega) fx).trans (sB.read fx (by omega) fx))))
  have tr4 : ∀ a v, C + 83 ≤ a → a < C + 87 → Holds mm a v → Holds m₅ a v := fun a v h1 h2 hv ↦
    (sE.read (by omega) h1 h2).trans (trC a v (by omega) (by omega) (tr a v (by omega) (by omega) hv))
  have arena5 : ArenaC37 m₅ DIR AR R H h :=
    arena.congr (by omega) (by omega)
      (fun x fx hx ↦ agree x fx (by omega) (by omega) (by omega) (by omega))
  have sWin : Same b (b + (11 * cap + 2 * M + 6)) m₃ m₅ := fun x fx l u ↦
    (kT.read fx (by omega) (by omega)).trans (kC.read fx (by omega) (Or.inl (by omega)))
  refine ⟨⟨by omega, t76, ?_⟩, ?_⟩
  · rw [show H - i = h + 1 by omega]
    unfold TcState
    rw [hHi, tcW_add_two, hbdef, hb'def]
    refine ⟨t77, t82, t98, tr4 _ _ (by omega) (by omega) d83,
      tr4 _ _ (by omega) (by omega) d84, tr4 _ _ (by omega) (by omega) d85,
      tr4 _ _ (by omega) (by omega) d86, hw' t87 (by omega),
      hw' t99 (by rw [arenaSz_succ, hqdef]; omega),
      ⟨b, b + 5 * cap + 2 * M + 6, b + cap, b + cap + M, 1 + (cat37 (lvl R H h) (2 ^ i)).length, b,
        b + (11 * cap + 2 * M + 6), fun k ↦ 1 + (cat37 (lvl R H h) k).length, t78, t79, t80, t81,
        by omega, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hl := level37_lvAt outS
      rw [eL] at hl
      exact hl.congr (lo := b) (hi := b + (11 * cap + 2 * M + 6)) le_rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) sWin
    · intro _
      exact ⟨rfl, rfl, rfl, by simp [cat37_zero]⟩
    · intro h' hh'
      rcases Nat.lt_or_ge h' h with lt | ge
      · exact arena5 h' lt
      · have e : h' = h := by omega
        subst e
        rw [hcur, hqdef]
        refine ⟨hw' t0 rfl, hw' t1 rfl, fun c hc' ↦ ?_⟩
        obtain ⟨a1, a2⟩ := cpy c (by omega)
        exact ⟨(kT.read (by omega) (by omega) (by omega)).trans a1,
          (kT.read (by omega) (by omega) (by omega)).trans a2⟩
    · exact kp.trans fun x fx cx wx ↦ (kT.read fx cx (by omega)).trans
        ((kC.read fx (by omega) (by omega)).trans
          ((kL.read fx (by omega) (by omega)).trans
            ((sD.read fx (by omega) fx).trans (sB.read fx (by omega) fx))))
    · exact sp.trans fun x fx l u ↦ (sF.read fx l (by omega)).trans
        ((sC4.read fx l u).trans ((sL.read fx l u).trans
          ((sC.read fx l (by omega)).trans (sA.read fx l (by omega)))))
  · unfold tcStepCost
    have hm2 := Nat.mul_le_mul_right Rd
      (show 20 * lvE (lvl R H h) (2 ^ i) + 43 ≤ 20 * (2 * Ls R m) + 43 by omega)
    generalize (20 * lvE (lvl R H h) (2 ^ i) + 43) * Rd = X at hc₃ hm2
    generalize (20 * (2 * Ls R m) + 43) * Rd = Y at hm2 ⊢
    omega

public theorem tcLoopCost_eq (E Rd : ℕ) : ∀ H : ℕ,
    ∑ i ∈ range H, (tcStepCost i E Rd + 4) =
      171 * ∑ i ∈ range H, 2 ^ i + H * ((20 * E + 43) * Rd + 572 * E + 913)
  | 0 => by simp
  | H + 1 => by
    rw [sum_range_succ, sum_range_succ, tcLoopCost_eq E Rd H]
    unfold tcStepCost
    ring

@[expose] public def TcLayout {w : ℕ} (C SD HS HL ET EI ilo ihi DIR W0 AR cap m M H : ℕ)
    (R : ℕ → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : Prop :=
  LfLayout (w := w) C SD HS HL ET EI ilo ihi m M R ptr ∧ C + 100 ≤ ilo ∧ C + 100 ≤ DIR ∧
    DIR + 2 * H ≤ ET ∧ HL + M ≤ W0 ∧ W0 + 2 * tbS cap M ≤ AR ∧ AR + 2 * arenaSz R H H < 2 ^ w

set_option maxHeartbeats 400000 in

public theorem treeBuild37c_spec {C SD HS HL ET EI ilo ihi DIR W0 AR cap m M H U Rd : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm : Mem w}
    (lay : TcLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap m M H R ptr)
    (hH : 0 < H) (hM : M = 2 ^ H) (hcap : 2 * Ls R m + 1 ≤ cap)
    (hpad : ∀ t, m ≤ t → R t = []) (hU : 0 < U)
    (vals : ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ x ∈ lvl R H h k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (2 * Ls R m + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (dir : ∀ t, t < m → Holds mm (SD + 2 * t) (ptr t) ∧
      Holds mm (SD + 2 * t + 1) (R t).length ∧ RunPairWords mm (ptr t) (R t))
    (c0 : Holds mm C m) (c1 : Holds mm (C + 1) SD) (c2 : Holds mm (C + 2) HS)
    (c3 : Holds mm (C + 3) HL) (c5 : Holds mm (C + 5) ET) (c6 : Holds mm (C + 6) EI)
    (c76 : Holds mm (C + 76) H) (c82 : Holds mm (C + 82) W0) (c83 : Holds mm (C + 83) cap)
    (c84 : Holds mm (C + 84) M) (c85 : Holds mm (C + 85) U) (c86 : Holds mm (C + 86) Rd)
    (c87 : Holds mm (C + 87) DIR) (c98 : Holds mm (C + 98) (W0 + tbS cap M))
    (c99 : Holds mm (C + 99) AR) :
    MemSpec (treeBuild37c C) mm fun c m' ↦
      Stream37 m' (tcW W0 (tbS cap M) (H + 1) + 1)
        (tcW W0 (tbS cap M) (H + 1) + 5 * cap + 2 * M + 7) (lvl R H H 0) ∧
      Holds m' (tcW W0 (tbS cap M) (H + 1) + cap + M) (lvl R H H 0).length ∧
      Holds m' (C + 78) (tcW W0 (tbS cap M) (H + 1)) ∧
      Holds m' (C + 79) (tcW W0 (tbS cap M) (H + 1) + 5 * cap + 2 * M + 6) ∧
      Holds m' (C + 81) (tcW W0 (tbS cap M) (H + 1) + cap + M) ∧
      ArenaOk37 m' DIR R H ∧ ArenaC37 m' DIR AR R H H ∧
      Keeps (C + 100) DIR (AR + 2 * arenaSz R H H) mm m' ∧ Same 0 C mm m' ∧
      c ≤ 262 * M + 70 * Ls R m + H * ((40 * Ls R m + 43) * Rd + 1144 * Ls R m + 913) + 51 := by
  have lay' := lay
  obtain ⟨lf, h1, h2, h3, h4, h5, h6⟩ := lay'
  have lf' := lf
  obtain ⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩ := lf'
  have hm : m ≤ 2 ^ H := hM ▸ hmM
  have hS : tbS cap M = 11 * cap + 2 * M + 6 := rfl
  have fC : C + 100 < 2 ^ w := by omega
  unfold treeBuild37c
  refine MemSpec.bind (tbInit37_spec fC (by omega) c2 c3 c5 c6 c84) ?_
  rintro c₁ m₁ ⟨i4, i17, i78, i79, i80, i81, i77, sa, sb, sc, sd, rfl⟩
  have dir₁ : ∀ t, t < m →
      m₁ (BitVec.ofNat w (SD + 2 * t)) = some (.word (BitVec.ofNat w (ptr t))) ∧
      m₁ (BitVec.ofNat w (SD + 2 * t + 1)) = some (.word (BitVec.ofNat w (R t).length)) ∧
      RunPairWords m₁ (ptr t) (R t) := fun t ht ↦ by
    obtain ⟨a, b, c⟩ := dir t ht
    obtain ⟨pl, ph⟩ := lp t ht
    exact ⟨(sd.read (by omega) (by omega) (by omega)).trans a,
      (sd.read (by omega) (by omega) (by omega)).trans b,
      runPairWords_of_frame c fun a ha hb ↦ sd.read (by omega) (by omega) (by omega)⟩
  refine MemSpec.bind (leaf37_spec lf hpad dir₁ (c0.of_same sa (by omega) (by omega) (by omega))
    (c1.of_same sa (by omega) (by omega) (by omega)) (c2.of_same sa (by omega) (by omega) (by omega))
    (c3.of_same sa (by omega) (by omega) (by omega)) i4
    (c5.of_same sb (by omega) (by omega) (by omega)) (c6.of_same sb (by omega) (by omega) (by omega))
    i17) ?_
  rintro c₂ m₂ ⟨out, -, kL, sL, hc₂⟩
  have rdL : ∀ a v, C + 76 ≤ a → a < C + 100 → Holds m₁ a v → Holds m₂ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans hv
  have rd0 : ∀ a v, C + 82 ≤ a → a < C + 100 → Holds mm a v → Holds m₂ a v := fun a v h1 h2 hv ↦
    rdL a v (by omega) h2 ((sd.read (by omega) h1 (by omega)).trans hv)
  have start : TcInv C DIR W0 AR cap M U Rd H R mm H m₂ := by
    refine ⟨le_rfl, rdL _ _ (by omega) (by omega) (c76.of_same sc (by omega) (by omega) (by omega)),
      ?_⟩
    rw [Nat.sub_self]
    unfold TcState
    rw [Nat.sub_zero, tcW_zero, zero_add, tcW_one, arenaSz_zero, ← hM]
    refine ⟨rdL _ _ (by omega) (by omega) i77, rd0 _ _ (by omega) (by omega) c82,
      rd0 _ _ (by omega) (by omega) c98,
      rd0 _ _ (by omega) (by omega) c83, rd0 _ _ (by omega) (by omega) c84,
      rd0 _ _ (by omega) (by omega) c85, rd0 _ _ (by omega) (by omega) c86,
      hw' (rd0 _ _ (by omega) (by omega) c87) (by omega),
      hw' (rd0 _ _ (by omega) (by omega) c99) (by omega),
      ⟨ET, EI, HS, HL, 2 * Ls R m, ET, HL + M, fun t ↦ 2 * Ls R t,
        rdL _ _ (by omega) (by omega) i78, rdL _ _ (by omega) (by omega) i79,
        rdL _ _ (by omega) (by omega) i80, rdL _ _ (by omega) (by omega) i81,
        by omega, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, le_rfl,
        by omega, Or.inl h4, fun k hk ↦ ?_, fun h ↦ absurd h (lt_irrefl 0)⟩,
      fun h hh ↦ absurd hh (Nat.not_lt_zero _), ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := out k hk
      have hb := Ls_succ_le hpad k
      exact ⟨a, by rw [lvl_zero_length]; exact b, by simp only [lvl_zero_length]; omega, c⟩
    · intro x fx cx wx
      exact (kL.read fx (by omega) (by omega)).trans (sd.read fx (by omega) fx)
    · exact fun x fx l u ↦ (sL.read fx l u).trans (sa.read fx l (by omega))
  refine MemSpec.mono (MemSpec.countdown (TcInv C DIR W0 AR cap M U Rd H R mm)
    (fun i ↦ tcStepCost i (2 * Ls R m) Rd) (by omega)
    (fun i mm' hI ↦ ⟨by have := hI.1; omega, hI.2.1⟩)
    (fun i mm' hI ↦ tcStep_step h6 h2 (by omega) h5 hM hcap hpad hm hU vals room digits hI)
    start) ?_
  · rintro c₃ m₃ ⟨⟨-, -, st⟩, hc₃⟩
    rw [Nat.sub_zero] at st
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨ET', EI', HS', HL', Ein', lo', hi', s', d78, d79, -, d81,
      -, -, -, -, -, -, -, -, -, -, -, lvat, prev⟩, arena, kp, sp⟩ := st
    rw [Nat.sub_self, pow_zero] at lvat
    obtain ⟨hET, hEI, hHL, hs0⟩ := prev hH
    obtain ⟨-, b, -, c⟩ := lvat 0 (by norm_num)
    rw [hs0, hET, hEI] at c
    rw [hHL, Nat.add_zero] at b
    refine ⟨by rwa [show tcW W0 (tbS cap M) (H + 1) + 5 * cap + 2 * M + 6 + 1 =
        tcW W0 (tbS cap M) (H + 1) + 5 * cap + 2 * M + 7 by omega] at c, b, hET ▸ d78, hEI ▸ d79,
      hHL ▸ d81, arena.arenaOk, arena, kp, sp, ?_⟩
    have hsum := tcLoopCost_eq (2 * Ls R m) Rd H
    have hgeo := sum_pow_two_lt H
    rw [hsum] at hc₃
    have e : H * ((20 * (2 * Ls R m) + 43) * Rd + 572 * (2 * Ls R m) + 913) =
        H * ((40 * Ls R m + 43) * Rd + 1144 * Ls R m + 913) := by ring
    rw [e] at hc₃
    generalize H * ((40 * Ls R m + 43) * Rd + 1144 * Ls R m + 913) = X at hc₃ ⊢
    rw [← hM] at hgeo
    omega

public theorem treeBuild37c_cost_le {c M L H Rd : ℕ}
    (h : c ≤ 262 * M + 70 * L + H * ((40 * L + 43) * Rd + 1144 * L + 913) + 51) :
    c ≤ 1200 * (M + (H + 1) * (2 * L + 1) * (Rd + 1)) := by
  nlinarith [Nat.zero_le (H * L * Rd), Nat.zero_le (H * L), Nat.zero_le (H * Rd), Nat.zero_le (L * Rd)]

public theorem treeBuild37c_cost_ell {c n L : ℕ}
    (h : c ≤ 262 * 2 ^ Nat.clog 2 (n + 2) + 70 * L + Nat.clog 2 (n + 2) *
      ((40 * L + 43) * wordWidth 6 n + 1144 * L + 913) + 51) :
    c ≤ 14400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (L + 1)) := by
  have hl := treeBuild37c_cost_le h
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
  obtain ⟨l', hl'⟩ : ∃ l', Nat.clog 2 (n + 2) = l' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hp2 : 2 ^ l' < n + 2 := by rw [hl'] at hpred; simpa using hpred
  have hM : 2 ^ Nat.clog 2 (n + 2) < 2 * (n + 2) := by rw [hl', pow_succ]; omega
  have hw : wordWidth 6 n = 6 * Nat.clog 2 (n + 2) := by unfold wordWidth; rfl
  rw [hw] at hl
  generalize Nat.clog 2 (n + 2) = l at hl hM
  generalize 2 ^ l = M at hl hM
  have key : (l + 1) * (2 * L + 1) * (6 * l + 1) ≤ 12 * ((l + 1) ^ 2 * (L + 1)) := by
    nlinarith [Nat.zero_le (l * L), Nat.zero_le l, Nat.zero_le L]
  nlinarith

end Loop

section Controls

variable {w : ℕ}

set_option maxHeartbeats 400000 in

public theorem an10_stale_free_c {C SD HS HL ET EI ilo ihi DIR W0 AR cap m M H U Rd : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm g : Mem w}
    (lay : TcLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap m M H R ptr)
    (hH : 0 < H) (hM : M = 2 ^ H) (hcap : 2 * Ls R m + 1 ≤ cap)
    (hpad : ∀ t, m ≤ t → R t = []) (hU : 0 < U)
    (vals : ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ x ∈ lvl R H h k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (2 * Ls R m + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (dir : ∀ t, t < m → Holds mm (SD + 2 * t) (ptr t) ∧
      Holds mm (SD + 2 * t + 1) (R t).length ∧ RunPairWords mm (ptr t) (R t))
    (c0 : Holds mm C m) (c1 : Holds mm (C + 1) SD) (c2 : Holds mm (C + 2) HS)
    (c3 : Holds mm (C + 3) HL) (c5 : Holds mm (C + 5) ET) (c6 : Holds mm (C + 6) EI)
    (c76 : Holds mm (C + 76) H) (c82 : Holds mm (C + 82) W0) (c83 : Holds mm (C + 83) cap)
    (c84 : Holds mm (C + 84) M) (c85 : Holds mm (C + 85) U) (c86 : Holds mm (C + 86) Rd)
    (c87 : Holds mm (C + 87) DIR) (c98 : Holds mm (C + 98) (W0 + tbS cap M))
    (c99 : Holds mm (C + 99) AR) (hin : ihi ≤ DIR ∨ AR + 2 * arenaSz R H H ≤ ilo)
    (stale : ∀ a, a < 2 ^ w → (a < DIR ∨ AR + 2 * arenaSz R H H ≤ a) →
      g (BitVec.ofNat w a) = mm (BitVec.ofNat w a)) :
    MemSpec (treeBuild37c C) g fun c m' ↦
      Stream37 m' (tcW W0 (tbS cap M) (H + 1) + 1)
        (tcW W0 (tbS cap M) (H + 1) + 5 * cap + 2 * M + 7) (lvl R H H 0) ∧
      ArenaOk37 m' DIR R H ∧
      c ≤ 262 * M + 70 * Ls R m + H * ((40 * Ls R m + 43) * Rd + 1144 * Ls R m + 913) + 51 := by
  have lay' := lay
  obtain ⟨⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩, h1, h2, h3, h4, h5, h6⟩ := lay'
  have low : ∀ a v, a < DIR → Holds mm a v → Holds g a v := fun a v ha hv ↦
    (stale a (by omega) (Or.inl ha)).trans hv
  have inR : ∀ a, ilo ≤ a → a < ihi → g (BitVec.ofNat w a) = mm (BitVec.ofNat w a) :=
    fun a h1 h2 ↦ stale a (by omega) (by omega)
  refine MemSpec.mono (treeBuild37c_spec lay hH hM hcap hpad hU vals room digits
    (fun t ht ↦ ?_) (low _ _ (by omega) c0) (low _ _ (by omega) c1) (low _ _ (by omega) c2)
    (low _ _ (by omega) c3) (low _ _ (by omega) c5) (low _ _ (by omega) c6)
    (low _ _ (by omega) c76) (low _ _ (by omega) c82) (low _ _ (by omega) c83)
    (low _ _ (by omega) c84) (low _ _ (by omega) c85) (low _ _ (by omega) c86)
    (low _ _ (by omega) c87) (low _ _ (by omega) c98) (low _ _ (by omega) c99)) ?_
  · obtain ⟨a, b, c⟩ := dir t ht
    obtain ⟨pl, ph⟩ := lp t ht
    exact ⟨(inR _ (by omega) (by omega)).trans a, (inR _ (by omega) (by omega)).trans b,
      runPairWords_of_frame c fun x hx1 hx2 ↦ inR x (by omega) (by omega)⟩
  · rintro c m' ⟨st, -, -, -, -, ar, -, -, -, hc⟩
    exact ⟨st, ar, hc⟩

public theorem treeBuild37c_spec_ell {n C SD HS HL ET EI ilo ihi DIR W0 AR cap m U : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm : Mem w}
    (lay : TcLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap m (2 ^ Nat.clog 2 (n + 2))
      (Nat.clog 2 (n + 2)) R ptr)
    (hcap : 2 * Ls R m + 1 ≤ cap) (hpad : ∀ t, m ≤ t → R t = []) (hU : 0 < U)
    (vals : ∀ h, h ≤ Nat.clog 2 (n + 2) → ∀ k, k < 2 ^ (Nat.clog 2 (n + 2) - h) →
      ∀ x ∈ lvl R (Nat.clog 2 (n + 2)) h k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (2 * Ls R m + 1) ≤ 2 ^ wordWidth 6 n) (digits : wordWidth 6 n ≤ w)
    (dir : ∀ t, t < m → Holds mm (SD + 2 * t) (ptr t) ∧
      Holds mm (SD + 2 * t + 1) (R t).length ∧ RunPairWords mm (ptr t) (R t))
    (c0 : Holds mm C m) (c1 : Holds mm (C + 1) SD) (c2 : Holds mm (C + 2) HS)
    (c3 : Holds mm (C + 3) HL) (c5 : Holds mm (C + 5) ET) (c6 : Holds mm (C + 6) EI)
    (c76 : Holds mm (C + 76) (Nat.clog 2 (n + 2))) (c82 : Holds mm (C + 82) W0)
    (c83 : Holds mm (C + 83) cap) (c84 : Holds mm (C + 84) (2 ^ Nat.clog 2 (n + 2)))
    (c85 : Holds mm (C + 85) U) (c86 : Holds mm (C + 86) (wordWidth 6 n))
    (c87 : Holds mm (C + 87) DIR)
    (c98 : Holds mm (C + 98) (W0 + tbS cap (2 ^ Nat.clog 2 (n + 2)))) (c99 : Holds mm (C + 99) AR) :
    MemSpec (treeBuild37c C) mm fun c m' ↦
      Stream37 m' (tcW W0 (tbS cap (2 ^ Nat.clog 2 (n + 2))) (Nat.clog 2 (n + 2) + 1) + 1)
        (tcW W0 (tbS cap (2 ^ Nat.clog 2 (n + 2))) (Nat.clog 2 (n + 2) + 1) + 5 * cap +
          2 * 2 ^ Nat.clog 2 (n + 2) + 7)
        (lvl R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) 0) ∧
      ArenaOk37 m' DIR R (Nat.clog 2 (n + 2)) ∧
      Keeps (C + 100) DIR (AR + 2 * arenaSz R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2))) mm m' ∧
      c ≤ 14400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (Ls R m + 1)) :=
  MemSpec.mono (treeBuild37c_spec lay (Nat.clog_pos (by norm_num) (by omega)) rfl hcap hpad hU
    vals room digits dir c0 c1 c2 c3 c5 c6 c76 c82 c83 c84 c85 c86 c87 c98 c99)
    fun _ _ h ↦ ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, treeBuild37c_cost_ell h.2.2.2.2.2.2.2.2.2⟩

end Controls

end BeyondImp037Arena

#print axioms BeyondImp037Arena.tcW_cases
#print axioms BeyondImp037Arena.tcW_add_two
#print axioms BeyondImp037Arena.tcW_zero
#print axioms BeyondImp037Arena.tcW_one
#print axioms BeyondImp037Arena.arenaSz_zero
#print axioms BeyondImp037Arena.arenaSz_succ
#print axioms BeyondImp037Arena.arenaSz_mono
#print axioms BeyondImp037Arena.dictAt_card_le_next
#print axioms BeyondImp037Arena.arenaSz_le_tree
#print axioms BeyondImp037Arena.arenaSz_le_Ls
#print axioms BeyondImp037Arena.arenaSz_lt
#print axioms BeyondImp037Arena.tc_footprint
#print axioms BeyondImp037Arena.ArenaC37.arenaOk
#print axioms BeyondImp037Arena.ArenaC37.congr
#print axioms BeyondImp037Arena.arenaCopy37_spec
#print axioms BeyondImp037Arena.tcTail37_spec
#print axioms BeyondImp037Arena.tcStep_step
#print axioms BeyondImp037Arena.tcLoopCost_eq
#print axioms BeyondImp037Arena.treeBuild37c_spec
#print axioms BeyondImp037Arena.treeBuild37c_cost_le
#print axioms BeyondImp037Arena.treeBuild37c_cost_ell
#print axioms BeyondImp037Arena.an10_stale_free_c
#print axioms BeyondImp037Arena.treeBuild37c_spec_ell
