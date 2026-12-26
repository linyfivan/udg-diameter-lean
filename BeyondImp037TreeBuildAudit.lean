module

public import BeyondImp037LevelAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037TreeBuild

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath BeyondImp037PairRank
  BeyondImp033Conv BeyondImp037Level

@[expose] public def ArenaOk37 {w : ℕ} (m : Mem w) (DIR : ℕ) (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : Prop :=
  ∀ h, h < H → ∃ LB RB : ℕ, Holds m (DIR + 2 * h) LB ∧ Holds m (DIR + 2 * h + 1) RB ∧
    ∀ c, c < (dictAt R H h).card →
      Holds m (LB + c) (unrk (dictAt R H h) c).1 ∧ Holds m (RB + c) (unrk (dictAt R H h) c).2

@[expose] public def tbS (cap M : ℕ) : ℕ := 11 * cap + 2 * M + 6

@[expose] public def tbB (W0 cap M h : ℕ) : ℕ := W0 + h * tbS cap M

@[expose] public def tbLb (W0 cap M h : ℕ) : ℕ := tbB W0 cap M h + 9 * cap + 2 * M + 6

@[expose] public def tbRb (W0 cap M h : ℕ) : ℕ := tbB W0 cap M h + 10 * cap + 2 * M + 6

public theorem tbB_succ (W0 cap M h : ℕ) :
    tbB W0 cap M (h + 1) = tbB W0 cap M h + 11 * cap + 2 * M + 6 := by
  unfold tbB tbS; ring

public theorem tbB_le (W0 cap M : ℕ) {h h' : ℕ} (hh : h ≤ h') : tbB W0 cap M h ≤ tbB W0 cap M h' := by
  unfold tbB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _

public theorem tbB_ge (W0 cap M h : ℕ) : W0 ≤ tbB W0 cap M h := by unfold tbB; omega

public theorem tbB_top (W0 cap M H : ℕ) : tbB W0 cap M H = W0 + H * tbS cap M := rfl

@[expose] public def LvAt37 {w : ℕ} (m0 : Mem w) (ET EI HS HL cnt Ein : ℕ)
    (lv : ℕ → List (ℕ × ℕ)) (s : ℕ → ℕ) : Prop :=
  ∀ k, k < cnt →
    m0 (BitVec.ofNat w (HS + k)) = some (.word (BitVec.ofNat w (s k))) ∧
    m0 (BitVec.ofNat w (HL + k)) = some (.word (BitVec.ofNat w (lv k).length)) ∧
    s k + (lv k).length ≤ Ein ∧ Stream37 m0 (ET + s k) (EI + s k) (lv k)

@[expose] public def ArenaUpTo37 {w : ℕ} (m : Mem w) (DIR W0 cap M : ℕ) (R : ℕ → List (ℕ × ℕ))
    (H h0 : ℕ) : Prop :=
  ∀ h, h < h0 → Holds m (DIR + 2 * h) (tbLb W0 cap M h) ∧
    Holds m (DIR + 2 * h + 1) (tbRb W0 cap M h) ∧
    ∀ c, c < (dictAt R H h).card →
      Holds m (tbLb W0 cap M h + c) (unrk (dictAt R H h) c).1 ∧
      Holds m (tbRb W0 cap M h + c) (unrk (dictAt R H h) c).2

public theorem ArenaUpTo37.arenaOk {w : ℕ} {m : Mem w} {DIR W0 cap M : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {H : ℕ} (h : ArenaUpTo37 m DIR W0 cap M R H H) : ArenaOk37 m DIR R H :=
  fun h' hh ↦ ⟨_, _, (h h' hh).1, (h h' hh).2.1, (h h' hh).2.2⟩

@[expose] public def tbPtrs37 (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 88) (C + 82) (C + 83) 1)
  (.seq (bumpCell (C + 89) (C + 88) (C + 84) 1)
  (.seq (bumpCell (C + 90) (C + 89) (C + 84) 1)
  (.seq (bumpCell (C + 91) (C + 90) (C + 83) 1)
  (.seq (bumpCell (C + 92) (C + 91) (C + 83) 1)
  (.seq (addConstCell (C + 92) (C + 92) 1)
  (.seq (bumpCell (C + 93) (C + 92) (C + 83) 1)
  (.seq (addConstCell (C + 93) (C + 93) 3)
  (.seq (bumpCell (C + 94) (C + 93) (C + 83) 1)
  (.seq (addConstCell (C + 94) (C + 94) 2)
  (.seq (bumpCell (C + 95) (C + 94) (C + 83) 1)
  (.seq (bumpCell (C + 96) (C + 95) (C + 83) 3) (bumpCell (C + 97) (C + 96) (C + 83) 1))))))))))))

@[expose] public def tbLoad37 (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 77) (C + 16))
  (.seq (copyWordCell (C + 80) (C + 17))
  (.seq (copyWordCell (C + 81) (C + 18))
  (.seq (copyWordCell (C + 88) (C + 19))
  (.seq (copyWordCell (C + 89) (C + 20))
  (.seq (copyWordCell (C + 78) (C + 22))
  (.seq (copyWordCell (C + 79) (C + 23))
  (.seq (copyWordCell (C + 82) (C + 24))
  (.seq (copyWordCell (C + 90) (C + 25))
  (.seq (copyWordCell (C + 91) (C + 26))
  (.seq (copyWordCell (C + 85) (C + 41))
  (.seq (copyWordCell (C + 86) (C + 44))
  (.seq (copyWordCell (C + 92) (C + 45))
  (.seq (copyWordCell (C + 93) (C + 46))
  (.seq (copyWordCell (C + 95) (C + 47))
  (.seq (copyWordCell (C + 94) (C + 54))
  (.seq (copyWordCell (C + 96) (C + 55)) (copyWordCell (C + 97) (C + 56))))))))))))))))))

@[expose] public def tbTail37 (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 96) (C + 87) 0)
  (.seq (storeWordDeref (C + 97) (C + 87) 1)
  (.seq (addConstCell (C + 87) (C + 87) 2)
  (.seq (copyWordCell (C + 82) (C + 78))
  (.seq (copyWordCell (C + 94) (C + 79))
  (.seq (copyWordCell (C + 88) (C + 80))
  (.seq (copyWordCell (C + 89) (C + 81))
  (.seq (bumpCell (C + 82) (C + 97) (C + 83) 1)
  (.seq (halveCell (C + 77) (C + 77)) (subConstCell (C + 76) (C + 76) 1)))))))))

@[expose] public def tbStep37 (C : ℕ) : Stmt :=
  .seq (tbPtrs37 C) (.seq (tbLoad37 C) (.seq (level37 C) (tbTail37 C)))

@[expose] public def tbInit37 (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 4))
  (.seq (copyWordCell (C + 84) (C + 17))
  (.seq (copyWordCell (C + 5) (C + 78))
  (.seq (copyWordCell (C + 6) (C + 79))
  (.seq (copyWordCell (C + 2) (C + 80))
  (.seq (copyWordCell (C + 3) (C + 81)) (halveCell (C + 77) (C + 84)))))))

@[expose] public def treeBuild37 (C : ℕ) : Stmt :=
  .seq (tbInit37 C) (.seq (leaf37 C) (whileCell (C + 76) (tbStep37 C)))

section Pieces

variable {w : ℕ}

private theorem hw {m : Mem w} {X A B : ℕ} (h : Holds m X A) (e : A = B) : Holds m X B := e ▸ h

public theorem tbPtrs37_spec {C b cap M : ℕ} {mm : Mem w} (fits : C + 100 < 2 ^ w)
    (d82 : Holds mm (C + 82) b) (d83 : Holds mm (C + 83) cap) (d84 : Holds mm (C + 84) M) :
    MemSpec (tbPtrs37 C) mm fun c m' ↦
      Holds m' (C + 88) (b + cap) ∧ Holds m' (C + 89) (b + cap + M) ∧
      Holds m' (C + 90) (b + cap + 2 * M) ∧ Holds m' (C + 91) (b + 2 * cap + 2 * M) ∧
      Holds m' (C + 92) (b + 3 * cap + 2 * M + 1) ∧ Holds m' (C + 93) (b + 4 * cap + 2 * M + 4) ∧
      Holds m' (C + 94) (b + 5 * cap + 2 * M + 6) ∧ Holds m' (C + 95) (b + 6 * cap + 2 * M + 6) ∧
      Holds m' (C + 96) (b + 9 * cap + 2 * M + 6) ∧ Holds m' (C + 97) (b + 10 * cap + 2 * M + 6) ∧
      Same 0 (C + 88) mm m' ∧ Same (C + 98) (2 ^ w) mm m' ∧ c = 100 := by
  unfold tbPtrs37
  mstep bumpCell_spec (dst := C + 88) (mult := 1) d82 d83
  mstep bumpCell_spec (dst := C + 89) (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := C + 90) (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := C + 91) (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := C + 92) (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 92) (by cell_read)
  mstep bumpCell_spec (dst := C + 93) (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 93) (by cell_read)
  mstep bumpCell_spec (dst := C + 94) (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 94) (by cell_read)
  mstep bumpCell_spec (dst := C + 95) (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := C + 96) (mult := 3) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := C + 97) (mult := 1) (by cell_read) (by cell_read)
  refine ⟨hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega),
    hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega),
    hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega), hw (by cell_read [Holds]) (by omega),
    hw (by cell_read [Holds]) (by omega), by same_chain, by same_chain, rfl⟩

public theorem tbLoad37_spec {C K HS HL ET EI b U Rd HSp HLp PL PR ra rb Jb out Lb Rb : ℕ}
    {mm : Mem w} (fits : C + 100 < 2 ^ w)
    (d77 : Holds mm (C + 77) K) (d78 : Holds mm (C + 78) ET) (d79 : Holds mm (C + 79) EI)
    (d80 : Holds mm (C + 80) HS) (d81 : Holds mm (C + 81) HL) (d82 : Holds mm (C + 82) b)
    (d85 : Holds mm (C + 85) U) (d86 : Holds mm (C + 86) Rd) (d88 : Holds mm (C + 88) HSp)
    (d89 : Holds mm (C + 89) HLp) (d90 : Holds mm (C + 90) PL) (d91 : Holds mm (C + 91) PR)
    (d92 : Holds mm (C + 92) ra) (d93 : Holds mm (C + 93) rb) (d94 : Holds mm (C + 94) Jb)
    (d95 : Holds mm (C + 95) out) (d96 : Holds mm (C + 96) Lb) (d97 : Holds mm (C + 97) Rb) :
    MemSpec (tbLoad37 C) mm fun c m' ↦
      Holds m' (C + 16) K ∧ Holds m' (C + 17) HS ∧ Holds m' (C + 18) HL ∧
      Holds m' (C + 19) HSp ∧ Holds m' (C + 20) HLp ∧ Holds m' (C + 22) ET ∧
      Holds m' (C + 23) EI ∧ Holds m' (C + 24) b ∧ Holds m' (C + 25) PL ∧ Holds m' (C + 26) PR ∧
      Holds m' (C + 41) U ∧ Holds m' (C + 44) Rd ∧ Holds m' (C + 45) ra ∧ Holds m' (C + 46) rb ∧
      Holds m' (C + 47) out ∧ Holds m' (C + 54) Jb ∧ Holds m' (C + 55) Lb ∧
      Holds m' (C + 56) Rb ∧ Same 0 (C + 16) mm m' ∧ Same (C + 57) (2 ^ w) mm m' ∧ c = 72 := by
  unfold tbLoad37
  mstep copyWordCell_spec (dst := C + 16) d77
  mstep copyWordCell_spec (dst := C + 17) (by cell_read)
  mstep copyWordCell_spec (dst := C + 18) (by cell_read)
  mstep copyWordCell_spec (dst := C + 19) (by cell_read)
  mstep copyWordCell_spec (dst := C + 20) (by cell_read)
  mstep copyWordCell_spec (dst := C + 22) (by cell_read)
  mstep copyWordCell_spec (dst := C + 23) (by cell_read)
  mstep copyWordCell_spec (dst := C + 24) (by cell_read)
  mstep copyWordCell_spec (dst := C + 25) (by cell_read)
  mstep copyWordCell_spec (dst := C + 26) (by cell_read)
  mstep copyWordCell_spec (dst := C + 41) (by cell_read)
  mstep copyWordCell_spec (dst := C + 44) (by cell_read)
  mstep copyWordCell_spec (dst := C + 45) (by cell_read)
  mstep copyWordCell_spec (dst := C + 46) (by cell_read)
  mstep copyWordCell_spec (dst := C + 47) (by cell_read)
  mstep copyWordCell_spec (dst := C + 54) (by cell_read)
  mstep copyWordCell_spec (dst := C + 55) (by cell_read)
  mlast copyWordCell_spec (dst := C + 56) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by same_chain, by same_chain, rfl⟩

public theorem tbTail37_spec {C p Lb Rb b Jb HSp HLp cap K i : ℕ} {mm : Mem w}
    (fits : C + 100 < 2 ^ w) (hp : C + 100 ≤ p) (pf : p + 2 < 2 ^ w) (hK : K < 2 ^ w)
    (d76 : Holds mm (C + 76) (i + 1)) (d77 : Holds mm (C + 77) K) (d82 : Holds mm (C + 82) b)
    (d83 : Holds mm (C + 83) cap) (d87 : Holds mm (C + 87) p) (d88 : Holds mm (C + 88) HSp)
    (d89 : Holds mm (C + 89) HLp) (d94 : Holds mm (C + 94) Jb) (d96 : Holds mm (C + 96) Lb)
    (d97 : Holds mm (C + 97) Rb) :
    MemSpec (tbTail37 C) mm fun c m' ↦
      Holds m' p Lb ∧ Holds m' (p + 1) Rb ∧ Holds m' (C + 87) (p + 2) ∧ Holds m' (C + 78) b ∧
      Holds m' (C + 79) Jb ∧ Holds m' (C + 80) HSp ∧ Holds m' (C + 81) HLp ∧
      Holds m' (C + 82) (Rb + cap) ∧ Holds m' (C + 77) (K / 2) ∧ Holds m' (C + 76) i ∧
      Same (C + 83) (C + 87) mm m' ∧ Same (C + 88) (C + 100) mm m' ∧ Same 0 (C + 76) mm m' ∧
      Keeps (C + 100) p (p + 2) mm m' ∧ c = 56 := by
  unfold tbTail37
  mstep storeWordDeref_spec (p := p) (off := 0) d96 d87
  mstep storeWordDeref_spec (p := p) (off := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 87) (by cell_read)
  mstep copyWordCell_spec (dst := C + 78) (by cell_read)
  mstep copyWordCell_spec (dst := C + 79) (by cell_read)
  mstep copyWordCell_spec (dst := C + 80) (by cell_read)
  mstep copyWordCell_spec (dst := C + 81) (by cell_read)
  mstep bumpCell_spec (dst := C + 82) (mult := 1) (by cell_read) (by cell_read)
  mstep halveCell_spec (dst := C + 77) (by cell_read)
  mlast subConstCell_spec (dst := C + 76) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds, show i + 1 - 1 = i by omega], by same_chain,
    by same_chain, by same_chain, by keeps_chain, rfl⟩

public theorem tbInit37_spec {C M ET EI HS HL : ℕ} {mm : Mem w} (fits : C + 100 < 2 ^ w)
    (hM : M < 2 ^ w) (c2 : Holds mm (C + 2) HS) (c3 : Holds mm (C + 3) HL)
    (c5 : Holds mm (C + 5) ET) (c6 : Holds mm (C + 6) EI) (c84 : Holds mm (C + 84) M) :
    MemSpec (tbInit37 C) mm fun c m' ↦
      Holds m' (C + 4) 0 ∧ Holds m' (C + 17) M ∧ Holds m' (C + 78) ET ∧ Holds m' (C + 79) EI ∧
      Holds m' (C + 80) HS ∧ Holds m' (C + 81) HL ∧ Holds m' (C + 77) (M / 2) ∧
      Same 0 (C + 4) mm m' ∧ Same (C + 5) (C + 17) mm m' ∧ Same (C + 18) (C + 77) mm m' ∧
      Same (C + 82) (2 ^ w) mm m' ∧ c = 29 := by
  unfold tbInit37
  mstep storeConstCell_spec (k := 0) (dst := C + 4)
  mstep copyWordCell_spec (dst := C + 17) (by cell_read)
  mstep copyWordCell_spec (dst := C + 78) (by cell_read)
  mstep copyWordCell_spec (dst := C + 79) (by cell_read)
  mstep copyWordCell_spec (dst := C + 80) (by cell_read)
  mstep copyWordCell_spec (dst := C + 81) (by cell_read)
  mlast halveCell_spec (dst := C + 77) (aSlot := C + 84) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by same_chain, by same_chain,
    by same_chain, by same_chain, rfl⟩

end Pieces

section Transfer

variable {w : ℕ}

public theorem LvAt37.congr {ET EI HS HL cnt Ein lo hi : ℕ} {lv : ℕ → List (ℕ × ℕ)} {s : ℕ → ℕ}
    {m m' : Mem w} (h : LvAt37 m ET EI HS HL cnt Ein lv s)
    (l1 : lo ≤ ET) (l2 : ET + Ein ≤ hi) (l3 : lo ≤ EI) (l4 : EI + Ein ≤ hi) (l5 : lo ≤ HS)
    (l6 : HS + cnt ≤ hi) (l7 : lo ≤ HL) (l8 : HL + cnt ≤ hi) (fhi : hi ≤ 2 ^ w)
    (sm : Same lo hi m m') : LvAt37 m' ET EI HS HL cnt Ein lv s := by
  intro k hk
  obtain ⟨a, b, c, d⟩ := h k hk
  refine ⟨(sm.read (by omega) (by omega) (by omega)).trans a,
    (sm.read (by omega) (by omega) (by omega)).trans b, c, d.congr fun j hj ↦ ⟨?_, ?_⟩⟩
  · exact sm.read (by omega) (by omega) (by omega)
  · exact sm.read (by omega) (by omega) (by omega)

public theorem level37_lvAt {lv : ℕ → List (ℕ × ℕ)} {K PT Jb HSp HLp : ℕ} {m' : Mem w}
    (out : ∀ k, k < K →
      m' (BitVec.ofNat w (HSp + k)) = some (.word (BitVec.ofNat w (1 + (cat37 lv k).length))) ∧
      m' (BitVec.ofNat w (HLp + k)) = some (.word (BitVec.ofNat w (pairEv lv k).length)) ∧
      Stream37 m' (PT + (1 + (cat37 lv k).length)) (Jb + (1 + (cat37 lv k).length))
        (relabel (dict lv K) (pairEv lv k))) :
    LvAt37 m' PT Jb HSp HLp K (1 + (cat37 lv K).length)
      (fun k ↦ relabel (dict lv K) (pairEv lv k)) (fun k ↦ 1 + (cat37 lv k).length) := by
  intro k hk
  obtain ⟨a, b, c⟩ := out k hk
  have hm := cat37_length_mono lv (show k + 1 ≤ K by omega)
  rw [cat37_succ, List.length_append] at hm
  refine ⟨a, by simpa [relabel] using b, by simp only [relabel, List.length_map]; omega, c⟩

public theorem ArenaUpTo37.congr {DIR W0 cap M H h0 : ℕ} {R : ℕ → List (ℕ × ℕ)} {m m' : Mem w}
    (h : ArenaUpTo37 m DIR W0 cap M R H h0)
    (card : ∀ h', h' < h0 → (dictAt R H h').card ≤ cap) (fits : tbB W0 cap M h0 ≤ 2 ^ w)
    (fd : DIR + 2 * h0 ≤ 2 ^ w)
    (agree : ∀ x, x < 2 ^ w → (DIR ≤ x ∧ x < DIR + 2 * h0) ∨ (W0 ≤ x ∧ x < tbB W0 cap M h0) →
      m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) :
    ArenaUpTo37 m' DIR W0 cap M R H h0 := by
  intro h' hh
  obtain ⟨a, b, c⟩ := h h' hh
  have hb := tbB_le W0 cap M (show h' + 1 ≤ h0 by omega)
  have hs := tbB_succ W0 cap M h'
  have hw0 := tbB_ge W0 cap M h'
  have hc := card h' hh
  unfold tbLb tbRb at *
  refine ⟨(agree _ (by omega) (Or.inl ⟨by omega, by omega⟩)).trans a,
    (agree _ (by omega) (Or.inl ⟨by omega, by omega⟩)).trans b, fun x hx ↦ ?_⟩
  obtain ⟨c1, c2⟩ := c x hx
  exact ⟨(agree _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans c1,
    (agree _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans c2⟩

public theorem keeps_of_same_top {a c lo hi : ℕ} {m m' : Mem w} (s : Same a (2 ^ w) m m')
    (h : a ≤ c) : Keeps c lo hi m m' :=
  fun _ fi ci _ ↦ s.read fi (by omega) fi

public theorem sum_pow_two_lt : ∀ H : ℕ, ∑ i ∈ range H, 2 ^ i < 2 ^ H
  | 0 => by simp
  | H + 1 => by rw [sum_range_succ, pow_succ]; have := sum_pow_two_lt H; omega

end Transfer

section Loop

variable {w : ℕ}

@[expose] public def TbState (C DIR W0 cap M U Rd H : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (h : ℕ) (mm : Mem w) : Prop :=
  Holds mm (C + 77) (2 ^ (H - h) / 2) ∧ Holds mm (C + 82) (tbB W0 cap M h) ∧
  Holds mm (C + 83) cap ∧ Holds mm (C + 84) M ∧ Holds mm (C + 85) U ∧ Holds mm (C + 86) Rd ∧
  Holds mm (C + 87) (DIR + 2 * h) ∧
  (∃ ET EI HS HL Ein lo hi : ℕ, ∃ s : ℕ → ℕ,
    Holds mm (C + 78) ET ∧ Holds mm (C + 79) EI ∧ Holds mm (C + 80) HS ∧ Holds mm (C + 81) HL ∧
    DIR + 2 * H ≤ lo ∧ lo ≤ ET ∧ ET + Ein ≤ hi ∧ lo ≤ EI ∧ EI + Ein ≤ hi ∧ lo ≤ HS ∧
    HS + 2 ^ (H - h) ≤ hi ∧ lo ≤ HL ∧ HL + 2 ^ (H - h) ≤ hi ∧ hi ≤ tbB W0 cap M h ∧
    LvAt37 mm ET EI HS HL (2 ^ (H - h)) Ein (lvl R H h) s ∧
    (0 < h → ET = tbB W0 cap M (h - 1) ∧ EI = tbB W0 cap M (h - 1) + 5 * cap + 2 * M + 6 ∧
      HL = tbB W0 cap M (h - 1) + cap + M ∧ s 0 = 1)) ∧
  ArenaUpTo37 mm DIR W0 cap M R H h ∧
  Keeps (C + 100) DIR (W0 + H * tbS cap M) m0 mm ∧ Same 0 C m0 mm

@[expose] public def TbInv (C DIR W0 cap M U Rd H : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ H ∧ Holds mm (C + 76) i ∧ TbState C DIR W0 cap M U Rd H R m0 (H - i) mm

@[expose] public def tbStepCost (i E Rd : ℕ) : ℕ := 171 * 2 ^ i + (20 * E + 43) * Rd + 500 * E + 751

set_option maxHeartbeats 400000 in

public theorem tbStep_step {C DIR W0 cap M U Rd H m : ℕ} {R : ℕ → List (ℕ × ℕ)} {m0 mm : Mem w}
    {i : ℕ} (fits : W0 + H * tbS cap M < 2 ^ w) (hC : C + 100 ≤ DIR) (hD : DIR + 2 * H ≤ W0)
    (hM : M = 2 ^ H) (hcap : 2 * Ls R m + 1 ≤ cap) (hpad : ∀ t, m ≤ t → R t = [])
    (hm : m ≤ 2 ^ H) (hU : 0 < U)
    (vals : ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ x ∈ lvl R H h k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (2 * Ls R m + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (hI : TbInv C DIR W0 cap M U Rd H R m0 (i + 1) mm) :
    MemSpec (tbStep37 C) mm fun c m' ↦
      TbInv C DIR W0 cap M U Rd H R m0 i m' ∧ c ≤ tbStepCost i (2 * Ls R m) Rd := by
  obtain ⟨hiH, d76, d77, d82, d83, d84, d85, d86, d87, ⟨ET, EI, HS, HL, Ein, lo, hi, s, d78, d79,
    d80, d81, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, inp, -⟩, arena, kp, sp⟩ := hI
  obtain ⟨h, eh⟩ : ∃ h, H - (i + 1) = h := ⟨_, rfl⟩
  have e1 : H - h = i + 1 := by omega
  rw [eh] at d82 d87 l10 inp arena
  rw [eh, e1] at d77 l7 l9
  rw [e1] at inp
  have eK2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hdiv : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [eK2]; omega
  rw [hdiv] at d77
  have hKM : 2 ^ i ≤ M := hM ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS : tbS cap M = 11 * cap + 2 * M + 6 := rfl
  have hSH : tbS cap M ≤ H * tbS cap M := Nat.le_mul_of_pos_left _ (by omega)
  have hb1 := tbB_succ W0 cap M h
  have hbH : tbB W0 cap M (h + 1) ≤ W0 + H * tbS cap M := tbB_le W0 cap M (show h + 1 ≤ H by omega)
  have hWb := tbB_ge W0 cap M h
  have hHi : H - (h + 1) = i := by omega
  have hE : lvE (lvl R H h) (2 ^ i) ≤ 2 * Ls R m := by
    have := lvE_lvl_le hpad hm (show h + 1 ≤ H by omega)
    rwa [hHi] at this
  have hcl := cat37_length_le (lvl R H h) (2 ^ i)
  have hKw : 2 ^ i < 2 ^ w := by omega

  obtain ⟨b, hbdef⟩ : ∃ b, tbB W0 cap M h = b := ⟨_, rfl⟩
  rw [hbdef] at d82 hb1 hWb l10
  have fC : C + 100 < 2 ^ w := by omega
  unfold tbStep37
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
  rintro c₃ m₃ ⟨outS, -, dictE, -, -, kL, sL, hc₃⟩
  have tr : ∀ a v, C + 76 ≤ a → a < C + 88 → Holds mm a v → Holds m₃ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((sD.read (by omega) (by omega) (by omega)).trans ((sA.read (by omega) (by omega) h2).trans hv))
  have tr' : ∀ a v, C + 88 ≤ a → a < C + 100 → Holds m₁ a v → Holds m₃ a v := fun a v h1 h2 hv ↦
    (kL.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((sD.read (by omega) (by omega) (by omega)).trans hv)
  refine MemSpec.mono (tbTail37_spec (p := DIR + 2 * h) (Lb := b + 9 * cap + 2 * M + 6)
    (Rb := b + 10 * cap + 2 * M + 6) (b := b) (Jb := b + 5 * cap + 2 * M + 6) (HSp := b + cap)
    (HLp := b + cap + M) (cap := cap) (K := 2 ^ i) (i := i) fC (by omega) (by omega) hKw
    (tr _ _ (by omega) (by omega) d76) (tr _ _ (by omega) (by omega) d77)
    (tr _ _ (by omega) (by omega) d82) (tr _ _ (by omega) (by omega) d83)
    (tr _ _ (by omega) (by omega) d87) (tr' _ _ (by omega) (by omega) p88)
    (tr' _ _ (by omega) (by omega) p89) (tr' _ _ (by omega) (by omega) p94)
    (tr' _ _ (by omega) (by omega) p96) (tr' _ _ (by omega) (by omega) p97)) ?_
  rintro c₄ m₄ ⟨t0, t1, t87, t78, t79, t80, t81, t82, t77, t76, sE, -, sG, kT, rfl⟩
  have eD : dict (lvl R H h) (2 ^ i) = dictAt R H h := by rw [dictAt, hHi]
  have eL : (fun k ↦ relabel (dict (lvl R H h) (2 ^ i)) (pairEv (lvl R H h) k)) =
      lvl R H (h + 1) := funext fun k ↦ by rw [lvl_succ, eD]
  have agree : ∀ x, x < 2 ^ w → C + 100 ≤ x → x < b → (x < DIR + 2 * h ∨ DIR + 2 * h + 2 ≤ x) →
      m₄ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) := fun x fx cx bx dx ↦
    (kT.read fx cx dx).trans ((kL.read fx (by omega) (Or.inl bx)).trans
      ((sD.read fx (by omega) fx).trans (sB.read fx (by omega) fx)))
  have tr4 : ∀ a v, C + 83 ≤ a → a < C + 87 → Holds mm a v → Holds m₄ a v := fun a v h1 h2 hv ↦
    (sE.read (by omega) h1 h2).trans (tr a v (by omega) (by omega) hv)
  have card : ∀ h', h' < h + 1 → (dictAt R H h').card ≤ cap := fun h' hh' ↦ by
    have := dictAt_card_le hpad hm (show h' + 1 ≤ H by omega); omega
  have arena4 : ArenaUpTo37 m₄ DIR W0 cap M R H h :=
    arena.congr (fun h' hh' ↦ card h' (by omega)) (by omega) (by omega)
      (fun x fx hx ↦ agree x fx (by omega) (by omega) (by omega))
  refine ⟨⟨by omega, t76, ?_⟩, ?_⟩
  · rw [show H - i = h + 1 by omega]
    unfold TbState
    rw [hHi]
    refine ⟨t77, by rw [hb1]; exact hw t82 (by omega), tr4 _ _ (by omega) (by omega) d83,
      tr4 _ _ (by omega) (by omega) d84, tr4 _ _ (by omega) (by omega) d85,
      tr4 _ _ (by omega) (by omega) d86, hw t87 (by omega),
      ⟨b, b + 5 * cap + 2 * M + 6, b + cap, b + cap + M, 1 + (cat37 (lvl R H h) (2 ^ i)).length, b,
        b + 11 * cap + 2 * M + 6, fun k ↦ 1 + (cat37 (lvl R H h) k).length, t78, t79, t80, t81,
        by omega, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hl := level37_lvAt outS
      rw [eL] at hl
      exact hl.congr (lo := b) (hi := b + 11 * cap + 2 * M + 6) le_rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (kT.same (by omega) (Or.inr (by omega)))
    · intro _
      rw [Nat.add_sub_cancel, hbdef]
      exact ⟨rfl, rfl, rfl, by simp [cat37_zero]⟩
    · intro h' hh'
      rcases Nat.lt_or_ge h' h with lt | ge
      · exact arena4 h' lt
      · have e : h' = h := by omega
        subst e
        rw [eD] at dictE
        have eLb : tbLb W0 cap M h' = b + 9 * cap + 2 * M + 6 := by unfold tbLb; rw [hbdef]
        have eRb : tbRb W0 cap M h' = b + 10 * cap + 2 * M + 6 := by unfold tbRb; rw [hbdef]
        have hc := card h' (by omega)
        rw [eLb, eRb]
        refine ⟨hw t0 rfl, hw t1 rfl, fun c hc' ↦ ?_⟩
        obtain ⟨a1, a2⟩ := dictE c hc'
        exact ⟨(kT.read (by omega) (by omega) (by omega)).trans a1,
          (kT.read (by omega) (by omega) (by omega)).trans a2⟩
    · exact kp.trans fun x fx cx wx ↦ (kT.read fx cx (by omega)).trans
        ((kL.read fx (by omega) (by omega)).trans
          ((sD.read fx (by omega) fx).trans (sB.read fx (by omega) fx)))
    · exact sp.trans fun x fx l u ↦ (sG.read fx l (by omega)).trans
        ((sL.read fx l u).trans ((sC.read fx l (by omega)).trans (sA.read fx l (by omega))))
  · unfold tbStepCost
    have hm2 := Nat.mul_le_mul_right Rd
      (show 20 * lvE (lvl R H h) (2 ^ i) + 43 ≤ 20 * (2 * Ls R m) + 43 by omega)
    generalize (20 * lvE (lvl R H h) (2 ^ i) + 43) * Rd = X at hc₃ hm2
    generalize (20 * (2 * Ls R m) + 43) * Rd = Y at hm2 ⊢
    omega

public theorem tbB_zero (W0 cap M : ℕ) : tbB W0 cap M 0 = W0 := by simp [tbB]

public theorem tbLoopCost_eq (E Rd : ℕ) : ∀ H : ℕ,
    ∑ i ∈ range H, (tbStepCost i E Rd + 4) =
      171 * ∑ i ∈ range H, 2 ^ i + H * ((20 * E + 43) * Rd + 500 * E + 755)
  | 0 => by simp
  | H + 1 => by
    rw [sum_range_succ, sum_range_succ, tbLoopCost_eq E Rd H]
    unfold tbStepCost
    ring

@[expose] public def TbLayout {w : ℕ} (C SD HS HL ET EI ilo ihi DIR W0 cap m M H : ℕ)
    (R : ℕ → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : Prop :=
  LfLayout (w := w) C SD HS HL ET EI ilo ihi m M R ptr ∧ C + 100 ≤ ilo ∧ C + 100 ≤ DIR ∧
    DIR + 2 * H ≤ ET ∧ HL + M ≤ W0 ∧ W0 + H * tbS cap M < 2 ^ w

set_option maxHeartbeats 400000 in

public theorem treeBuild37_spec {C SD HS HL ET EI ilo ihi DIR W0 cap m M H U Rd : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm : Mem w}
    (lay : TbLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 cap m M H R ptr)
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
    (c87 : Holds mm (C + 87) DIR) :
    MemSpec (treeBuild37 C) mm fun c m' ↦
      Stream37 m' (tbB W0 cap M (H - 1) + 1) (tbB W0 cap M (H - 1) + 5 * cap + 2 * M + 7)
        (lvl R H H 0) ∧
      Holds m' (tbB W0 cap M (H - 1) + cap + M) (lvl R H H 0).length ∧
      Holds m' (C + 78) (tbB W0 cap M (H - 1)) ∧
      Holds m' (C + 79) (tbB W0 cap M (H - 1) + 5 * cap + 2 * M + 6) ∧
      Holds m' (C + 81) (tbB W0 cap M (H - 1) + cap + M) ∧
      ArenaOk37 m' DIR R H ∧ ArenaUpTo37 m' DIR W0 cap M R H H ∧
      Keeps (C + 100) DIR (W0 + H * tbS cap M) mm m' ∧ Same 0 C mm m' ∧
      c ≤ 262 * M + 70 * Ls R m + H * ((40 * Ls R m + 43) * Rd + 1000 * Ls R m + 755) + 51 := by
  have lay' := lay
  obtain ⟨lf, h1, h2, h3, h4, h5⟩ := lay'
  have lf' := lf
  obtain ⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩ := lf'
  have hm : m ≤ 2 ^ H := hM ▸ hmM
  have hS : tbS cap M = 11 * cap + 2 * M + 6 := rfl
  have hSH : tbS cap M ≤ H * tbS cap M := Nat.le_mul_of_pos_left _ hH
  have hHS : H ≤ H * tbS cap M := Nat.le_mul_of_pos_right _ (by omega)
  have fC : C + 100 < 2 ^ w := by omega
  unfold treeBuild37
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
  have start : TbInv C DIR W0 cap M U Rd H R mm H m₂ := by
    refine ⟨le_rfl, rdL _ _ (by omega) (by omega) (c76.of_same sc (by omega) (by omega) (by omega)),
      ?_⟩
    rw [Nat.sub_self]
    unfold TbState
    rw [Nat.sub_zero, tbB_zero, ← hM]
    refine ⟨rdL _ _ (by omega) (by omega) i77, rd0 _ _ (by omega) (by omega) c82,
      rd0 _ _ (by omega) (by omega) c83, rd0 _ _ (by omega) (by omega) c84,
      rd0 _ _ (by omega) (by omega) c85, rd0 _ _ (by omega) (by omega) c86,
      hw (rd0 _ _ (by omega) (by omega) c87) (by omega),
      ⟨ET, EI, HS, HL, 2 * Ls R m, ET, HL + M, fun t ↦ 2 * Ls R t,
        rdL _ _ (by omega) (by omega) i78, rdL _ _ (by omega) (by omega) i79,
        rdL _ _ (by omega) (by omega) i80, rdL _ _ (by omega) (by omega) i81,
        by omega, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, le_rfl,
        by omega, fun k hk ↦ ?_, fun h ↦ absurd h (lt_irrefl 0)⟩,
      fun h hh ↦ absurd hh (Nat.not_lt_zero _), ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := out k hk
      have hb := Ls_succ_le hpad k
      exact ⟨a, by rw [lvl_zero_length]; exact b, by simp only [lvl_zero_length]; omega, c⟩
    · intro x fx cx wx
      exact (kL.read fx (by omega) (by omega)).trans (sd.read fx (by omega) fx)
    · exact fun x fx l u ↦ (sL.read fx l u).trans (sa.read fx l (by omega))
  refine MemSpec.mono (MemSpec.countdown (TbInv C DIR W0 cap M U Rd H R mm)
    (fun i ↦ tbStepCost i (2 * Ls R m) Rd) (by omega)
    (fun i mm' hI ↦ ⟨by have := hI.1; omega, hI.2.1⟩)
    (fun i mm' hI ↦ tbStep_step h5 h2 (by omega) hM hcap hpad hm hU vals room digits hI)
    start) ?_
  rintro c₃ m₃ ⟨⟨-, -, st⟩, hc₃⟩
  rw [Nat.sub_zero] at st
  obtain ⟨-, -, -, -, -, -, -, ⟨ET', EI', HS', HL', Ein', lo', hi', s', d78, d79, -, d81, -, -, -, -,
    -, -, -, -, -, -, lvat, prev⟩, arena, kp, sp⟩ := st
  rw [Nat.sub_self, pow_zero] at lvat
  obtain ⟨hET, hEI, hHL, hs0⟩ := prev hH
  obtain ⟨-, b, -, c⟩ := lvat 0 (by norm_num)
  rw [hs0, hET, hEI] at c
  rw [hHL, Nat.add_zero] at b
  refine ⟨by rwa [show tbB W0 cap M (H - 1) + 5 * cap + 2 * M + 6 + 1 =
      tbB W0 cap M (H - 1) + 5 * cap + 2 * M + 7 by omega] at c, b, hET ▸ d78, hEI ▸ d79,
    hHL ▸ d81, arena.arenaOk, arena, kp, sp, ?_⟩
  have hsum := tbLoopCost_eq (2 * Ls R m) Rd H
  have hgeo := sum_pow_two_lt H
  rw [hsum] at hc₃
  have e : H * ((20 * (2 * Ls R m) + 43) * Rd + 500 * (2 * Ls R m) + 755) =
      H * ((40 * Ls R m + 43) * Rd + 1000 * Ls R m + 755) := by ring
  rw [e] at hc₃
  generalize H * ((40 * Ls R m + 43) * Rd + 1000 * Ls R m + 755) = X at hc₃ ⊢
  rw [← hM] at hgeo
  omega

public theorem treeBuild37_cost_le {c M L H Rd : ℕ}
    (h : c ≤ 262 * M + 70 * L + H * ((40 * L + 43) * Rd + 1000 * L + 755) + 51) :
    c ≤ 1000 * (M + (H + 1) * (2 * L + 1) * (Rd + 1)) := by
  nlinarith [Nat.zero_le (H * L * Rd), Nat.zero_le (H * L), Nat.zero_le (H * Rd), Nat.zero_le (L * Rd)]

public theorem treeBuild37_cost_ell {c n L : ℕ}
    (h : c ≤ 262 * 2 ^ Nat.clog 2 (n + 2) + 70 * L + Nat.clog 2 (n + 2) *
      ((40 * L + 43) * wordWidth 6 n + 1000 * L + 755) + 51) :
    c ≤ 12000 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (L + 1)) := by
  have hl := treeBuild37_cost_le h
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

section RootScan

variable {w : ℕ}

@[expose] public def rsId (s : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (s.take j).foldl (fun (_ : ℕ) (e : ℕ × ℕ) ↦ e.2) 0

@[expose] public def rtVal (s : List (ℕ × ℕ)) (μ : List ℕ) (j : ℕ) : ℕ :=
  (tcol μ j).elim 0 (look 0 s)

public theorem look_append_le {α : Type} (x : ℕ) :
    ∀ (pre rest : List (ℕ × α)) (d : α), (∀ e ∈ pre, e.1 ≤ x) →
      look d (pre ++ rest) x = look (pre.foldl (fun _ e ↦ e.2) d) rest x
  | [], _, _, _ => rfl
  | e :: pre, rest, d, h => by
    have hc : e.1 ≤ x := h e (by simp)
    simp only [List.cons_append, look_cons, hc, ↓reduceIte, List.foldl_cons]
    exact look_append_le x pre rest e.2 fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')

public theorem rsId_succ (s : List (ℕ × ℕ)) {j : ℕ} (hj : j < s.length) :
    rsId s (j + 1) = s[j].2 := by
  unfold rsId
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

public theorem look_eq_rsId (s : List (ℕ × ℕ)) {j x : ℕ} (pre : ∀ e ∈ s.take j, e.1 ≤ x)
    (stop : s.length ≤ j ∨ ∃ h : j < s.length, x < s[j].1) : look 0 s x = rsId s j := by
  conv_lhs => rw [← List.take_append_drop j s]
  rw [look_append_le x _ _ 0 pre]
  rcases stop with hj | ⟨hj, hx⟩
  · rw [List.drop_eq_nil_of_le hj]; rfl
  · have hc : ¬ s[j].1 ≤ x := by omega
    rw [List.drop_eq_getElem_cons hj]
    simp only [look_cons, hc, ↓reduceIte]
    rfl

@[expose] public def rsFlag37 (E : ℕ) : Stmt :=
  iteCell (E + 1) (storeConstCell 0 (E + 7))
    (.seq (derefWordCell (E + 2) 0 (E + 8)) (ltCell (E + 7) (E + 8) (E + 5)))

@[expose] public def rsEmit37 (E : ℕ) : Stmt :=
  .seq (storeWordDeref (E + 4) (E + 6) 0)
  (.seq (addConstCell (E + 6) (E + 6) 1)
  (.seq (addConstCell (E + 5) (E + 5) 1) (subConstCell E E 1)))

@[expose] public def rsTake37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 3) 0 (E + 4))
  (.seq (addConstCell (E + 2) (E + 2) 1)
  (.seq (addConstCell (E + 3) (E + 3) 1) (subConstCell (E + 1) (E + 1) 1)))

@[expose] public def rsBody37 (E : ℕ) : Stmt :=
  .seq (rsFlag37 E) (iteCell (E + 7) (rsEmit37 E) (rsTake37 E))

@[expose] public def rsScan37 (E : ℕ) : Stmt :=
  .seq (copyWordCell E (E + 10))
  (.seq (copyWordCell (E + 6) (E + 9))
  (.seq (storeConstCell 0 (E + 4))
  (.seq (storeConstCell 1 (E + 5)) (whileCell E (rsBody37 E)))))

@[expose] public def rtBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 11) 0 (E + 14))
  (.seq (bumpCell (E + 14) (E + 12) (E + 14) 1)
  (.seq (derefWordCell (E + 14) 0 (E + 15))
  (.seq (bumpCell (E + 15) (E + 9) (E + 15) 1)
  (.seq (derefWordCell (E + 15) 0 (E + 14))
  (.seq (storeWordDeref (E + 14) (E + 13) 0)
  (.seq (addConstCell (E + 11) (E + 11) 1)
  (.seq (addConstCell (E + 13) (E + 13) 1) (subConstCell (E + 10) (E + 10) 1))))))))

@[expose] public def rtTarget37 (E : ℕ) : Stmt :=
  .seq (storeConstCell 0 (E + 15))
  (.seq (storeWordDeref (E + 15) (E + 13) 0)
  (.seq (addConstCell (E + 13) (E + 13) 1)
  (.seq (whileCell (E + 10) (rtBody37 E))
  (.seq (storeConstCell 0 (E + 15)) (storeWordDeref (E + 15) (E + 13) 0)))))

@[expose] public def rootScan37 (E : ℕ) : Stmt := .seq (rsScan37 E) (rtTarget37 E)

@[expose] public def Disj37 (a la b lb : ℕ) : Prop := a + la ≤ b ∨ b + lb ≤ a

@[expose] public def RsLayout {w : ℕ} (E N T I RS q : ℕ) : Prop :=
  E + 16 ≤ T ∧ E + 16 ≤ I ∧ E + 16 ≤ RS ∧ T + q < 2 ^ w ∧ I + q < 2 ^ w ∧ RS + N < 2 ^ w ∧
    N + 1 < 2 ^ w ∧ Disj37 RS N T q ∧ Disj37 RS N I q

@[expose] public def RsInv {w : ℕ} (E N T I RS : ℕ) (s : List (ℕ × ℕ)) (m0 : Mem w) (x j : ℕ)
    (mm : Mem w) : Prop :=
  x ≤ N ∧ j ≤ s.length ∧ Holds mm E (N - x) ∧ Holds mm (E + 1) (s.length - j) ∧
  Holds mm (E + 2) (T + j) ∧ Holds mm (E + 3) (I + j) ∧ Holds mm (E + 4) (rsId s j) ∧
  Holds mm (E + 5) (x + 1) ∧ Holds mm (E + 6) (RS + x) ∧
  (∀ e ∈ s.take j, e.1 ≤ x) ∧ (∀ x', x' < x → Holds mm (RS + x') (look 0 s x')) ∧
  Same 0 E m0 mm ∧ Same (E + 9) (E + 16) m0 mm ∧ Keeps (E + 16) RS (RS + N) m0 mm

private theorem seq_writes {a d : Stmt} {m m₁ m₂ : Mem w} {k₁ k₂ : ℕ}
    (ha : MemSpec a m (Writes k₁ m₁)) (hd : MemSpec d m₁ (Writes k₂ m₂)) :
    MemSpec (.seq a d) m (Writes (k₁ + k₂) m₂) :=
  MemSpec.bind ha fun k m' h ↦ by
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact hd.mono fun k m' h ↦ ⟨by rw [h.1], h.2⟩

set_option maxHeartbeats 400000 in

public theorem rsStep {E N T I RS : ℕ} {s : List (ℕ × ℕ)} {m0 mm : Mem w} {x j : ℕ}
    (lay : RsLayout (w := w) E N T I RS s.length) (str : Stream37 m0 T I s)
    (tl : ∀ e ∈ s, e.1 < 2 ^ w) (hI : RsInv E N T I RS s m0 x j mm) (hx : x < N) :
    MemSpec (rsBody37 E) mm fun k m' ↦ ∃ g : ℕ × ℕ, RsInv E N T I RS s m0 g.1 g.2 m' ∧
      (N - g.1) + (s.length - g.2) < (N - x) + (s.length - j) ∧
      k + 4 + 50 * ((N - g.1) + (s.length - g.2)) ≤ 50 * ((N - x) + (s.length - j)) := by
  obtain ⟨lT, lI, lR, fT, fI, fR, fN, dT, dI⟩ := lay
  unfold Disj37 at dT dI
  obtain ⟨hxN, hjq, c0, c1, c2, c3, c4, c5, c6, pre, done, sa, sb, kp⟩ := hI
  unfold rsBody37 rsFlag37
  rcases Nat.lt_or_ge j s.length with hj | hj
  · have nz : BitVec.ofNat w (s.length - j) ≠ 0 := ofNat_word_ne_zero (by omega) (by omega)
    have tj : Holds mm (T + j) s[j].1 :=
      (kp.read (by omega) (by omega) (by omega)).trans (str j hj).1
    have ij : Holds mm (I + j) s[j].2 :=
      (kp.read (by omega) (by omega) (by omega)).trans (str j hj).2
    have tlt := tl _ (List.getElem_mem hj)
    by_cases hle : s[j].1 < x + 1
    · mstep iteCell_nonzero_writes c1 nz (seq_writes (derefWordCell_spec (p := T + j) (off := 0)
        (dst := E + 8) c2 tj) (ltCell_spec_lt (dst := E + 7) (by cell_read) (by cell_read) hle))
      refine MemSpec.iteCell_nonzero (v := 1) (by cell_read) (one_ne_zero_word (by omega)) ?_
      unfold rsTake37
      mstep derefWordCell_spec (p := I + j) (off := 0) (dst := E + 4) (by cell_read) (by cell_read)
      mstep addConstCell_spec (dst := E + 2) (by cell_read)
      mstep addConstCell_spec (dst := E + 3) (by cell_read)
      mlast subConstCell_spec (dst := E + 1) (by cell_read)
      refine ⟨(x, j + 1), ⟨hxN, by omega, by cell_read [Holds],
        by cell_read [Holds, show s.length - j - 1 = s.length - (j + 1) by omega],
        by cell_read [Holds, show T + j + 1 = T + (j + 1) by omega],
        by cell_read [Holds, show I + j + 1 = I + (j + 1) by omega],
        by cell_read [Holds, rsId_succ s hj], by cell_read [Holds], by cell_read [Holds], ?_, ?_,
        by same_chain, by same_chain, by keeps_chain⟩, by simp only; omega, by simp only; omega⟩
      · intro e he
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact pre e he
        · omega
      · intro x' hx'
        have := done x' hx'
        unfold Holds at this ⊢
        cell_read
    · mstep iteCell_nonzero_writes c1 nz (seq_writes (derefWordCell_spec (p := T + j) (off := 0)
        (dst := E + 8) c2 tj) (ltCell_spec_ge (dst := E + 7) (by cell_read) (by cell_read) hle))
      refine MemSpec.iteCell_zero (by cell_read) ?_
      unfold rsEmit37
      mstep storeWordDeref_spec (p := RS + x) (off := 0) (src := E + 4) (by cell_read)
        (by cell_read)
      mstep addConstCell_spec (dst := E + 6) (by cell_read)
      mstep addConstCell_spec (dst := E + 5) (by cell_read)
      mlast subConstCell_spec (dst := E) (by cell_read)
      refine ⟨(x + 1, j), ⟨by omega, hjq, by cell_read [Holds, show N - x - 1 = N - (x + 1) by omega],
        by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
        by cell_read [Holds], by cell_read [Holds, show RS + x + 1 = RS + (x + 1) by omega],
        fun e he ↦ by have := pre e he; omega, ?_, by same_chain, by same_chain, by keeps_chain⟩,
        by simp only; omega, by simp only; omega⟩
      intro x' hx'
      rcases Nat.lt_or_ge x' x with lt | ge
      · have := done x' lt
        unfold Holds at this ⊢
        cell_read
      · have e : x' = x := by omega
        subst e
        rw [look_eq_rsId s pre (Or.inr ⟨hj, by omega⟩)]
        cell_read [Holds]
  · mstep iteCell_zero_writes (by rw [show s.length - j = 0 by omega] at c1; exact c1)
      (storeConstCell_spec (k := 0) (dst := E + 7))
    refine MemSpec.iteCell_zero (by cell_read) ?_
    unfold rsEmit37
    mstep storeWordDeref_spec (p := RS + x) (off := 0) (src := E + 4) (by cell_read) (by cell_read)
    mstep addConstCell_spec (dst := E + 6) (by cell_read)
    mstep addConstCell_spec (dst := E + 5) (by cell_read)
    mlast subConstCell_spec (dst := E) (by cell_read)
    refine ⟨(x + 1, j), ⟨by omega, hjq, by cell_read [Holds, show N - x - 1 = N - (x + 1) by omega],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds, show RS + x + 1 = RS + (x + 1) by omega],
      fun e he ↦ by have := pre e he; omega, ?_, by same_chain, by same_chain, by keeps_chain⟩,
      by simp only; omega, by simp only; omega⟩
    intro x' hx'
    rcases Nat.lt_or_ge x' x with lt | ge
    · have := done x' lt
      unfold Holds at this ⊢
      cell_read
    · have e : x' = x := by omega
      subst e
      rw [look_eq_rsId s pre (Or.inl hj)]
      cell_read [Holds]

public theorem rsLoop_spec {E N T I RS : ℕ} {s : List (ℕ × ℕ)} {m1 : Mem w}
    (lay : RsLayout (w := w) E N T I RS s.length) (str : Stream37 m1 T I s)
    (tl : ∀ e ∈ s, e.1 < 2 ^ w) (start : RsInv E N T I RS s m1 0 0 m1) :
    MemSpec (whileCell E (rsBody37 E)) m1 fun c m' ↦
      (∀ x, x < N → Holds m' (RS + x) (look 0 s x)) ∧ Same 0 E m1 m' ∧
      Same (E + 9) (E + 16) m1 m' ∧ Keeps (E + 16) RS (RS + N) m1 m' ∧
      c ≤ 50 * (N + s.length) + 3 := by
  have lay' := lay
  obtain ⟨lT, lI, lR, fT, fI, fR, fN, dT, dI⟩ := lay'
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ × ℕ)
    (fun g m ↦ RsInv E N T I RS s m1 g.1 g.2 m) (fun g ↦ (N - g.1) + (s.length - g.2))
    (fun g ↦ 50 * ((N - g.1) + (s.length - g.2))) (by omega) (fun g m hI ↦ ⟨_, hI.2.2.1⟩) ?_
    (g := (0, 0)) start) ?_
  · rintro ⟨x, j⟩ m v hI hv hz
    have c0 : Holds m E (N - x) := hI.2.2.1
    have hx : x < N := by
      by_contra hn
      have e := Value.word.inj (Option.some.inj (hv.symm.trans c0))
      rw [show N - x = 0 by omega] at e
      exact hz e
    exact rsStep lay str tl hI hx
  · rintro c m' ⟨⟨x, j⟩, hI, hz, hc⟩
    obtain ⟨hxN, -, c0, -, -, -, -, -, -, -, done, sa, sb, kp⟩ := hI
    have hxe : x = N := by
      by_contra hn
      have e := Value.word.inj (Option.some.inj (hz.symm.trans c0))
      exact ofNat_word_ne_zero (show 0 < N - x by simp only at hxN; omega) (by omega) e.symm
    subst hxe
    exact ⟨done, sa, sb, kp, by simpa using hc⟩

public theorem rsScan37_spec {E N T I RS : ℕ} {s : List (ℕ × ℕ)} {mm : Mem w}
    (lay : RsLayout (w := w) E N T I RS s.length) (str : Stream37 mm T I s)
    (tl : ∀ e ∈ s, e.1 < 2 ^ w) (c0 : Holds mm E N) (c1 : Holds mm (E + 1) s.length)
    (c2 : Holds mm (E + 2) T) (c3 : Holds mm (E + 3) I) (c6 : Holds mm (E + 6) RS) :
    MemSpec (rsScan37 E) mm fun c m' ↦
      (∀ x, x < N → Holds m' (RS + x) (look 0 s x)) ∧ Holds m' (E + 9) RS ∧
      Holds m' (E + 10) N ∧ Same 0 E mm m' ∧ Same (E + 11) (E + 16) mm m' ∧
      Keeps (E + 16) RS (RS + N) mm m' ∧ c ≤ 50 * (N + s.length) + 17 := by
  have lay' := lay
  obtain ⟨lT, lI, lR, fT, fI, fR, fN, dT, dI⟩ := lay'
  unfold rsScan37
  mstep copyWordCell_spec (dst := E + 10) c0
  mstep copyWordCell_spec (dst := E + 9) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := E + 4)
  mstep storeConstCell_spec (k := 1) (dst := E + 5)
  refine MemSpec.mono (rsLoop_spec lay (str.congr fun j hj ↦ ⟨by cell_read, by cell_read⟩) tl
    ⟨by omega, by omega, by cell_read [Holds, Nat.sub_zero], by cell_read [Holds, Nat.sub_zero],
      by cell_read [Holds, Nat.add_zero], by cell_read [Holds, Nat.add_zero],
      by cell_read [Holds, rsId, List.take_zero, List.foldl_nil], by cell_read [Holds],
      by cell_read [Holds, Nat.add_zero], by simp, fun x hx ↦ absurd hx (Nat.not_lt_zero _),
      Same.refl _ _ _, Same.refl _ _ _, Keeps.refl _ _ _ _⟩) ?_
  rintro c m' ⟨done, sa, sb, kp, hc⟩
  refine ⟨done, (sb.read (by omega) (by omega) (by omega)).trans (by cell_read),
    (sb.read (by omega) (by omega) (by omega)).trans (by cell_read), ?_, ?_, ?_, by omega⟩
  · exact fun x fx l u ↦ (sa.read fx l u).trans (by cell_read)
  · exact fun x fx l u ↦ (sb.read fx (by omega) u).trans (by cell_read)
  · exact fun x fx l u ↦ (kp.read fx l u).trans (by cell_read)

public theorem rtVal_zero (s : List (ℕ × ℕ)) (μ : List ℕ) : rtVal s μ 0 = 0 := rfl

public theorem rtVal_succ (s : List (ℕ × ℕ)) {μ : List ℕ} {j : ℕ} (hj : j < μ.length) :
    rtVal s μ (j + 1) = look 0 s μ[j] := by
  simp [rtVal, tcol, List.getElem?_eq_getElem hj]

public theorem rtVal_last (s : List (ℕ × ℕ)) (μ : List ℕ) : rtVal s μ (μ.length + 1) = 0 := by
  simp [rtVal, tcol]

@[expose] public def RtLayout {w : ℕ} (E N RS RT TB P np : ℕ) : Prop :=
  E + 16 ≤ RT ∧ E + 16 ≤ TB ∧ E + 16 ≤ P ∧ E + 16 ≤ RS ∧ RT + N + 2 < 2 ^ w ∧ TB + N < 2 ^ w ∧
    P + np < 2 ^ w ∧ RS + N < 2 ^ w ∧ Disj37 RT (N + 2) TB N ∧ Disj37 RT (N + 2) P np ∧
    Disj37 RT (N + 2) RS N

@[expose] public def RtInv {w : ℕ} (E N RS RT TB P : ℕ) (s : List (ℕ × ℕ)) (μ : List ℕ)
    (m0 : Mem w) (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ N ∧ Holds mm (E + 10) i ∧ Holds mm (E + 11) (TB + (N - i)) ∧ Holds mm (E + 12) P ∧
  Holds mm (E + 9) RS ∧ Holds mm (E + 13) (RT + 1 + (N - i)) ∧
  (∀ j, j ≤ N - i → Holds mm (RT + j) (rtVal s μ j)) ∧
  Same 0 E m0 mm ∧ Keeps (E + 16) RT (RT + N + 2) m0 mm

set_option maxHeartbeats 400000 in

public theorem rtStep {E N RS RT TB P np : ℕ} {s : List (ℕ × ℕ)} {μ : List ℕ} {tv : ℕ → ℕ}
    {m0 mm : Mem w} {i : ℕ} (lay : RtLayout (w := w) E N RS RT TB P np) (hμ : μ.length = N)
    (hμN : ∀ j (hj : j < μ.length), μ[j] < N)
    (inp : ∀ j (hj : j < μ.length), Holds m0 (TB + j) (tv j) ∧ tv j < np ∧
      Holds m0 (P + tv j) μ[j])
    (src : ∀ x, x < N → Holds m0 (RS + x) (look 0 s x))
    (hI : RtInv E N RS RT TB P s μ m0 (i + 1) mm) :
    MemSpec (rtBody37 E) mm fun c m' ↦ RtInv E N RS RT TB P s μ m0 i m' ∧ c ≤ 62 := by
  obtain ⟨lRT, lTB, lP, lRS, fRT, fTB, fP, fRS, d1, d2, d3⟩ := lay
  unfold Disj37 at d1 d2 d3
  obtain ⟨hi, c10, c11, c12, c9, c13, done, sa, kp⟩ := hI
  obtain ⟨j, hj⟩ : ∃ j, N - (i + 1) = j := ⟨_, rfl⟩
  rw [hj] at c11 c13
  have hjN : j < μ.length := by omega
  obtain ⟨t1, t2, t3⟩ := inp j hjN
  have x1 := hμN j hjN
  have tb : Holds mm (TB + j) (tv j) := (kp.read (by omega) (by omega) (by omega)).trans t1
  have pp : Holds mm (P + tv j) μ[j] := (kp.read (by omega) (by omega) (by omega)).trans t3
  have rs : Holds mm (RS + μ[j]) (look 0 s μ[j]) :=
    (kp.read (by omega) (by omega) (by omega)).trans (src _ x1)
  unfold rtBody37
  mstep derefWordCell_spec (p := TB + j) (off := 0) (dst := E + 14) c11 tb
  mstep bumpCell_spec (dst := E + 14) (mult := 1) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P + tv j) (off := 0) (dst := E + 15) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := E + 15) (mult := 1) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := RS + μ[j]) (off := 0) (dst := E + 14) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (p := RT + 1 + j) (off := 0) (src := E + 14) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (dst := E + 11) (by cell_read)
  mstep addConstCell_spec (dst := E + 13) (by cell_read)
  mlast subConstCell_spec (dst := E + 10) (by cell_read)
  have hNi : N - i = j + 1 := by omega
  refine ⟨⟨by omega, by cell_read [Holds, show i + 1 - 1 = i by omega],
    by cell_read [Holds, hNi, show TB + j + 1 = TB + (j + 1) by omega], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds, hNi, show RT + 1 + j + 1 = RT + 1 + (j + 1) by omega],
    ?_, by same_chain, by keeps_chain⟩, by omega⟩
  intro j' hj'
  rw [hNi] at hj'
  rcases Nat.lt_or_ge j' (j + 1) with lt | ge
  · have := done j' (by omega)
    unfold Holds at this ⊢
    cell_read
  · have e : j' = j + 1 := by omega
    subst e
    rw [rtVal_succ s hjN, show RT + (j + 1) = RT + 1 + j + 0 by omega]
    cell_read [Holds]

public theorem rtTarget37_spec {E N RS RT TB P np : ℕ} {s : List (ℕ × ℕ)} {μ : List ℕ}
    {tv : ℕ → ℕ} {mm : Mem w} (lay : RtLayout (w := w) E N RS RT TB P np) (hμ : μ.length = N)
    (hμN : ∀ j (hj : j < μ.length), μ[j] < N)
    (inp : ∀ j (hj : j < μ.length), Holds mm (TB + j) (tv j) ∧ tv j < np ∧
      Holds mm (P + tv j) μ[j])
    (src : ∀ x, x < N → Holds mm (RS + x) (look 0 s x))
    (c9 : Holds mm (E + 9) RS) (c10 : Holds mm (E + 10) N) (c11 : Holds mm (E + 11) TB)
    (c12 : Holds mm (E + 12) P) (c13 : Holds mm (E + 13) RT) :
    MemSpec (rtTarget37 E) mm fun c m' ↦
      (∀ j, j ≤ N + 1 → Holds m' (RT + j) (rtVal s μ j)) ∧ Same 0 E mm m' ∧
      Keeps (E + 16) RT (RT + N + 2) mm m' ∧ c ≤ 66 * N + 29 := by
  have lay' := lay
  obtain ⟨lRT, lTB, lP, lRS, fRT, fTB, fP, fRS, d1, d2, d3⟩ := lay'
  unfold rtTarget37
  mstep storeConstCell_spec (k := 0) (dst := E + 15)
  mstep storeWordDeref_spec (p := RT) (off := 0) (src := E + 15) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := E + 13) (by cell_read)
  refine MemSpec.bind (MemSpec.countdown_const (c := 62)
    (RtInv E N RS RT TB P s μ mm) (by omega) (fun i m hI ↦ ⟨by have := hI.1; omega, hI.2.1⟩)
    (fun i m hI ↦ rtStep lay hμ hμN inp src hI) (N := N)
    ⟨le_rfl, by cell_read [Holds], by cell_read [Holds, Nat.sub_self, Nat.add_zero],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds, Nat.sub_self, Nat.add_zero],
      fun j hj ↦ by
        rw [Nat.sub_self] at hj
        have e : j = 0 := by omega
        subst e
        rw [rtVal_zero]
        cell_read [Holds],
      by same_chain, by keeps_chain⟩) ?_
  rintro c₁ m₁ ⟨⟨-, -, -, -, -, c13', done, sa, kp⟩, hc⟩
  rw [Nat.sub_zero] at c13' done
  mstep storeConstCell_spec (k := 0) (dst := E + 15)
  mlast storeWordDeref_spec (p := RT + 1 + N) (off := 0) (src := E + 15) (by cell_read)
    (by cell_read)
  refine ⟨fun j hj ↦ ?_, by same_chain, by keeps_chain, by omega⟩
  rcases Nat.lt_or_ge j (N + 1) with lt | ge
  · have := done j (by omega)
    unfold Holds at this ⊢
    cell_read
  · have e : j = N + 1 := by omega
    subst e
    have hl := rtVal_last s μ
    rw [hμ] at hl
    rw [hl, show RT + (N + 1) = RT + 1 + N + 0 by omega]
    cell_read [Holds]

@[expose] public def RootLayout37 {w : ℕ} (E N T I RS RT TB P q np : ℕ) : Prop :=
  RsLayout (w := w) E N T I RS q ∧ RtLayout (w := w) E N RS RT TB P np ∧
    Disj37 RS N TB N ∧ Disj37 RS N P np

public theorem rootScan37_spec {E N T I RS RT TB P np : ℕ} {s : List (ℕ × ℕ)} {μ : List ℕ}
    {tv : ℕ → ℕ} {mm : Mem w} (lay : RootLayout37 (w := w) E N T I RS RT TB P s.length np)
    (str : Stream37 mm T I s) (tl : ∀ e ∈ s, e.1 < 2 ^ w) (hμ : μ.length = N)
    (hμN : ∀ j (hj : j < μ.length), μ[j] < N)
    (inp : ∀ j (hj : j < μ.length), Holds mm (TB + j) (tv j) ∧ tv j < np ∧
      Holds mm (P + tv j) μ[j])
    (c0 : Holds mm E N) (c1 : Holds mm (E + 1) s.length) (c2 : Holds mm (E + 2) T)
    (c3 : Holds mm (E + 3) I) (c6 : Holds mm (E + 6) RS) (c11 : Holds mm (E + 11) TB)
    (c12 : Holds mm (E + 12) P) (c13 : Holds mm (E + 13) RT) :
    MemSpec (rootScan37 E) mm fun c m' ↦
      (∀ x, x < N → Holds m' (RS + x) (look 0 s x)) ∧
      (∀ j, j ≤ N + 1 → Holds m' (RT + j) (rtVal s μ j)) ∧ Same 0 E mm m' ∧
      (∀ a, a < 2 ^ w → E + 16 ≤ a → (a < RS ∨ RS + N ≤ a) → (a < RT ∨ RT + N + 2 ≤ a) →
        m' (BitVec.ofNat w a) = mm (BitVec.ofNat w a)) ∧
      c ≤ 116 * N + 50 * s.length + 46 := by
  obtain ⟨ls, lt, e1, e2⟩ := lay
  have lt' := lt
  obtain ⟨lRT, lTB, lP, lRS, fRT, fTB, fP, fRS, d1, d2, d3⟩ := lt'
  unfold Disj37 at e1 e2 d3
  unfold rootScan37
  refine MemSpec.bind (rsScan37_spec ls str tl c0 c1 c2 c3 c6) ?_
  rintro c₁ m₁ ⟨done, c9, c10, sa, sb, kp, hc₁⟩
  have inp₁ : ∀ j (hj : j < μ.length), Holds m₁ (TB + j) (tv j) ∧ tv j < np ∧
      Holds m₁ (P + tv j) μ[j] := fun j hj ↦ by
    obtain ⟨a, b, c⟩ := inp j hj
    exact ⟨(kp.read (by omega) (by omega) (by omega)).trans a, b,
      (kp.read (by omega) (by omega) (by omega)).trans c⟩
  refine MemSpec.mono (rtTarget37_spec lt hμ hμN inp₁ done c9 c10
    (c11.of_same sb (by omega) (by omega) (by omega)) (c12.of_same sb (by omega) (by omega) (by omega))
    (c13.of_same sb (by omega) (by omega) (by omega))) ?_
  rintro c₂ m₂ ⟨tgt, sa₂, kp₂, hc₂⟩
  refine ⟨fun x hx ↦ (kp₂.read (by omega) (by omega) (by omega)).trans (done x hx), tgt,
    sa.trans sa₂, fun a fa ea h1 h2 ↦ (kp₂.read fa ea h2).trans (kp.read fa ea h1), by omega⟩

public theorem rootScan37_cid (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (x j : ℕ) :
    look 0 (lvl R H H 0) x = cid R H H 0 (some x) ∧
      rtVal (lvl R H H 0) μ j = cid R H H 0 (tcol μ j) := ⟨rfl, rfl⟩

public theorem rootTarget_inputs {n : ℕ} {so ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {TB P : ℕ}
    {m : Mem w} (tw : PositionWords TB ((restrictOrder ta G).map Fin.val) m)
    (pos : ∀ x ∈ G, Holds m (P + x) (localRank so G x)) :
    (tgtList so ta G).length = G.card ∧
    (∀ j (hj : j < (tgtList so ta G).length), (tgtList so ta G)[j] < G.card) ∧
    ∀ j (hj : j < (tgtList so ta G).length),
      Holds m (TB + j) (((restrictOrder ta G).map Fin.val).getD j 0) ∧
      ((restrictOrder ta G).map Fin.val).getD j 0 < n ∧
      Holds m (P + ((restrictOrder ta G).map Fin.val).getD j 0) (tgtList so ta G)[j] := by
  have hl := tgtList_length so ta G
  refine ⟨hl, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj' : j < (restrictOrder ta G).length := by rw [restrictOrder_length]; omega
    have hv : (restrictOrder ta G)[j] ∈ G := (mem_restrictOrder ta G _).mp (List.getElem_mem hj')
    simp only [tgtList, List.getElem_map]
    exact localRank_lt_card so G hv
  · have hj' : j < (restrictOrder ta G).length := by rw [restrictOrder_length]; omega
    have hv : (restrictOrder ta G)[j] ∈ G := (mem_restrictOrder ta G _).mp (List.getElem_mem hj')
    have eg : ((restrictOrder ta G).map Fin.val).getD j 0 = ((restrictOrder ta G)[j]).val := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
    rw [eg]
    refine ⟨?_, ((restrictOrder ta G)[j]).isLt, ?_⟩
    · have := tw j (by simpa using hj')
      simpa using this
    · simp only [tgtList, List.getElem_map]
      exact pos _ hv

end RootScan

section Controls

variable {w : ℕ}

public theorem lvl_vals {R : ℕ → List (ℕ × ℕ)} {m H N U W : ℕ}
    (hR : ∀ i, CanonicalRuns (R i)) (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N)
    (hpad : ∀ t, m ≤ t → R t = []) (hm : m ≤ 2 ^ H) (hU : 2 * Ls R m + 2 ≤ U) (hNW : N < W) :
    ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ x ∈ lvl R H h k, x.1 < W ∧ x.2 < U := by
  intro h hh k hk x hx
  refine ⟨lt_of_le_of_lt (lvl_pos_le hR hN H h k x hx) hNW, ?_⟩
  cases h with
  | zero =>
    have hx' : x ∈ (leafEv (R k)).map fun e ↦ (e.1, e.2.toNat) := hx
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hx'
    cases b <;> simp <;> omega
  | succ h' =>
    rw [lvl_succ, relabel] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hmem : e.2 ∈ dictAt R H h' := by
      unfold dictAt dict
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_range.mpr hk,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)⟩)
    have h1 := rnk_lt_card hmem
    have h2 := dictAt_card_le hpad hm hh
    simp only
    omega

public theorem an6_equal_roots (c N : ℕ) (μ : List ℕ) :
    (∀ x, look 0 [(0, c)] x = c) ∧ (∀ j, 1 ≤ j → j ≤ μ.length → rtVal [(0, c)] μ j = c) ∧
    116 * N + 50 * [(0, c)].length + 46 ≤ 120 * (N + 1) := by
  have hl : ∀ x, look 0 [(0, c)] x = c := fun x ↦ by simp [look_cons]
  refine ⟨hl, fun j h1 h2 ↦ ?_, by simp; omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [rtVal_succ _ (by omega)]
  exact hl _

set_option maxHeartbeats 400000 in

public theorem an10_stale_free {C SD HS HL ET EI ilo ihi DIR W0 cap m M H U Rd : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm g : Mem w}
    (lay : TbLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 cap m M H R ptr)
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
    (c87 : Holds mm (C + 87) DIR) (hin : ihi ≤ DIR ∨ W0 + H * tbS cap M ≤ ilo)
    (stale : ∀ a, a < 2 ^ w → (a < DIR ∨ W0 + H * tbS cap M ≤ a) →
      g (BitVec.ofNat w a) = mm (BitVec.ofNat w a)) :
    MemSpec (treeBuild37 C) g fun c m' ↦
      Stream37 m' (tbB W0 cap M (H - 1) + 1) (tbB W0 cap M (H - 1) + 5 * cap + 2 * M + 7)
        (lvl R H H 0) ∧ ArenaOk37 m' DIR R H ∧
      c ≤ 262 * M + 70 * Ls R m + H * ((40 * Ls R m + 43) * Rd + 1000 * Ls R m + 755) + 51 := by
  have lay' := lay
  obtain ⟨⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩, h1, h2, h3, h4, h5⟩ := lay'
  have hSH : 0 ≤ H * tbS cap M := Nat.zero_le _
  have low : ∀ a v, a < DIR → Holds mm a v → Holds g a v := fun a v ha hv ↦
    (stale a (by omega) (Or.inl ha)).trans hv
  have inR : ∀ a, ilo ≤ a → a < ihi → g (BitVec.ofNat w a) = mm (BitVec.ofNat w a) :=
    fun a h1 h2 ↦ stale a (by omega) (by omega)
  refine MemSpec.mono (treeBuild37_spec lay hH hM hcap hpad hU vals room digits
    (fun t ht ↦ ?_) (low _ _ (by omega) c0) (low _ _ (by omega) c1) (low _ _ (by omega) c2)
    (low _ _ (by omega) c3) (low _ _ (by omega) c5) (low _ _ (by omega) c6)
    (low _ _ (by omega) c76) (low _ _ (by omega) c82) (low _ _ (by omega) c83)
    (low _ _ (by omega) c84) (low _ _ (by omega) c85) (low _ _ (by omega) c86)
    (low _ _ (by omega) c87)) ?_
  · obtain ⟨a, b, c⟩ := dir t ht
    obtain ⟨pl, ph⟩ := lp t ht
    exact ⟨(inR _ (by omega) (by omega)).trans a, (inR _ (by omega) (by omega)).trans b,
      runPairWords_of_frame c fun x hx1 hx2 ↦ inR x (by omega) (by omega)⟩
  · rintro c m' ⟨st, -, -, -, -, ar, -, -, -, hc⟩
    exact ⟨st, ar, hc⟩

public theorem treeBuild37_spec_ell {n C SD HS HL ET EI ilo ihi DIR W0 cap m U : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {mm : Mem w}
    (lay : TbLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 cap m (2 ^ Nat.clog 2 (n + 2))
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
    (c87 : Holds mm (C + 87) DIR) :
    MemSpec (treeBuild37 C) mm fun c m' ↦
      Stream37 m' (tbB W0 cap (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2) - 1) + 1)
        (tbB W0 cap (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2) - 1) + 5 * cap +
          2 * 2 ^ Nat.clog 2 (n + 2) + 7)
        (lvl R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) 0) ∧
      ArenaOk37 m' DIR R (Nat.clog 2 (n + 2)) ∧
      c ≤ 12000 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (Ls R m + 1)) :=
  MemSpec.mono (treeBuild37_spec lay (Nat.clog_pos (by norm_num) (by omega)) rfl hcap hpad hU vals
    room digits dir c0 c1 c2 c3 c5 c6 c76 c82 c83 c84 c85 c86 c87)
    fun _ _ h ↦ ⟨h.1, h.2.2.2.2.2.1, treeBuild37_cost_ell h.2.2.2.2.2.2.2.2.2⟩

end Controls

end BeyondImp037TreeBuild

#print axioms BeyondImp037TreeBuild.ArenaUpTo37.arenaOk
#print axioms BeyondImp037TreeBuild.tbB_succ
#print axioms BeyondImp037TreeBuild.tbB_le
#print axioms BeyondImp037TreeBuild.tbB_ge
#print axioms BeyondImp037TreeBuild.tbB_top
#print axioms BeyondImp037TreeBuild.tbPtrs37_spec
#print axioms BeyondImp037TreeBuild.tbLoad37_spec
#print axioms BeyondImp037TreeBuild.tbTail37_spec
#print axioms BeyondImp037TreeBuild.tbInit37_spec
#print axioms BeyondImp037TreeBuild.LvAt37.congr
#print axioms BeyondImp037TreeBuild.level37_lvAt
#print axioms BeyondImp037TreeBuild.ArenaUpTo37.congr
#print axioms BeyondImp037TreeBuild.keeps_of_same_top
#print axioms BeyondImp037TreeBuild.sum_pow_two_lt
#print axioms BeyondImp037TreeBuild.tbStep_step
#print axioms BeyondImp037TreeBuild.tbB_zero
#print axioms BeyondImp037TreeBuild.tbLoopCost_eq
#print axioms BeyondImp037TreeBuild.treeBuild37_spec
#print axioms BeyondImp037TreeBuild.treeBuild37_cost_le
#print axioms BeyondImp037TreeBuild.treeBuild37_cost_ell
#print axioms BeyondImp037TreeBuild.look_append_le
#print axioms BeyondImp037TreeBuild.rsId_succ
#print axioms BeyondImp037TreeBuild.look_eq_rsId
#print axioms BeyondImp037TreeBuild.rsStep
#print axioms BeyondImp037TreeBuild.rsLoop_spec
#print axioms BeyondImp037TreeBuild.rsScan37_spec
#print axioms BeyondImp037TreeBuild.rtVal_zero
#print axioms BeyondImp037TreeBuild.rtVal_succ
#print axioms BeyondImp037TreeBuild.rtVal_last
#print axioms BeyondImp037TreeBuild.rtStep
#print axioms BeyondImp037TreeBuild.rtTarget37_spec
#print axioms BeyondImp037TreeBuild.rootScan37_spec
#print axioms BeyondImp037TreeBuild.rootScan37_cid
#print axioms BeyondImp037TreeBuild.rootTarget_inputs
#print axioms BeyondImp037TreeBuild.lvl_vals
#print axioms BeyondImp037TreeBuild.an6_equal_roots
#print axioms BeyondImp037TreeBuild.an10_stale_free
#print axioms BeyondImp037TreeBuild.treeBuild37_spec_ell
