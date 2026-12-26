module

public import BeyondImp038DescSetupAudit
public import BeyondImp038DenseCallSpecAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038CallSetup
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038SrcMachine
  BeyondImp038DescMachine BeyondImp038OpMachine BeyondImp038TaggedDesc BeyondImp038EventStream
  BeyondImp038Dyn BeyondImp038DynOr BeyondImp038DescSetup BeyondImp038DynOp
  BeyondImp038DenseCallSpec BeyondImp037ConvMath BeyondImp037Decode BeyondImp037Level
  BeyondImp036Loop

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel, Nat.add_zero])

@[expose] public def callIn38 : ℕ := 496

@[expose] public def callD38 : ℕ := 512

@[expose] public def callC38 : ℕ := 640

@[expose] public def callT38 : ℕ := 704

@[expose] public def SetupWin38 (a : ℕ) : Prop :=
  (64 ≤ a ∧ a < 120) ∨ (123 ≤ a ∧ a < 146) ∨ (512 ≤ a ∧ a < 620)

@[expose] public def callMap38 : List (ℕ × ℕ) :=
  [(64, 120), (120, 123), (123, 146), (496, 506), (512, 615), (616, 620), (640, 673), (704, 750)]

public theorem callMap38_sorted : callMap38.Pairwise (fun p q ↦ p.2 ≤ q.1) := by decide

public theorem seg_mono38 {n n' : ℕ} (h : n ≤ n') : seg n ≤ seg n' := by
  rw [seg_eq, seg_eq]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num)
    (Nat.clog_mono_right 2 (by omega))) 88

public theorem seg_big38 (n : ℕ) : 2 ^ 88 ≤ seg n := by
  rw [seg_eq]
  have h : 2 ≤ 2 ^ Nat.clog 2 (n + 2) :=
    le_trans (by omega) (Nat.le_pow_clog (by norm_num) (n + 2))
  exact Nat.pow_le_pow_left h 88

public theorem admissible38 (n t g : ℕ) {a : ℕ} (h : a < 176 ∨ (256 ≤ a ∧ a < 750)) :
    (a < 176 ∨ (256 ≤ a ∧ a < seg n)) ∧ denseUnionWrites38 n t g a ∧ ¬ (176 ≤ a ∧ a < 185) ∧
      ¬ (sv36 n ≤ a ∧ a < sv36 n + 3) ∧ a < segBase n arenaSeg38 ∧ ¬ InHeader38 n a ∧
      ¬ InNs38 n t g a ∧ ¬ InWs38 n a := by
  have big := seg_big38 n
  obtain ⟨e37, e38, -, -, s256⟩ := seg38_facts n
  have hreg : a < 176 ∨ (256 ≤ a ∧ a < seg n) := by omega
  have hw := scratch38_in_frame (t := t) (g := g) hreg
  refine ⟨hreg, hw, fun h ↦ caller38_off_frame (Or.inl h) hw,
    fun h ↦ caller38_off_frame (Or.inr h) hw, by rw [e37]; omega, ?_, ?_, ?_⟩
  · unfold InHeader38; omega
  · unfold InNs38 nsBase38; omega
  · unfold InWs38 wsBase38; rw [e38]; omega

public theorem callRegion38_ok (n t g : ℕ) {p : ℕ × ℕ} (hp : p ∈ callMap38) {a : ℕ}
    (h1 : p.1 ≤ a) (h2 : a < p.2) :
    (a < 176 ∨ (256 ≤ a ∧ a < seg n)) ∧ denseUnionWrites38 n t g a ∧ ¬ (176 ≤ a ∧ a < 185) ∧
      ¬ (sv36 n ≤ a ∧ a < sv36 n + 3) ∧ a < segBase n arenaSeg38 ∧ ¬ InHeader38 n a ∧
      ¬ InNs38 n t g a ∧ ¬ InWs38 n a := by
  refine admissible38 n t g ?_
  simp only [callMap38, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> omega

public theorem setupWin38_ok (n t g : ℕ) {a : ℕ} (h : SetupWin38 a) :
    (denseUnionWrites38 n t g a ∧ ¬ (176 ≤ a ∧ a < 185) ∧ a < segBase n arenaSeg38 ∧
      ¬ InHeader38 n a ∧ ¬ InNs38 n t g a ∧ ¬ InWs38 n a) ∧
      ¬ (120 ≤ a ∧ a < 123) ∧ ¬ (496 ≤ a ∧ a < 506) ∧ 64 ≤ a := by
  unfold SetupWin38 at h
  obtain ⟨-, w1, w2, -, w3, w4, w5, w6⟩ := admissible38 n t g (a := a) (by omega)
  exact ⟨⟨w1, w2, w3, w4, w5, w6⟩, by omega, by omega, by omega⟩

public theorem callD38_low (n : ℕ) : callD38 + 103 ≤ segBase n arenaSeg38 := by
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  unfold callD38; omega

public theorem callC38_low (n N : ℕ) : callC38 + 33 ≤ opO38 n N :=
  rgC38_low (by obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n; unfold callC38; omega)

@[expose] public def copyRun38 (src dst : ℕ) : ℕ → Stmt
  | 0 => .prim (.wordConst 0 0)
  | c + 1 => .seq (copyWordCell src dst) (copyRun38 (src + 1) (dst + 1) c)

section Copy
variable {w : ℕ}

public theorem copyRun38_spec (c : ℕ) :
    ∀ (src dst : ℕ) (v : ℕ → ℕ) (m : Mem w), (∀ i, i < c → Holds m (src + i) (v i)) →
      src + c ≤ 2 ^ w → dst + c ≤ 2 ^ w → (src + c ≤ dst ∨ dst + c ≤ src) →
      MemSpec (copyRun38 src dst c) m fun cost m' ↦
        (∀ i, i < c → Holds m' (dst + i) (v i)) ∧
        Only (fun x ↦ dst ≤ x ∧ x < dst + c) m m' ∧ cost = 4 * c + 1 := by
  induction c with
  | zero =>
    intro src dst v m _ _ _ _
    refine MemSpec.mono (Q₁ := fun k m' ↦ k = 1 ∧ m' = m) ?_ ?_
    · intro tape cursor σ hσ
      exact ⟨1, _, Exec.wordConst 0 (Nat.two_pow_pos w), rfl, by simp [hσ]⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨fun i h ↦ absurd h (by omega), fun _ _ _ ↦ rfl, rfl⟩
  | succ c ih =>
    intro src dst v m hv fs fd hd
    refine MemSpec.bind (copyWordCell_spec (hv 0 (by omega)) (by omega) (by omega)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine MemSpec.mono (ih (src + 1) (dst + 1) (fun i ↦ v (i + 1)) _ (fun i hi ↦ ?_)
      (by omega) (by omega) (by omega)) ?_
    · have := hv (i + 1) (by omega)
      simp only [Holds] at this ⊢
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        show src + 1 + i = src + (i + 1) by omega]
      exact this
    · rintro cost m' ⟨hh, ho, rfl⟩
      refine ⟨fun i hi ↦ ?_, fun x fx nx ↦ ?_, by ring⟩
      · rcases i with _ | j
        · simp only [Holds, Nat.add_zero]
          rw [ho dst (by omega) (by omega), cellUpdate_same]
        · have := hh j (by omega)
          rwa [show dst + 1 + j = dst + (j + 1) by omega] at this
      · rw [ho x fx (by omega), cellUpdate_other _ _ fx (by omega) (by omega)]

end Copy

@[expose] public def tailA38 : Stmt :=
  .seq (addRun38 567 557 9 6) (.seq (copyWordCell 130 573)
    (.seq (wordOpCells .add 574 130 125) (addRun38 575 550 42 12)))

@[expose] public def tailB38 : Stmt :=
  .seq (copyWordCell 496 587) (.seq (copyWordCell 497 588) (.seq (addConstCell 589 497 1)
  (.seq (storeConstCell 37 616) (.seq (wordOpCells .mul 616 616 129)
  (.seq (copyWordCell 616 590) (.seq (wordOpCells .add 591 616 497)
  (.seq (wordOpCells .add 592 591 497) (.seq (addConstCell 593 592 1)
  (.seq (wordOpCells .add 594 592 589) (.seq (addConstCell 619 589 1)
  (.seq (wordOpCells .add 595 592 619) (.seq (storeConstCell 1 617)
  (.seq (wordOpCells .shiftLeft 617 617 496) (.seq (wordOpCells .mul 618 589 617)
  (.seq (wordOpCells .add 596 595 618) (.seq (addConstCell 597 619 1)
  (.seq (wordOpCells .add 597 597 618) (.seq (wordOpCells .add 598 596 619)
  (.seq (wordOpCells .add 619 598 618) (addRun38 599 619 0 7))))))))))))))))))))

@[expose] public def tailC38 : Stmt :=
  .seq (copyWordCell 498 606) (.seq (wordOpCells .add 607 498 499)
  (.seq (wordOpCells .add 607 607 499) (.seq (copyWordCell 499 608)
  (.seq (copyWordCell 502 609) (.seq (copyWordCell 500 610)
  (.seq (wordOpCells .add 611 500 501) (.seq (wordOpCells .add 611 611 501)
  (.seq (copyWordCell 501 612) (.seq (copyWordCell 503 613) (copyWordCell 504 614))))))))))

@[expose] public def opTail38 : Stmt := .seq tailA38 (.seq tailB38 tailC38)

@[expose] public def opDescFill38 : Stmt :=
  .seq nsParams38 (.seq keyBitsP38 (.seq orDescFill38 (.seq (copyRun38 64 512 55) opTail38)))

section Tail
variable {w : ℕ}

public theorem tailA38_spec {W X B Z : ℕ} {m : Mem w} (hW : Holds m 557 W) (hX : Holds m 550 X)
    (hB : Holds m 130 B) (hZ : Holds m 125 Z) (cells : 1024 ≤ 2 ^ w) :
    MemSpec tailA38 m fun c m' ↦ (∀ i, i < 6 → Holds m' (567 + i) (W + (9 + i))) ∧
      Holds m' 573 B ∧ Holds m' 574 (B + Z) ∧ (∀ i, i < 12 → Holds m' (575 + i) (X + (42 + i))) ∧
      Only (fun a ↦ 567 ≤ a ∧ a < 587) m m' ∧ c = 121 := by
  unfold tailA38
  refine MemSpec.bind (addRun38_spec 6 567 9 m hW (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c1 m1 ⟨r1, o1, rfl⟩
  have hB1 : Holds m1 130 B := (o1 130 (by omega) (by omega)).trans hB
  have hZ1 : Holds m1 125 Z := (o1 125 (by omega) (by omega)).trans hZ
  have hX1 : Holds m1 550 X := (o1 550 (by omega) (by omega)).trans hX
  mstep copyWordCell_spec hB1
  mstep add38 (a := B) (b := Z) (v := B + Z) (by hread) (by hread) rfl
  refine MemSpec.mono (addRun38_spec 12 575 42 _ (by hread) (by omega) (by omega) (by omega)
    (by omega)) ?_
  rintro c4 m' ⟨r4, o4, rfl⟩
  refine ⟨fun i hi ↦ (o4 _ (by omega) (by omega)).trans ?_, (o4 _ (by omega) (by omega)).trans ?_,
    (o4 _ (by omega) (by omega)).trans ?_, r4, ?_, rfl⟩
  · have := r1 i hi
    simp only [Holds] at this ⊢
    simp (disch := omega) only [cellUpdate_other]
    exact this
  · hread
  · hread
  · refine Only.trans ?_ (o4.mono fun x h ↦ by omega)
    exact ((o1.mono fun x h ↦ by omega).upd (by omega) (by omega)).upd (by omega) (by omega)

public theorem tailB38_spec {n H N : ℕ} {m : Mem w} (hH : Holds m 496 H) (hN : Holds m 497 N)
    (hS : Holds m 129 (seg n)) (Hw : H < w) (H2 : 2 ^ H < 2 ^ w) (cells : 1024 ≤ 2 ^ w) :
    MemSpec tailB38 m fun c m' ↦ Holds m' 587 H ∧ Holds m' 588 N ∧ Holds m' 589 (N + 1) ∧
      Holds m' 590 (opIA38 n) ∧ Holds m' 591 (opIB38 n N) ∧ Holds m' 592 (opR038 n N) ∧
      Holds m' 593 (opR038 n N + 1) ∧ Holds m' 594 (opR038 n N + N + 1) ∧
      Holds m' 595 (opO38 n N) ∧ Holds m' 596 (opB38 n N H) ∧
      Holds m' 597 (opB38 n N H + 1 - opR038 n N) ∧ Holds m' 598 (opOB38 n N H) ∧
      (∀ i, i < 7 → Holds m' (599 + i) (opX38 n N H + (0 + i))) ∧
      Only (fun a ↦ (587 ≤ a ∧ a < 606) ∨ (616 ≤ a ∧ a < 620)) m m' ∧ c = 162 := by
  have eR : opR038 n N = segBase n arenaSeg38 + 2 * N := rfl
  have eO : opO38 n N = segBase n arenaSeg38 + 3 * N + 2 := rfl
  have eB : opB38 n N H = opO38 n N + (N + 1) * 2 ^ H := rfl
  have two : 2 < 2 ^ w := by omega
  unfold tailB38
  mstep copyWordCell_spec hH
  mstep copyWordCell_spec (by hread : Holds _ 497 N)
  mstep addConstCell_spec (a := N) (by hread)
  mstep storeConstCell_spec
  mstep mul38 (a := 37) (b := seg n) (v := opIA38 n) (by hread) (by hread) rfl
  mstep copyWordCell_spec (by hread : Holds _ 616 (opIA38 n))
  mstep add38 (a := opIA38 n) (b := N) (v := opIB38 n N) (by hread) (by hread) rfl
  mstep add38 (a := opIB38 n N) (b := N) (v := opR038 n N) (by hread) (by hread)
    (by unfold opIB38; rw [eR]; omega)
  mstep addConstCell_spec (a := opR038 n N) (by hread)
  mstep add38 (a := opR038 n N) (b := N + 1) (v := opR038 n N + N + 1) (by hread) (by hread)
    (by omega)
  mstep addConstCell_spec (a := N + 1) (by hread)
  mstep add38 (a := opR038 n N) (b := N + 1 + 1) (v := opO38 n N) (by hread) (by hread)
    (by rw [eO, eR]; omega)
  mstep storeConstCell_spec
  mstep wordOpCells_spec (r := BitVec.ofNat w (2 ^ H)) (by hread) (by hread)
    (eval_shiftLeft_one Hw H2 two)
  mstep mul38 (a := N + 1) (b := 2 ^ H) (v := (N + 1) * 2 ^ H) (by hread) (by hread) rfl
  mstep add38 (a := opO38 n N) (b := (N + 1) * 2 ^ H) (v := opB38 n N H) (by hread) (by hread) rfl
  mstep addConstCell_spec (a := N + 1 + 1) (by hread)
  mstep add38 (a := N + 1 + 1 + 1) (b := (N + 1) * 2 ^ H) (v := opB38 n N H + 1 - opR038 n N)
    (by hread) (by hread) (by rw [eB, eO, eR]; generalize (N + 1) * 2 ^ H = K; omega)
  mstep add38 (a := opB38 n N H) (b := N + 1 + 1) (v := opOB38 n N H) (by hread) (by hread)
    (by unfold opOB38; omega)
  mstep add38 (a := opOB38 n N H) (b := (N + 1) * 2 ^ H) (v := opX38 n N H) (by hread) (by hread)
    rfl
  refine MemSpec.mono (addRun38_spec 7 599 0 _ (by hread) (by omega) (by omega) (by omega)
    (by omega)) ?_
  rintro c' m' ⟨r, o, rfl⟩
  have rd : ∀ a, a < 599 → m' (BitVec.ofNat w a) = _ := fun a ha ↦ o a (by omega) (by omega)
  refine ⟨(rd 587 (by omega)).trans (by hread), (rd 588 (by omega)).trans (by hread),
    (rd 589 (by omega)).trans (by hread), (rd 590 (by omega)).trans (by hread),
    (rd 591 (by omega)).trans (by hread), (rd 592 (by omega)).trans (by hread),
    (rd 593 (by omega)).trans (by hread), (rd 594 (by omega)).trans (by hread),
    (rd 595 (by omega)).trans (by hread), (rd 596 (by omega)).trans (by hread),
    (rd 597 (by omega)).trans (by hread), (rd 598 (by omega)).trans (by hread), r, ?_, rfl⟩
  intro i fi ni
  rw [o i fi (by omega)]
  simp (disch := omega) only [cellUpdate_other]

public theorem tailC38_spec {EA nA EB nB OA OB OU : ℕ} {m : Mem w} (h0 : Holds m 498 EA)
    (h1 : Holds m 499 nA) (h2 : Holds m 500 EB) (h3 : Holds m 501 nB) (h4 : Holds m 502 OA)
    (h5 : Holds m 503 OB) (h6 : Holds m 504 OU) (cells : 1024 ≤ 2 ^ w) :
    MemSpec tailC38 m fun c m' ↦ Holds m' 606 EA ∧ Holds m' 607 (EA + 2 * nA) ∧
      Holds m' 608 nA ∧ Holds m' 609 OA ∧ Holds m' 610 EB ∧ Holds m' 611 (EB + 2 * nB) ∧
      Holds m' 612 nB ∧ Holds m' 613 OB ∧ Holds m' 614 OU ∧
      Only (fun a ↦ 606 ≤ a ∧ a < 615) m m' ∧ c = 56 := by
  unfold tailC38
  mstep copyWordCell_spec h0
  mstep add38 (a := EA) (b := nA) (v := EA + nA) (by hread) (by hread) rfl
  mstep add38 (a := EA + nA) (b := nA) (v := EA + 2 * nA) (by hread) (by hread) (by ring)
  mstep copyWordCell_spec (by hread : Holds _ 499 nA)
  mstep copyWordCell_spec (by hread : Holds _ 502 OA)
  mstep copyWordCell_spec (by hread : Holds _ 500 EB)
  mstep add38 (a := EB) (b := nB) (v := EB + nB) (by hread) (by hread) rfl
  mstep add38 (a := EB + nB) (b := nB) (v := EB + 2 * nB) (by hread) (by hread) (by ring)
  mstep copyWordCell_spec (by hread : Holds _ 501 nB)
  mstep copyWordCell_spec (by hread : Holds _ 503 OB)
  mlast copyWordCell_spec (by hread : Holds _ 504 OU)
  refine ⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    by hread, ?_, rfl⟩
  intro i fi ni
  simp (disch := omega) only [cellUpdate_other]

end Tail

section Fill
variable {n t g b H N EA nA EB nB OA OB OU : ℕ}

theorem opVals38_or {i : ℕ} (hi : i < 55) :
    opVals38 n t g b H N EA nA EB nB OA OB OU i = nsOrVals38 n t g b i := by
  simp only [opVals38, hi, ↓reduceIte]

theorem opVals38_runW {i : ℕ} (h1 : 55 ≤ i) (h2 : i < 61) :
    opVals38 n t g b H N EA nA EB nB OA OB OU i = nsW38 n t g + (9 + (i - 55)) := by
  simp only [opVals38, show ¬ i < 55 by omega, h2, ↓reduceIte]
  omega

theorem opVals38_runR {i : ℕ} (h1 : 63 ≤ i) (h2 : i < 75) :
    opVals38 n t g b H N EA nA EB nB OA OB OU i =
      (nsDictS38 n t g b).X + (42 + (i - 63)) := by
  simp only [opVals38, show ¬ i < 55 by omega, show ¬ i < 61 by omega, show i ≠ 61 by omega,
    show i ≠ 62 by omega, h2, ↓reduceIte, nsR38, nsDictS38]
  omega

theorem opVals38_runX {i : ℕ} (h1 : 87 ≤ i) (h2 : i < 94) :
    opVals38 n t g b H N EA nA EB nB OA OB OU i = opX38 n N H + (0 + (i - 87)) := by
  simp only [opVals38, show ¬ i < 55 by omega, show ¬ i < 61 by omega, show i ≠ 61 by omega,
    show i ≠ 62 by omega, show ¬ i < 75 by omega, show i ≠ 75 by omega, show i ≠ 76 by omega,
    show i ≠ 77 by omega, show i ≠ 78 by omega, show i ≠ 79 by omega, show i ≠ 80 by omega,
    show i ≠ 81 by omega, show i ≠ 82 by omega, show i ≠ 83 by omega, show i ≠ 84 by omega,
    show i ≠ 85 by omega, show i ≠ 86 by omega, h2, ↓reduceIte]
  omega

theorem width38 (hn : 32 ≤ n) (hH : H ≤ Nat.clog 2 (n + 2)) :
    2 * (n + 2) ≤ 2 ^ wordWidth 96 n ∧ 1024 ≤ 2 ^ wordWidth 96 n ∧ H < wordWidth 96 n ∧
      2 ^ H < 2 ^ wordWidth 96 n := by
  obtain ⟨z, l, nz, -, ew, e2⟩ := zz38_facts hn
  have l6 := ell38 hn
  have big := seg_big38 n
  obtain ⟨-, -, -, sw, -⟩ := seg38_facts n
  have p : 2 ^ H ≤ zz38 n := Nat.pow_le_pow_right (by norm_num) hH
  have q : zz38 n < 2 ^ wordWidth 96 n := by
    rw [ew]; unfold zz38
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have b88 : 1024 ≤ 2 ^ 88 := by norm_num
  have zz2 : zz38 n ^ 2 ≤ 2 ^ wordWidth 96 n := by
    rw [e2]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have z64 : 64 * zz38 n ≤ zz38 n * zz38 n := Nat.mul_le_mul_right _ z
  rw [pow_two] at zz2
  refine ⟨by omega, by omega, by rw [ew]; omega, by omega⟩

public theorem opDescFill38_spec (hn : 32 ≤ n) (hH : H ≤ Nat.clog 2 (n + 2))
    {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n) (hT : Holds m 121 t) (hG : Holds m 122 g)
    (i0 : Holds m 496 H) (i1 : Holds m 497 N) (i2 : Holds m 498 EA) (i3 : Holds m 499 nA)
    (i4 : Holds m 500 EB) (i5 : Holds m 501 nB) (i6 : Holds m 502 OA) (i7 : Holds m 503 OB)
    (i8 : Holds m 504 OU) :
    MemSpec opDescFill38 m fun c m' ↦
      Desc38 callD38 103 (opVals38 n t g (keyBits38 n) H N EA nA EB nB OA OB OU) m' ∧
      Only SetupWin38 m m' ∧ c ≤ 24 * Nat.clog 2 (n + 2) + 1090 := by
  obtain ⟨fit, cells, Hw, H2⟩ := width38 hn hH
  have c256 : 256 ≤ 2 ^ wordWidth 96 n := by omega
  set b := keyBits38 n with hbdef
  unfold opDescFill38

  refine MemSpec.bind (nsParams38_spec hN hT hG fit c256) ?_
  rintro c1 m1 ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, o1, k1⟩
  have rd1 : ∀ a, (a < 124 ∨ 141 ≤ a) → a < 2 ^ wordWidth 96 n →
      m1 (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) :=
    fun a h f ↦ o1 a f (by unfold PWin38; omega)

  refine MemSpec.bind (Q₁ := fun c m2 ↦ ParamOut38 n t g m2 ∧ Holds m2 123 b ∧
    Only (fun a ↦ a = 123 ∨ a = 141) m1 m2 ∧ c = 10) ?_ ?_
  · unfold keyBitsP38
    mstep storeConstCell_spec
    mlast mul38 (a := 7) (b := Nat.clog 2 (n + 2)) (v := b) (by hread) (by hread) rfl
    refine ⟨⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread⟩, by hread, ?_,
      rfl⟩
    intro i fi ni
    simp (disch := omega) only [cellUpdate_other]
  rintro c2 m2 ⟨P, hB, o2, rfl⟩

  refine MemSpec.bind (orDescFill38_spec P hB c256) ?_
  rintro c3 m3 ⟨dO, o3, rfl⟩
  obtain ⟨-, z3, -, -, -, s3, b3⟩ : ParamOut38 n t g m3 := by
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := P
    have r : ∀ a v, 124 ≤ a → a < 141 → Holds m2 a v → Holds m3 a v := fun a v h1 h2 h ↦
      (o3 a (by omega) (by unfold FillWin38; omega)).trans h
    exact ⟨r _ _ (by omega) (by omega) p1, r _ _ (by omega) (by omega) p2,
      r _ _ (by omega) (by omega) p3, r _ _ (by omega) (by omega) p4,
      r _ _ (by omega) (by omega) p5, r _ _ (by omega) (by omega) p6,
      r _ _ (by omega) (by omega) p7⟩

  refine MemSpec.bind (copyRun38_spec 55 64 512 (nsOrVals38 n t g b) m3 (fun i hi ↦ dO i hi)
    (by omega) (by omega) (by omega)) ?_
  rintro c4 m4 ⟨cp, o4, rfl⟩
  have rd4 : ∀ a v, (a < 512 ∨ 567 ≤ a) → a < 2 ^ wordWidth 96 n → Holds m3 a v →
      Holds m4 a v := fun a v h f hh ↦ (o4 a f (by omega)).trans hh

  have inp : ∀ a v, 496 ≤ a → a < 505 → Holds m a v → Holds m4 a v := fun a v h1 h2 hh ↦ by
    refine rd4 a v (by omega) (by omega) ?_
    refine (o3 a (by omega) (by unfold FillWin38; omega)).trans ?_
    refine (o2 a (by omega) (by omega)).trans ?_
    exact (rd1 a (by omega) (by omega)).trans hh
  have hW4 : Holds m4 557 (nsW38 n t g) := cp 45 (by omega)
  have hX4 : Holds m4 550 (nsDictS38 n t g b).X := cp 38 (by omega)
  have hB4 : Holds m4 130 (nsBase38 n t g) := rd4 _ _ (by omega) (by omega) b3
  have hZ4 : Holds m4 125 (zz38 n) := rd4 _ _ (by omega) (by omega) z3
  have hS4 : Holds m4 129 (seg n) := rd4 _ _ (by omega) (by omega) s3

  unfold opTail38
  refine MemSpec.bind (tailA38_spec hW4 hX4 hB4 hZ4 cells) ?_
  rintro c5 m5 ⟨rW, rV, rG, rR, o5, rfl⟩
  have inp5 : ∀ a v, 496 ≤ a → a < 505 → Holds m a v → Holds m5 a v := fun a v h1 h2 hh ↦
    (o5 a (by omega) (by omega)).trans (inp a v h1 h2 hh)
  refine MemSpec.bind (tailB38_spec (n := n) (inp5 _ _ (by omega) (by omega) i0)
    (inp5 _ _ (by omega) (by omega) i1)
    ((o5 129 (by omega) (by omega)).trans hS4) Hw H2 cells) ?_
  rintro c6 m6 ⟨f75, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, rX, o6, rfl⟩
  have inp6 : ∀ a v, 498 ≤ a → a < 505 → Holds m a v → Holds m6 a v := fun a v h1 h2 hh ↦
    (o6 a (by omega) (by omega)).trans (inp5 a v (by omega) h2 hh)
  refine MemSpec.mono (tailC38_spec (inp6 _ _ (by omega) (by omega) i2)
    (inp6 _ _ (by omega) (by omega) i3) (inp6 _ _ (by omega) (by omega) i4)
    (inp6 _ _ (by omega) (by omega) i5) (inp6 _ _ (by omega) (by omega) i6)
    (inp6 _ _ (by omega) (by omega) i7) (inp6 _ _ (by omega) (by omega) i8) cells) ?_
  rintro c7 m' ⟨f94, f95, f96, f97, f98, f99, f100, f101, f102, o7, rfl⟩
  have k7 : ∀ a v, (a < 606 ∨ 615 ≤ a) → a < 1024 → Holds m6 a v → Holds m' a v :=
    fun a v h f hh ↦ (o7 a (by omega) (by omega)).trans hh
  have k6 : ∀ a v, (a < 587 ∨ 620 ≤ a) → a < 1024 → Holds m5 a v → Holds m' a v :=
    fun a v h f hh ↦ k7 a v (by omega) f ((o6 a (by omega) (by omega)).trans hh)
  have k5 : ∀ a v, (a < 567 ∨ 620 ≤ a) → a < 1024 → Holds m4 a v → Holds m' a v :=
    fun a v h f hh ↦ k6 a v (by omega) f ((o5 a (by omega) (by omega)).trans hh)
  refine ⟨fun i hi ↦ ?_, ?_, by omega⟩
  · show Holds m' (512 + i) _
    rcases Nat.lt_or_ge i 55 with h | h
    · rw [opVals38_or h]; exact k5 _ _ (by omega) (by omega) (cp i h)
    rcases Nat.lt_or_ge i 61 with h' | h'
    · rw [opVals38_runW h h']
      have := rW (i - 55) (by omega)
      rw [show 567 + (i - 55) = 512 + i by omega, show 9 + (i - 55) = 9 + (i - 55) from rfl]
        at this
      exact k6 _ _ (by omega) (by omega) this
    rcases Nat.lt_or_ge i 63 with h'' | h''
    · rcases (show i = 61 ∨ i = 62 by omega) with rfl | rfl
      · exact k6 _ _ (by omega) (by omega) rV
      · exact k6 _ _ (by omega) (by omega) rG
    rcases Nat.lt_or_ge i 75 with h3 | h3
    · rw [opVals38_runR h'' h3]
      have := rR (i - 63) (by omega)
      rw [show 575 + (i - 63) = 512 + i by omega] at this
      exact k6 _ _ (by omega) (by omega) this
    rcases Nat.lt_or_ge i 87 with h4 | h4
    · interval_cases i
      all_goals refine k7 _ _ (by omega) (by omega) ?_
      all_goals first
        | exact f75 | exact f76 | exact f77 | exact f78 | exact f79 | exact f80 | exact f81
        | exact f82 | exact f83 | exact f84 | exact f85 | exact f86
    rcases Nat.lt_or_ge i 94 with h5 | h5
    · rw [opVals38_runX h4 h5]
      have := rX (i - 87) (by omega)
      rw [show 599 + (i - 87) = 512 + i by omega] at this
      exact k7 _ _ (by omega) (by omega) this
    · interval_cases i
      all_goals first
        | exact f94 | exact f95 | exact f96 | exact f97 | exact f98 | exact f99 | exact f100
        | exact f101 | exact f102
  · intro i fi ni
    unfold SetupWin38 at ni
    rw [o7 i fi (by omega), o6 i fi (by omega), o5 i fi (by omega), o4 i fi (by omega),
      o3 i fi (by unfold FillWin38; omega), o2 i fi (by omega), o1 i fi (by unfold PWin38; omega)]

end Fill

@[expose] public def rgCtlSetup38 : Stmt :=
  .seq (derefWordCell 557 2 640) (.seq (storeConstCell 0 641) (.seq (copyWordCell 595 642)
  (.seq (copyWordCell 595 643) (.seq (wordOpCells .add 644 587 587)
  (.seq (wordOpCells .add 644 644 644) (.seq (addConstCell 645 599 8)
  (.seq (storeConstCell 1 648) (.seq (wordOpCells .shiftLeft 648 648 587)
  (.seq (wordOpCells .mul 648 589 648) (.seq (wordOpCells .add 646 645 648)
  (.seq (addConstCell 646 646 3) (.seq (wordOpCells .add 647 646 648)
  (.seq (addConstCell 647 647 2) (.seq (halveCell 654 640) (.seq (copyWordCell 647 655)
  (.seq (copyWordCell 598 656) (.seq (wordOpCells .add 649 648 648)
  (.seq (wordOpCells .add 649 649 648) (.seq (wordOpCells .add 668 647 649)
  (.seq (wordOpCells .add 657 668 505) (.seq (addConstCell 657 657 1)
  (.seq (addConstCell 663 505 1) (.seq (storeConstCell 0 664) (.seq (storeConstCell 0 665)
  (.seq (copyWordCell 640 666) (.seq (wordOpCells .add 667 647 640)
  (.seq (wordOpCells .add 667 667 640) (storeConstCell 2 669))))))))))))))))))))))))))))

section Ctl
variable {w : ℕ}

public theorem rgCtlSetup38_spec {n t g b H N EA nA EB nB OA OB OU K mr : ℕ} {m : Mem w}
    (desc : Desc38 callD38 103 (opVals38 n t g b H N EA nA EB nB OA OB OU) m)
    (hK : Holds m (nsW38 n t g + 2) K) (hmr : Holds m 505 mr) (Kw : K < 2 ^ w)
    (Hw : H < w) (H2 : 2 ^ H < 2 ^ w) (cells : 1024 ≤ 2 ^ w) :
    MemSpec rgCtlSetup38 m fun c m' ↦
      Holds m' 640 K ∧ Holds m' 641 0 ∧ Holds m' 642 (opO38 n N) ∧ Holds m' 643 (opO38 n N) ∧
      Holds m' 644 (4 * H) ∧ Holds m' 645 (rgA38 n N H) ∧ Holds m' 646 (rgB38 n N H) ∧
      Holds m' 647 (rgOut38 n N H) ∧ Holds m' 654 (K / 2) ∧ Holds m' 655 (rgOut38 n N H) ∧
      Holds m' 656 (opOB38 n N H) ∧ Holds m' 657 (rgSout38 n N H + mr + 1) ∧
      Holds m' 663 (mr + 1) ∧ Holds m' 664 0 ∧ Holds m' 665 0 ∧ Holds m' 666 K ∧
      Holds m' 667 (rgOut38 n N H + 2 * K) ∧ Holds m' 668 (rgSout38 n N H) ∧ Holds m' 669 2 ∧
      Only (fun a ↦ 640 ≤ a ∧ a < 673) m m' ∧ c = 162 := by
  have two : 2 < 2 ^ w := by omega
  have d45 : Holds m 557 (nsW38 n t g) := desc 45 (by omega)
  have d75 : Holds m 587 H := desc 75 (by omega)
  have d77 : Holds m 589 (N + 1) := desc 77 (by omega)
  have d83 : Holds m 595 (opO38 n N) := desc 83 (by omega)
  have d86 : Holds m 598 (opOB38 n N H) := desc 86 (by omega)
  have d87 : Holds m 599 (opX38 n N H) := desc 87 (by omega)
  unfold rgCtlSetup38
  mstep derefWordCell_spec d45 hK
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by hread : Holds _ 595 (opO38 n N))
  mstep copyWordCell_spec (by hread : Holds _ 595 (opO38 n N))
  mstep add38 (a := H) (b := H) (v := H + H) (by hread) (by hread) rfl
  mstep add38 (a := H + H) (b := H + H) (v := 4 * H) (by hread) (by hread) (by ring)
  mstep addConstCell_spec (a := opX38 n N H) (by hread)
  mstep storeConstCell_spec
  mstep wordOpCells_spec (r := BitVec.ofNat w (2 ^ H)) (by hread) (by hread)
    (eval_shiftLeft_one Hw H2 two)
  mstep mul38 (a := N + 1) (b := 2 ^ H) (v := (N + 1) * 2 ^ H) (by hread) (by hread) rfl
  mstep add38 (a := rgA38 n N H) (b := (N + 1) * 2 ^ H) (v := rgA38 n N H + (N + 1) * 2 ^ H)
    (by hread) (by hread) rfl
  mstep addConstCell_spec (a := rgA38 n N H + (N + 1) * 2 ^ H) (by hread)
  mstep add38 (a := rgB38 n N H) (b := (N + 1) * 2 ^ H) (v := rgB38 n N H + (N + 1) * 2 ^ H)
    (by hread) (by hread) rfl
  mstep addConstCell_spec (a := rgB38 n N H + (N + 1) * 2 ^ H) (by hread)
  mstep halveCell_spec (a := K) (by hread) (by omega) (by omega) (by omega) Kw
  mstep copyWordCell_spec (by hread : Holds _ 647 (rgOut38 n N H))
  mstep copyWordCell_spec (by hread : Holds _ 598 (opOB38 n N H))
  mstep add38 (a := (N + 1) * 2 ^ H) (b := (N + 1) * 2 ^ H)
    (v := (N + 1) * 2 ^ H + (N + 1) * 2 ^ H) (by hread) (by hread) rfl
  mstep add38 (a := (N + 1) * 2 ^ H + (N + 1) * 2 ^ H) (b := (N + 1) * 2 ^ H)
    (v := 3 * ((N + 1) * 2 ^ H)) (by hread) (by hread) (by ring)
  mstep add38 (a := rgOut38 n N H) (b := 3 * ((N + 1) * 2 ^ H)) (v := rgSout38 n N H)
    (by hread) (by hread) rfl
  mstep add38 (a := rgSout38 n N H) (b := mr) (v := rgSout38 n N H + mr) (by hread) (by hread)
    rfl
  mstep addConstCell_spec (a := rgSout38 n N H + mr) (by hread)
  mstep addConstCell_spec (a := mr) (by hread)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by hread : Holds _ 640 K)
  mstep add38 (a := rgOut38 n N H) (b := K) (v := rgOut38 n N H + K) (by hread) (by hread) rfl
  mstep add38 (a := rgOut38 n N H + K) (b := K) (v := rgOut38 n N H + 2 * K) (by hread)
    (by hread) (by ring)
  mlast storeConstCell_spec
  refine ⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    by hread, by hread, ?_, rfl⟩
  intro i fi ni
  simp (disch := omega) only [cellUpdate_other]

public theorem rgSetupRegroup38_spec {n t g b H N EA nA EB nB OA OB OU mr : ℕ}
    {R : ℕ → List (ℕ × ℕ)} {μ : List ℕ} {m : Mem w}
    (hR : ∀ i, CanonicalRuns (R i)) (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ H)
    (desc : Desc38 callD38 103 (opVals38 n t g b H N EA nA EB nB OA OB OU) m)
    (evIn : Stream37 m (opO38 n N) (opOB38 n N H) (targetEvents R H μ))
    (hK : Holds m (nsW38 n t g + 2) (targetEvents R H μ).length) (hmr : Holds m 505 mr)
    (lay : RgLay w callC38 (opO38 n N) (opOB38 n N H) (rgA38 n N H) (rgB38 n N H)
      (rgOut38 n N H) (rgSout38 n N H) (targetEvents R H μ).length mr (Lt R mr μ))
    (digits : 4 * H ≤ w)
    (keys : (mr + 1) * ((targetEvents R H μ).length + 1) ≤ 2 ^ (4 * H))
    (bdFit : μ.length < 2 ^ w) (cells : 1024 ≤ 2 ^ w) :
    MemSpec (.seq rgCtlSetup38 (regroup37 callC38)) m fun c m' ↦
      RowList74 m' (rgSout38 n N H) (tRows R H μ mr) ∧
      Desc38 callD38 103 (opVals38 n t g b H N EA nA EB nB OA OB OU) m' ∧
      c ≤ 162 + ((20 * (targetEvents R H μ).length + 23) * (4 * H) +
        186 * (targetEvents R H μ).length + 41 + (78 * Lt R mr μ + 3) +
        (64 * (mr + 1 + (targetEvents R H μ).length) + 3)) := by
  have w0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at cells
    · exact h
  have Hw : H < w := by omega
  have H2 : 2 ^ H < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) Hw
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  unfold callC38 at l1
  have Kw : (targetEvents R H μ).length < 2 ^ w := by omega
  refine MemSpec.bind (rgCtlSetup38_spec desc hK hmr Kw Hw H2 cells) ?_
  rintro c1 m1 ⟨s0, s1, s2, s3, s4, s5, s6, s7, p0, p1, p2, p3, h0, h1, h2, h3, h4, h5, h6, o1,
    rfl⟩
  have hL : (targetEvents R H μ).length / 2 = Lt R mr μ := by
    rw [targetEvents_length hR hpad hm μ]; omega
  rw [hL] at p0
  have ev1 : Stream37 m1 (opO38 n N) (opOB38 n N H) (targetEvents R H μ) := fun j hj ↦ by
    obtain ⟨e1, e2⟩ := evIn j hj
    exact ⟨(o1 _ (by omega) (by omega)).trans e1, (o1 _ (by omega) (by omega)).trans e2⟩
  refine MemSpec.mono (regroup37_spec hR hpad hm lay digits keys bdFit ev1 s0 s1 s2 s3 s4 s5 s6 s7
    p0 p1 p2 p3 h0 h1 h2 h3 h4 h5 h6) ?_
  rintro c2 m' ⟨rows, same, -, hc⟩
  refine ⟨rows, fun i hi ↦ ?_, by omega⟩
  have := desc i hi
  unfold callD38 at this ⊢
  exact (same (512 + i) (by omega) (by omega) (by unfold callC38; omega)).trans
    ((o1 _ (by omega) (by omega)).trans this)

end Ctl

section DenseCall
variable {n t g b : ℕ}

public theorem rgKeys38 (hn : 32 ≤ n) {N mr K : ℕ} (hN : N ≤ zz38 n) (hm : mr ≤ zz38 n)
    (hK : K ≤ (N + 1) * zz38 n) :
    (mr + 1) * (K + 1) ≤ 2 ^ (4 * Nat.clog 2 (n + 2)) ∧
      4 * Nat.clog 2 (n + 2) ≤ wordWidth 96 n := by
  obtain ⟨z, -, -, -, ew, -⟩ := zz38_facts hn
  have e4 : 2 ^ (4 * Nat.clog 2 (n + 2)) = zz38 n ^ 4 := by
    unfold zz38; rw [← pow_mul, mul_comm]
  refine ⟨?_, by rw [ew]; omega⟩
  rw [e4]
  set Z := zz38 n
  have a1 : (N + 1) * Z ≤ (Z + 1) * Z := Nat.mul_le_mul_right _ (by omega)
  have a2 : (mr + 1) * (K + 1) ≤ (Z + 1) * ((Z + 1) * Z + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : (Z + 1) * ((Z + 1) * Z + 1) ≤ Z ^ 4 := by
    have h4 : Z ^ 4 = Z * (Z * Z * Z) := by ring
    have e : (Z + 1) * ((Z + 1) * Z + 1) = Z * Z * Z + 2 * (Z * Z) + 2 * Z + 1 := by ring
    have p1 : Z ≤ Z * Z := Nat.le_mul_self Z
    have p2 : Z * Z ≤ Z * Z * Z := Nat.le_mul_of_pos_right _ (by omega)
    have p3 : 64 * (Z * Z * Z) ≤ Z * (Z * Z * Z) := Nat.mul_le_mul_right _ z
    rw [h4, e]
    generalize Z * (Z * Z * Z) = D at *
    generalize Z * Z * Z = C at *
    generalize Z * Z = B at *
    omega
  omega

public theorem denseOpS38Dyn_rgIn38 (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hN : q.N ≤ zz38 n) {EA EB OA OB OU : ℕ} (inp : OpInT38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6)
    (desc : Desc38 callD38 103
      (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {mr : ℕ}
    (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ q.H) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = bit R i (μ.getD j 0)) :
    MemSpec (denseOpS38Dyn callD38) m fun k m' ↦
      Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H) (targetEvents R q.H μ) ∧
      Holds m' (nsW38 n t g + 2) (targetEvents R q.H μ).length ∧
      (targetEvents R q.H μ).length ≤ (q.N + 1) * 2 ^ q.H ∧
      RgLay (wordWidth 96 n) callC38 (opO38 n q.N) (opOB38 n q.N q.H) (rgA38 n q.N q.H)
        (rgB38 n q.N q.H) (rgOut38 n q.N q.H) (rgSout38 n q.N q.H)
        (targetEvents R q.H μ).length mr (Lt R mr μ) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      Desc38 callD38 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m' ∧
      k ≤ 2 * (opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (targetEvents R q.H μ).length + 15)) := by
  have hK2 := targetEvents_length hR hpad hm μ
  have e := denseOp38_targetEvents hok hP good hR hl hc
  have el : (targetEvents R q.H μ).length = (denseOp38 q st).rows.flatten.length := by
    rw [← e, tc38_length]
  refine MemSpec.mono (denseOpS38Dyn_spec hn ht hg hb hH (opInS38_of hn hN hH inp) hok hP good mem
    rep bud hQ (callD38_low n) desc) ?_
  rintro k m' ⟨cD', cC', -, -, cur, -, -, hcap, hs, -, -, -, -, ho, d', hk⟩
  rw [e] at hs
  rw [← el] at cur hcap hk
  exact ⟨hs, cur, hcap, rgLay38 hn hN hH (callC38_low n q.N) hcap hm (by omega), ho, d', hk⟩

@[expose] public def denseRegroup38 : Stmt :=
  .seq (denseOpS38Dyn callD38) (.seq rgCtlSetup38 (regroup37 callC38))

public theorem denseRegroup38_spec (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hHl : q.H = Nat.clog 2 (n + 2))
    (hN : q.N ≤ zz38 n) {EA EB OA OB OU : ℕ} (inp : OpInT38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6)
    (desc : Desc38 callD38 103
      (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {mr : ℕ}
    (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ q.H) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = bit R i (μ.getD j 0))
    (bdFit : μ.length < 2 ^ wordWidth 96 n) (hmr : Holds m 505 mr) :
    MemSpec denseRegroup38 m fun _ m' ↦
      RowList74 m' (rgSout38 n q.N q.H) (tRows R q.H μ mr) ∧
      Desc38 callD38 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m' := by
  obtain ⟨-, cells, -, -⟩ := width38 (H := 0) hn (Nat.zero_le _)
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  unfold denseRegroup38
  refine MemSpec.bind (denseOpS38Dyn_rgIn38 hn ht hg hb (le_of_eq hHl) hN inp hok hP good mem rep
    bud hQ desc hR hpad hm hl hc) ?_
  rintro k1 m1 ⟨hs, cur, hcap, lay, ho, d1, -⟩
  have hmr1 : Holds m1 505 mr := (ho 505 (by omega) (fun h ↦ by
    rcases h with h | h
    · unfold InNs38 nsBase38 at h; omega
    · unfold InHeader38 at h; omega)).trans hmr
  have hZ : 2 ^ q.H = zz38 n := by rw [hHl]; rfl
  obtain ⟨keys, digits⟩ := rgKeys38 hn hN (K := (targetEvents R q.H μ).length) (mr := mr)
    (by rw [← hZ]; exact hm) (by rw [← hZ]; exact hcap)
  rw [← hHl] at keys digits
  refine MemSpec.mono (rgSetupRegroup38_spec hR hpad hm d1 hs cur hmr1 lay digits keys bdFit
    cells) ?_
  rintro c m' ⟨rows, d', -⟩
  exact ⟨rows, d'⟩

end DenseCall

@[expose] public def trieDescFillC38 : Stmt :=
  .seq (trieDescOne38 704 65 66) (trieDescOne38 727 83 84)

section Trie
variable {w : ℕ}

public theorem trieDescFillC38_spec {n t g b : ℕ} {m : Mem w}
    (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m) (cells : 1024 ≤ 2 ^ w) :
    MemSpec trieDescFillC38 m fun c m' ↦
      Desc38 704 23 (trieVals38 b (nsDictS38 n t g b).Bd (nsDictS38 n t g b).Cd) m' ∧
      Desc38 727 23 (trieVals38 b (nsDictS38 n t g b).Bc (nsDictS38 n t g b).Cc) m' ∧
      Only (fun a ↦ 704 ≤ a ∧ a < 750) m m' ∧ c = 276 := by
  have v0 : Holds m 64 b := dO 0 (by omega)
  have v1 : Holds m 65 (nsDictS38 n t g b).Bd := dO 1 (by omega)
  have v2 : Holds m 66 (nsDictS38 n t g b).Cd := dO 2 (by omega)
  have v19 : Holds m 83 (nsDictS38 n t g b).Bc := dO 19 (by omega)
  have v20 : Holds m 84 (nsDictS38 n t g b).Cc := dO 20 (by omega)
  unfold trieDescFillC38
  refine MemSpec.bind (trieDescOne38_spec v0 v1 v2 (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c1 m1 ⟨d1, o1, rfl⟩
  have rd : ∀ a, a < 704 → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a ha ↦ o1 a (by omega) (by omega)
  refine MemSpec.mono (trieDescOne38_spec ((rd 64 (by omega)).trans v0)
    ((rd 83 (by omega)).trans v19) ((rd 84 (by omega)).trans v20) (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro c2 m2 ⟨d2, o2, rfl⟩
  refine ⟨fun i hi ↦ (o2 _ (by omega) (by omega)).trans (d1 i hi), d2,
    (o1.mono fun x h ↦ by omega).trans (o2.mono fun x h ↦ by omega), rfl⟩

end Trie

public theorem callT38_placement {n t g b : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) :
    (callT38 + 23 ≤ (nsDictS38 n t g b).Cd ∧ callT38 + 23 ≤ (nsDictS38 n t g b).Bd) ∧
      (callT38 + 46 ≤ (nsDictS38 n t g b).Cc ∧ callT38 + 46 ≤ (nsDictS38 n t g b).Bc) := by
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  simp only [nsDictS38, regBase38, callT38]
  omega

public theorem copyRun38_realFree : ∀ (src dst c : ℕ), (copyRun38 src dst c).RealFree = true
  | _, _, 0 => rfl
  | src, dst, c + 1 => by
    simp only [copyRun38, Stmt.RealFree, copyRun38_realFree (src + 1) (dst + 1) c, Bool.and_true]
    rfl

public theorem opTail38_realFree : opTail38.RealFree = true := rfl
public theorem opDescFill38_realFree : opDescFill38.RealFree = true := by
  simp only [opDescFill38, Stmt.RealFree, copyRun38_realFree, opTail38_realFree,
    nsParams38_realFree, keyBitsP38_realFree, orDescFill38_realFree, Bool.and_true]
public theorem rgCtlSetup38_realFree : rgCtlSetup38.RealFree = true := rfl
public theorem trieDescFillC38_realFree : trieDescFillC38.RealFree = true := rfl

public theorem opDescFill38_safe {n t g H N EA nA EB nB OA OB OU : ℕ}
    (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (hH : H ≤ Nat.clog 2 (n + 2))
    {m : Mem (wordWidth 96 n)} (hN : Holds m 120 n) (hT : Holds m 121 t) (hG : Holds m 122 g)
    (i0 : Holds m 496 H) (i1 : Holds m 497 N) (i2 : Holds m 498 EA) (i3 : Holds m 499 nA)
    (i4 : Holds m 500 EB) (i5 : Holds m 501 nB) (i6 : Holds m 502 OA) (i7 : Holds m 503 OB)
    (i8 : Holds m 504 OU) : SafeAtG U opDescFill38 m :=
  SafeAtG.of_realFree_memSpec opDescFill38_realFree
    (opDescFill38_spec hn hH hN hT hG i0 i1 i2 i3 i4 i5 i6 i7 i8)

public theorem rgCtlSetup38_safe {w n t g b H N EA nA EB nB OA OB OU K mr : ℕ} (U : Catalogue w)
    {m : Mem w} (desc : Desc38 callD38 103 (opVals38 n t g b H N EA nA EB nB OA OB OU) m)
    (hK : Holds m (nsW38 n t g + 2) K) (hmr : Holds m 505 mr) (Kw : K < 2 ^ w)
    (Hw : H < w) (H2 : 2 ^ H < 2 ^ w) (cells : 1024 ≤ 2 ^ w) : SafeAtG U rgCtlSetup38 m :=
  SafeAtG.of_realFree_memSpec rgCtlSetup38_realFree
    (rgCtlSetup38_spec desc hK hmr Kw Hw H2 cells)

public theorem trieDescFillC38_safe {w n t g b : ℕ} (U : Catalogue w) {m : Mem w}
    (dO : Desc38 orD38 55 (nsOrVals38 n t g b) m) (cells : 1024 ≤ 2 ^ w) :
    SafeAtG U trieDescFillC38 m :=
  SafeAtG.of_realFree_memSpec trieDescFillC38_realFree (trieDescFillC38_spec dO cells)

@[expose] public def demoReq38 (n : ℕ) : List ℕ :=
  [2, 4, wsBase38 n, 5, wsBase38 n + 10, 6, wsBase38 n + 22, wsBase38 n + 26, wsBase38 n + 30]

@[expose] public def callDemo38 (n t g : ℕ) : Stmt :=
  .seq (storeWords38 120 [n, t, g]) (.seq (storeWords38 496 (demoReq38 n))
  (.seq opDescFill38 (.seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeWords38 (nsV38 n t g) [0, 0, 0, 0])
  (.seq (storeWords38 (wsBase38 n) opWords38) (denseOpS38Dyn callD38))))))

section Demo
variable {n t g : ℕ}

theorem evArr_words38' {w : ℕ} {m : Mem w} {base off : ℕ} {L : List ℕ} {ev : List (ℕ × ℕ)}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + 2 * ev.length ≤ L.length)
    (he : ∀ t < ev.length, L.getD (off + 2 * t) 0 = (ev.getD t (0, 0)).1 ∧
      L.getD (off + 2 * t + 1) 0 = (ev.getD t (0, 0)).2) :
    EvArr m (base + off) ev := fun t ht ↦ by
  obtain ⟨e1, e2⟩ := he t ht
  refine ⟨?_, ?_⟩
  · rw [← e1, show base + off + 2 * t = base + (off + 2 * t) by ring]; exact hL _ (by omega)
  · rw [← e2, show base + off + 2 * t + 1 = base + (off + 2 * t + 1) by ring]; exact hL _ (by omega)

theorem ordArr_words38' {w : ℕ} {m : Mem w} {base off : ℕ} {L cs : List ℕ}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + cs.length ≤ L.length)
    (he : ∀ k < cs.length, L.getD (off + k) 0 = cs.getD k 0) : OrdArr m (base + off) cs :=
  fun k hk ↦ by rw [← he k hk, Nat.add_assoc]; exact hL _ (by omega)

set_option maxHeartbeats 4000000 in

public theorem callDemo38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (callDemo38 n t g) m fun _ m' ↦
      (∀ j < 6, Holds m' (opR038 n 4 + j) ([0, 8, 8, 0, 9, 0].getD j 0)) ∧
      (∀ j < 8, Holds m' (opO38 n 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      Stream37 m' (opO38 n 4) (opOB38 n 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g (keyBits38 n)) m'
        (denseOp38 reqD38 PState.empty).st cD cC) ∧
      Desc38 callD38 103 (demoVals38 n t g (keyBits38 n)) m' := by
  have hb := nsBits38_keyBits hn
  set b := keyBits38 n with hbdef
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨z, -, nz, -, -, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, p11, p7, -, p6⟩ := nsPow38 z
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨s37, s38, s39, sw, s256⟩ := seg38_facts n
  obtain ⟨d1, d2, d3, d4, dA, dB, dO, -, hok⟩ := demo_op38
  obtain ⟨r1e, tc, -, -⟩ := demoS_rows38
  have l6 := ell38 hn
  have big := seg_big38 n
  have hinv : (nsDictS38 n t g b).inv + 2 * (nsDictS38 n t g b).capI ≤
      nsBase38 n t g + stride38 n := by simp only [nsDictS38, e2, es]; omega
  have eX : (nsDictS38 n t g b).X = nsBase38 n t g + 2 * zz38 n + 9 * b + 24 := rfl
  have eW : wsBase38 n = 38 * seg n := s38
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  have lw : opWords38.length = 34 := rfl
  have bw : ∀ u ∈ opWords38, u ≤ 3 := by decide
  unfold callDemo38

  refine MemSpec.bind (storeWords38_spec [n, t, g] 120 m (by simp; omega) fun v hv ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega) ?_
  rintro _ m0 ⟨h0, -⟩
  refine MemSpec.bind (storeWords38_spec (demoReq38 n) 496 m0 (by simp [demoReq38]; omega)
    fun v hv ↦ by
      simp only [demoReq38, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) ?_
  rintro _ m1 ⟨hq, fr1⟩
  have hN1 : Holds m1 120 n := (fr1 120 (by omega) (Or.inl (by omega))).trans (h0 0 (by simp))
  have hT1 : Holds m1 121 t := (fr1 121 (by omega) (Or.inl (by omega))).trans (h0 1 (by simp))
  have hG1 : Holds m1 122 g := (fr1 122 (by omega) (Or.inl (by omega))).trans (h0 2 (by simp))

  refine MemSpec.bind (opDescFill38_spec hn (show 2 ≤ Nat.clog 2 (n + 2) by omega) hN1 hT1 hG1
    (hq 0 (by simp [demoReq38])) (hq 1 (by simp [demoReq38])) (hq 2 (by simp [demoReq38]))
    (hq 3 (by simp [demoReq38])) (hq 4 (by simp [demoReq38])) (hq 5 (by simp [demoReq38]))
    (hq 6 (by simp [demoReq38])) (hq 7 (by simp [demoReq38])) (hq 8 (by simp [demoReq38]))) ?_
  rintro _ m2 ⟨desc2, -, -⟩
  have desc2' : Desc38 callD38 103 (demoVals38 n t g b) m2 := desc2

  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro _ m3 ⟨R3, same3, -, -⟩
  have desc3 : Desc38 callD38 103 (demoVals38 n t g b) m3 := fun i hi ↦
    (same3 (callD38 + i) (by unfold callD38; omega) (by omega)
      (by rw [eX]; unfold callD38; omega)).trans (desc2' i hi)

  refine MemSpec.bind (storeWords38_spec [0, 0, 0, 0] (nsV38 n t g) m3 (by simp; omega)
    fun v hv ↦ by simp at hv; omega) ?_
  rintro _ m4 ⟨hv4, fr4⟩
  refine MemSpec.bind (storeWords38_spec opWords38 (wsBase38 n) m4 (by rw [lw]; omega)
    fun v hv ↦ by have := bw v hv; omega) ?_
  rintro _ m5 ⟨hw5, fr5⟩
  simp only [List.length_cons, List.length_nil] at fr4
  rw [lw] at fr5
  have desc5 : Desc38 callD38 103 (demoVals38 n t g b) m5 := fun i hi ↦ by
    simp only [Holds]
    unfold callD38
    rw [fr5 (512 + i) (by omega) (Or.inl (by omega)), fr4 (512 + i) (by omega) (Or.inl (by omega))]
    exact desc3 i hi
  have rep5 : DictRep38 (nsDictS38 n t g b) m5 PState.empty 1 1 :=
    dictRep38_congrNs ok R3 fun a fa ho ↦ by
      have hi := hinv
      simp only [OwnedNs38, nsDictS38] at ho hi
      refine (fr5 a fa ?_).trans (fr4 a fa ?_) <;> (try simp only [eV]) <;> omega
  have vZ : ∀ r < 2 ^ reqD38.H, Holds m5 (nsV38 n t g + r) 0 := fun r hr ↦ by
    have hr4 : r < 4 := lt_of_lt_of_le hr (by decide)
    have := hv4 r (by simp; omega)
    simp only [Holds] at this ⊢
    rw [fr5 (nsV38 n t g + r) (by simp only [eV]; omega) (Or.inl (by simp only [eV]; omega))]
    interval_cases r <;> exact this
  have hL : ∀ i < opWords38.length, Holds m5 (wsBase38 n + i) (opWords38.getD i 0) :=
    fun i hi ↦ by rw [List.getD_eq_getElem _ _ hi]; exact hw5 i hi
  have eA := evArr_words38' (off := 0) (ev := reqD38.evA) hL (by decide) (by decide)
  rw [Nat.add_zero] at eA
  have mem : OpMem38 m5 n t g reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨eA, evArr_words38' (ev := reqD38.evB) hL (by decide) (by decide),
      ordArr_words38' (cs := reqD38.ordA) hL (by decide) (by decide),
      ordArr_words38' (cs := reqD38.ordB) hL (by decide) (by decide),
      ordArr_words38' (cs := reqD38.ordU) hL (by decide) (by decide), vZ⟩
  have hEA : ∀ e ∈ reqD38.evA, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have hEB : ∀ e ∈ reqD38.evB, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have inp : OpIn38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨by omega, by rw [s39, show reqD38.evA.length = 5 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.evB.length = 6 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      by unfold EvLt; decide, by unfold EvLt; decide,
      fun e he ↦ ⟨lt_of_lt_of_le (hEA e he).1 (by decide), by have := (hEA e he).2; omega⟩,
      fun e he ↦ ⟨lt_of_lt_of_le (hEB e he).1 (by decide), by have := (hEB e he).2; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H = 34 from rfl]; omega⟩
  have inpS : OpInS38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨inp, by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H + (reqD38.N + 2) = 40
        from rfl]; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H + (reqD38.N + 2) +
        (reqD38.N + 1) * 2 ^ reqD38.H + 7 = 67 from rfl]; omega⟩

  refine MemSpec.mono (denseOpS38Dyn_spec (q := reqD38) (A := A1) (B := B1)
    (P := calls38 reqD38 A1 B1) (st := PState.empty) (Q := 0) hn ht hg hb
    (by show 2 ≤ _; omega) inpS hok (fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩)
    (PState.empty_good _) mem rep5 (nsBudget38_init _)
    (by have : zz38 n ^ 3 ≤ zz38 n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        rw [dA, dB, dO]; omega) (callD38_low n) desc5) ?_
  rintro _ m' ⟨cD', cC', h1, h2, -, -, -, -, h7, h8, -, -, -, -, d', -⟩
  rw [d1, d2] at h1
  rw [d3, d4] at h2
  rw [d3, r1e, tc] at h7
  exact ⟨h1, h2, h7, ⟨cD', cC', h8⟩, d'⟩

public theorem callDemoA38_spec (m : Mem (wordWidth 96 32)) :
    MemSpec (callDemo38 32 0 0) m fun _ m' ↦
      (∀ j < 8, Holds m' (opO38 32 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      Stream37 m' (opO38 32 4) (opOB38 32 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      Desc38 callD38 103 (demoVals38 32 0 0 42) m' := by
  have kb : keyBits38 32 = 42 := by
    unfold keyBits38; rw [show Nat.clog 2 (32 + 2) = 6 by decide]
  have z : zz38 32 = 64 := by decide
  refine MemSpec.mono (callDemo38_spec (by norm_num) (by norm_num) (by rw [z]; norm_num) m) ?_
  rintro _ _ ⟨-, h2, h3, -, h5⟩
  rw [kb] at h5
  exact ⟨h2, h3, h5⟩

public theorem callDemoA38_shape : callDemo38 32 0 0 =
    .seq (storeWords38 120 [32, 0, 0]) (.seq (storeWords38 496 (demoReq38 32))
    (.seq opDescFill38 (.seq (dictInit38 (nsDictS38 32 0 0 (keyBits38 32)))
    (.seq (storeWords38 (nsV38 32 0 0) [0, 0, 0, 0])
    (.seq (storeWords38 (wsBase38 32) opWords38) (denseOpS38Dyn callD38)))))) := rfl

public theorem callDemo38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (callDemo38 n t g) m := by
  refine SafeAtG.of_realFree_memSpec ?_ (callDemo38_spec hn ht hg m)
  simp only [callDemo38, Stmt.RealFree, storeWords38_realFree, dictInit38_realFree,
    denseOpS38Dyn_realFree, opDescFill38_realFree, Bool.and_true]

end Demo

#print axioms callMap38_sorted
#print axioms seg_mono38
#print axioms seg_big38
#print axioms admissible38
#print axioms callRegion38_ok
#print axioms setupWin38_ok
#print axioms callD38_low
#print axioms callC38_low
#print axioms copyRun38_spec
#print axioms tailA38_spec
#print axioms tailB38_spec
#print axioms tailC38_spec
#print axioms opDescFill38_spec
#print axioms rgCtlSetup38_spec
#print axioms rgSetupRegroup38_spec
#print axioms rgKeys38
#print axioms denseOpS38Dyn_rgIn38
#print axioms denseRegroup38_spec
#print axioms trieDescFillC38_spec
#print axioms callT38_placement
#print axioms copyRun38_realFree
#print axioms opTail38_realFree
#print axioms opDescFill38_realFree
#print axioms rgCtlSetup38_realFree
#print axioms trieDescFillC38_realFree
#print axioms opDescFill38_safe
#print axioms rgCtlSetup38_safe
#print axioms trieDescFillC38_safe
#print axioms callDemo38_spec
#print axioms callDemoA38_spec
#print axioms callDemoA38_shape
#print axioms callDemo38_safe

end BeyondImp038CallSetup
