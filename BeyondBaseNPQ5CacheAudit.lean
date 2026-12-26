module

public import BeyondBaseNPCacheUpAudit
public import BeyondBaseNPBfsAudit
public import Query74RecordsProjectAudit
import all Query74RecordsProjectAudit
import all Cache74DownAudit
import all Cache74NodeDownAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPQ5Cache

open UDG.Ram BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaseNPSetupKeys BaseNPOwnEnv
  BaseNPGeomClass BaseNPCacheUp BaseNPBfs BaseNPTarget BaselineAudit Set

section Pure

public theorem target74Center_mem_projClass {n : ℕ} (point : UDG.Spec.Input n)
    (xs : List ((ℕ × ℕ) × Fin n)) (o : ℕ) (t : Fin xs.length) :
    target74Center (fun v ↦ halfCoordinates (point v)) xs o t ∈
      projClass point (offsetI74 o) (offsetJ74 o) :=
  ⟨xs[t].2, rfl⟩

public theorem proj74Center_mem_projClass {n : ℕ} (point : UDG.Spec.Input n) (i j : ℤ)
    (r : (ℕ × ℕ) × Fin n) :
    proj74Center i j (recCenter74 fun v ↦ halfCoordinates (point v)) r ∈ projClass point i j :=
  ⟨r.2, rfl⟩

end Pure

section Proj

variable {w : ℕ} {L : Set ℝ}

public theorem proj74Body_gen {C p q a b d : ℕ} {z : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    {σ : Store w} (hmem : σ.memory = m)
    (ctrlP : C + 9 ≤ p) (ctrlQ : C + 9 ≤ q) (order : q ≤ p ∨ p + 4 ≤ q)
    (pFit : p + 4 < 2 ^ w) (qFit : q + 4 < 2 ^ w)
    (c1 : Holds m (C + 1) p) (c2 : Holds m (C + 2) q)
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)))
    (c4 : m (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)))
    (r0 : Holds m p a) (r1 : Holds m (p + 1) b)
    (r2 : m (BitVec.ofNat w (p + 2)) = some (.real z.1))
    (r3 : m (BitVec.ofNat w (p + 3)) = some (.real z.2))
    (h1 : z.1 ∈ Adm L d) (h2 : z.2 ∈ Adm L d) (hi : (i : ℝ) ∈ Adm L d)
    (hj : (j : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 2)) (proj74Body C) σ := by
  unfold proj74Body
  gstep derefWordCell_spec (p := p) (v := BitVec.ofNat w a) c1 (by cell_read)
  gstep storeWordDeref_spec (p := q) (v := BitVec.ofNat w a) (by cell_read) (by cell_read)
  gstep derefWordCell_spec (p := p) (v := BitVec.ofNat w b) (by cell_read) (by cell_read)
  gstep storeWordDeref_spec (p := q) (v := BitVec.ofNat w b) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := p) (x := z.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := p) (x := z.2) (by cell_read) (by cell_read)
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact proj74Project_gen (by rw [hmem]; cell_read) (by rw [hmem]; cell_read)
    (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) h1 h2 hi hj

@[expose] public def ProjLoopInv {A : Type*} (C N src dst : ℕ) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (xs : List A) (i j : ℤ) (m : Mem w) (r : ℕ) (m' : Mem w) : Prop :=
  r ≤ N ∧ Holds m' C r ∧ Holds m' (C + 1) (src + 4 * (N - r)) ∧
    Holds m' (C + 2) (dst + 4 * (N - r)) ∧
    m' (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)) ∧
    m' (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)) ∧
    (∀ t (h : t < xs.length), t < N - r →
      Holds m' (dst + 4 * t) (start xs[t]) ∧ Holds m' (dst + 4 * t + 1) (stop xs[t]) ∧
      m' (BitVec.ofNat w (dst + 4 * t + 2)) = some (.real (cellTransverse i j (center xs[t]))) ∧
      m' (BitVec.ofNat w (dst + 4 * t + 3)) = some (.real (cellForward i j (center xs[t])))) ∧
    (∀ t (h : t < xs.length), N - r ≤ t →
      Holds m' (src + 4 * t) (start xs[t]) ∧ Holds m' (src + 4 * t + 1) (stop xs[t]) ∧
      m' (BitVec.ofNat w (src + 4 * t + 2)) = some (.real (center xs[t]).1) ∧
      m' (BitVec.ofNat w (src + 4 * t + 3)) = some (.real (center xs[t]).2)) ∧
    Keeps (C + 9) dst (dst + 4 * N) m m' ∧ Same 0 C m m'

public theorem projLoopInv_step {A : Type*} {C N src dst : ℕ} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {i j : ℤ} {m : Mem w}
    (len : xs.length = N) (ctrlS : C + 9 ≤ src) (ctrlD : C + 9 ≤ dst)
    (order : dst ≤ src ∨ src + 4 * N ≤ dst)
    (srcFit : src + 4 * N < 2 ^ w) (dstFit : dst + 4 * N < 2 ^ w) (r : ℕ) (m₁ : Mem w)
    (inv : ProjLoopInv C N src dst start stop center xs i j m (r + 1) m₁) :
    MemSpec (proj74Body C) m₁ fun _ m' ↦ ProjLoopInv C N src dst start stop center xs i j m r m' := by
  obtain ⟨hr, hc, hp, hq, hi, hj, done, todo, keep, same⟩ := inv
  generalize hd : N - (r + 1) = d at hp hq done todo
  have hdN : d < xs.length := by omega
  obtain ⟨t0, t1, t2, t3⟩ := todo d hdN le_rfl
  refine MemSpec.mono (proj74Body_spec (c := r) (p := src + 4 * d) (q := dst + 4 * d)
    (a := start xs[d]) (b := stop xs[d]) (z := center xs[d]) (by omega) (by omega)
    (by omega) (by omega) (by omega) hc hp hq hi hj t0 t1 t2 t3) ?_
  rintro k m₂ ⟨d0, d1, d2, d3, d4, e0, e1, e2, e3, keep2, same2, cost⟩
  have Nr : N - r = d + 1 := by omega
  refine ⟨by omega, d0, ?_, ?_, d3, d4, ?_, ?_, ?_, same.trans same2⟩
  · rw [Nr, show src + 4 * (d + 1) = src + 4 * d + 4 by ring]; exact d1
  · rw [Nr, show dst + 4 * (d + 1) = dst + 4 * d + 4 by ring]; exact d2
  · intro t h ht
    rw [Nr] at ht
    by_cases e : t = d
    · subst e
      exact ⟨e0, e1, e2, e3⟩
    · obtain ⟨a0, a1, a2, a3⟩ := done t h (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a0
      · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a1
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact a2
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact a3
  · intro t h ht
    rw [Nr] at ht
    obtain ⟨a0, a1, a2, a3⟩ := todo t h (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a0
    · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a1
    · rw [keep2.read (by omega) (by omega) (by omega)]; exact a2
    · rw [keep2.read (by omega) (by omega) (by omega)]; exact a3
  · exact keep.trans (keep2.mono le_rfl (by omega) (by omega))

public theorem proj74Loop_gen {A : Type*} {C N src dst d : ℕ} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {i j : ℤ} {m : Mem w} {σ : Store w}
    (hmem : σ.memory = m)
    (len : xs.length = N) (ctrlS : C + 9 ≤ src) (ctrlD : C + 9 ≤ dst)
    (order : dst ≤ src ∨ src + 4 * N ≤ dst)
    (srcFit : src + 4 * N < 2 ^ w) (dstFit : dst + 4 * N < 2 ^ w)
    (recs : CacheRecordWords m start stop center src xs)
    (c0 : Holds m C N) (c1 : Holds m (C + 1) src) (c2 : Holds m (C + 2) dst)
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)))
    (c4 : m (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)))
    (hc : ∀ a ∈ xs, (center a).1 ∈ Adm L d ∧ (center a).2 ∈ Adm L d)
    (hi : (i : ℝ) ∈ Adm L d) (hj : (j : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 2)) (proj74Loop C) σ := by
  have get := recs.get
  unfold proj74Loop
  refine whileCell_gen (Inv := ProjLoopInv C N src dst start stop center xs i j m)
    (fun r m₁ h ↦ ⟨h.2.1, by have := h.1; omega⟩)
    (projLoopInv_step len ctrlS ctrlD order srcFit dstFit) ?_ (N := N) ?_
  · rintro r τ ⟨hr, hc0, hp, hq, hi', hj', done, todo, keep, same⟩
    generalize hd : N - (r + 1) = d' at hp hq done todo
    have hdN : d' < xs.length := by omega
    obtain ⟨t0, t1, t2, t3⟩ := todo d' hdN le_rfl
    have mem : xs[d'] ∈ xs := List.getElem_mem hdN
    exact proj74Body_gen rfl (p := src + 4 * d') (q := dst + 4 * d') (a := start xs[d'])
      (b := stop xs[d']) (z := center xs[d']) (by omega) (by omega) (by omega) (by omega)
      (by omega) hp hq hi' hj' t0 t1 t2 t3 (hc _ mem).1 (hc _ mem).2 hi hj
  · rw [hmem]
    exact ⟨le_rfl, c0, by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero], c3, c4,
      fun t h ht ↦ by omega, fun t h _ ↦ get t h, Keeps.refl _ _ _ _, Same.refl _ _ _⟩

set_option maxHeartbeats 1600000 in

public theorem proj74Slab_gen {sv inB : ℕ} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    {p : ℝ × ℝ} {i j : ℤ}
    (fits : 256 < 2 ^ w) (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ)))
    (h1 : p.1 ∈ Adm L 1) (h2 : p.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 1)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 1) (quarter : ((1 / 4 : ℚ) : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 8) proj74Slab σ := by
  unfold proj74Slab
  gstep bumpCell_spec (mult := 2) inCell sCell
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.2) (by cell_read) (by cell_read)
  have c140 : σc.memory (BitVec.ofNat w 140) = some (.real p.1) := by rw [hmem]; cell_read
  have c141 : σc.memory (BitVec.ofNat w 141) = some (.real p.2) := by rw [hmem]; cell_read
  have c161 : σc.memory (BitVec.ofNat w 161) = some (.real (i : ℝ)) := by rw [hmem]; cell_read
  have c162 : σc.memory (BitVec.ofNat w 162) = some (.real (j : ℝ)) := by rw [hmem]; cell_read
  have f : (162 : ℕ) < 2 ^ w := by omega
  clear hmem
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold proj74Cell computeHalfUnitCell proj74RealConst proj74RealOp proj74Project
    projectCellOffset proj74RealUnary loadRealReg storeRealReg
  repeat' gs3
  all_goals trivial

public theorem query74Project_gen {N sv inB src dst : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {p : ℝ × ℝ} {i j : ℤ} {m : Mem w} {σ : Store w}
    (hmem : σ.memory = m)
    (len : xs.length = N) (fits : 256 < 2 ^ w) (srcLow : 256 ≤ src) (dstLow : 256 ≤ dst)
    (order : dst ≤ src ∨ src + 4 * N ≤ dst)
    (srcFit : src + 4 * N < 2 ^ w) (dstFit : dst + 4 * N < 2 ^ w)
    (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (recs : CacheRecordWords m start stop center src xs)
    (c152 : Holds m 152 dst) (c153 : Holds m 153 N) (c155 : Holds m 155 src)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ)))
    (hc : ∀ a ∈ xs, (center a).1 ∈ Adm L 1 ∧ (center a).2 ∈ Adm L 1)
    (h1 : p.1 ∈ Adm L 1) (h2 : p.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 1)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 1) (quarter : ((1 / 4 : ℚ) : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 8) query74Project σ := by
  unfold query74Project
  refine gseqG hmem (proj74Slab_gen hmem fits inLow inFit sCell inCell xCell yCell iCell jCell
    h1 h2 hi hj two half quarter)
    (proj74Slab_spec fits inLow inFit sCell inCell xCell yCell iCell jCell) ?_
  rintro m₁ k₁ ⟨l1, r1, h1', same1, keep1, -⟩ σ₁ hmem
  have rd (a : ℕ) (ha : 144 ≤ a) (fa : a < 2 ^ w) :
      m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := keep1.read fa ha (Or.inr (Nat.zero_le a))
  have recs₁ : CacheRecordWords m₁ start stop center src xs :=
    CacheRecordWords.of_same (fun a fa la ua ↦ rd a (by omega) fa) (by omega) recs
  have c153' : Holds m₁ 153 N := by rw [Holds, rd 153 (by omega) (by omega)]; exact c153
  have c155' : Holds m₁ 155 src := by rw [Holds, rd 155 (by omega) (by omega)]; exact c155
  have c152' : Holds m₁ 152 dst := by rw [Holds, rd 152 (by omega) (by omega)]; exact c152
  have i' : m₁ (BitVec.ofNat w 161) = some (.real (i : ℝ)) := by
    rw [rd 161 (by omega) (by omega)]; exact iCell
  have j' : m₁ (BitVec.ofNat w 162) = some (.real (j : ℝ)) := by
    rw [rd 162 (by omega) (by omega)]; exact jCell
  gstep copyWordCell_spec c153'
  gstep copyWordCell_spec (by cell_read)
  gstep copyWordCell_spec (by cell_read)
  gstep copyRealCell_spec (by cell_read)
  gstep copyRealCell_spec (by cell_read)
  have recs₂ := CacheRecordWords.of_same (m' := cellUpdate (cellUpdate (cellUpdate (cellUpdate
    (cellUpdate m₁ 136 (.word (BitVec.ofNat w N))) 137 (.word (BitVec.ofNat w src))) 138
      (.word (BitVec.ofNat w dst))) 139 (.real (i : ℝ))) 140 (.real (j : ℝ)))
    (fun a fa la ua ↦ by cell_read) (by omega) recs₁
  exact (proj74Loop_gen (C := 136) (i := i) (j := j) (d := 1) hmem len (by omega) (by omega)
    order srcFit dstFit recs₂ (by hold_read) (by hold_read) (by hold_read) (by cell_read)
    (by cell_read) hc hi hj).mono (Adm.mono L (by omega))

end Proj

section Down

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem nodeDownOwn_gen {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {a recBase t lo len S0 Lbase base D N : ℕ}
    {left R right : ℝ} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (hD : Nat.clog 2 (wholeBlockList recs start stop (lo, lo + len)).length = D)
    (hN : 2 ^ D = N) (positive : left < right)
    (full : ∀ x ∈ recs, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center x).1) ^ 2)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S0)
    (srcBelow : S0 + 2 * recs.length ≤ a) (descBelow : a + 7 ≤ t)
    (fits : t + 3 * recs.length < 2 ^ w) (hiFit : lo + len < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (c96 : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)))
    (c97 : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)))
    (c101 : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w t)))
    (c129 : m (BitVec.ofNat w 129) = some (.word (BitVec.ofNat w S0)))
    (c130 : m (BitVec.ofNat w 130) = some (.word (BitVec.ofNat w Lbase)))
    (c131 : m (BitVec.ofNat w 131) = some (.word (BitVec.ofNat w base)))
    (c132 : m (BitVec.ofNat w 132) = some (.real left))
    (c133 : m (BitVec.ofNat w 133) = some (.real R))
    (c134 : m (BitVec.ofNat w 134) = some (.real right))
    (hdrLo : m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (hdrHi : m (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w (lo + len))))
    (records : CacheRecordWords m start stop center recBase recs)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ x ∈ recs, center x ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) nodeDownOwn σ := by
  have wide : 256 < 2 ^ w := by omega
  have hmn : (wholeBlockList recs start stop (lo, lo + len)).length ≤ recs.length :=
    List.length_filter_le _ _
  have hlen : ((wholeBlockList recs start stop (lo, lo + len)).map center).length =
      (wholeBlockList recs start stop (lo, lo + len)).length := List.length_map _
  unfold nodeDownOwn
  refine gseq hmem (by rfl) (nodeDownOwnPrep_spec (hi := lo + len) wide (by omega) (by omega) c96
    c97 c98 c129 hdrLo hdrHi) ?_
  rintro m₁ k₁ ⟨p0, p1, p8, p10, p11, p104, p105, keep1, -⟩ σ₁ hm₁
  refine gseq hm₁ (by rfl) (cacheOwnScan_spec (C := 0) (base := recBase) (S := S0) (recs := recs)
    (block := (lo, lo + len)) (center := center) (by omega) (by omega) (by omega)
    (show lo < 2 ^ w by omega) (show lo + len < 2 ^ w by omega) recFits p0 p1 p8 p10 p11
    (CacheRecordWords.of_same (keep1.same (by omega) (Or.inr (by omega))) (by omega) records)) ?_
  rintro m₂ k₂ ⟨src, -, c9, -, -, keep2, -, -⟩ σ₂ hm₂
  have b1 : ∀ x, x < 2 ^ w → 12 ≤ x → (x < 104 ∨ 106 ≤ x) →
      (x < S0 ∨ S0 + 2 * (wholeBlockList recs start stop (lo, lo + len)).length ≤ x) →
      m₂ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x fx h12 h104 hS' ↦ (keep2.read fx (by omega) hS').trans (keep1.read fx h12 h104)
  refine gseq hm₂ (by rfl) (nodeDownOwnMid_spec (a := a) (t := t) wide c9
    ((b1 _ (by omega) (by omega) (by omega) (by omega)).trans c96)
    ((b1 _ (by omega) (by omega) (by omega) (by omega)).trans c101)) ?_
  rintro m₃ k₃ ⟨q128, q135, q136, fr3, -⟩ σ₃ hm₃
  have b3 : ∀ x, x < 2 ^ w → 12 ≤ x → (x < 104 ∨ 106 ≤ x) →
      (x < S0 ∨ S0 + 2 * (wholeBlockList recs start stop (lo, lo + len)).length ≤ x) →
      x ≠ 128 → x ≠ 135 → x ≠ 136 → m₃ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x fx h12 h104 hS' h1 h2 h3 ↦ (fr3 x fx h1 h2 h3).trans (b1 x fx h12 h104 hS')
  have fullC : ∀ c ∈ (wholeBlockList recs start stop (lo, lo + len)).map center,
      ∀ y ∈ Icc left right, 0 ≤ R - (y - c.1) ^ 2 := by
    intro c hc' y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    simp only [wholeBlockList, List.mem_filter] at hx
    exact full x hx.1 y hy

  have hcW : ∀ c ∈ (wholeBlockList recs start stop (lo, lo + len)).map center, c ∈ S := by
    intro c hc'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    simp only [wholeBlockList, List.mem_filter] at hx
    exact hc x hx.1
  subst hm₃
  refine GeneratesAt.seq (cacheOwn74_gen (O := 128) (S0 := S0) (Lbase := Lbase) (base := base)
    (p := a + 4) (dE := t) (lo := left) (R := R) (hi := right)
    (centers := (wholeBlockList recs start stop (lo, lo + len)).map center)
    (by rw [hlen]; exact hD) hN positive fullC (by norm_num) (by omega) lensBelow srcAbove
    (by omega) (by omega) (by omega)
    ⟨by rw [hlen]; exact q128,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c129,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c130,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c131,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c132,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c133,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c134,
      q135, q136⟩
    (SrcCenters.of_same_two (fun x fx lx ux ↦ fr3 x fx (by omega) (by omega) (by omega))
      (by omega) src) hS hR hE two four hlo hcW hhi)
    fun _ _ _ σ₄ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₄

public theorem cacheNodeDown74_gen {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A}
    {a recBase level width t rt kb lo len S0 Lbase base D N : ℕ} {left R right : ℝ} {σ : Store w}
    (hD : Nat.clog 2 (wholeBlockList recs start stop (lo, lo + len)).length = D)
    (hN : 2 ^ D = N) (positive : left < right)
    (full : ∀ x ∈ recs, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center x).1) ^ 2)
    (lenPos : 0 < len) (widthPos : 0 < width)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ rt)
    (routeBelow : rt + 4 * nodeDownOffset start stop recs lo len width
      (nodeDownCount level len width) ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S0)
    (srcBelow : S0 + 2 * recs.length ≤ a) (kidsAbove : a + 13 ≤ kb)
    (kidsBelow : kb + 13 * nodeDownCount level len width ≤ t)
    (fits : t + 4 * recs.length + nodeDownCount level len width < 2 ^ w)
    (hiFit : lo + len + width < 2 ^ w) (levelFit : level < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (cells : NodeDownCells σ.memory a recBase recs.length level width t rt kb S0 Lbase base left R
      right)
    (hdrLo : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (hdrHi : σ.memory (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w (lo + len))))
    (records : CacheRecordWords σ.memory start stop center recBase recs)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ x ∈ recs, center x ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) cacheNodeDown74 σ := by
  unfold cacheNodeDown74
  exact GeneratesAt.seq (nodeDownOwn_gen rfl hD hN positive full recLow (by omega) lensBelow
    srcAbove srcBelow (by omega) (by omega) (by omega) recFits cells.hdrCell cells.recCell
    cells.countCell cells.topCell cells.srcCell cells.lensCell cells.baseCell cells.leftCell
    cells.radiusCell cells.rightCell hdrLo hdrHi records hS hR hE two four hlo hc hhi)
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

theorem cacheDownBody_gen {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {recs : List A}
    {fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ}
    {F : List (RankRouteNode A)} {m₀ : Mem w} {σ : Store w} {k : ℕ} {x : RankRouteNode A}
    (lay : CacheDownLayout w start stop center R left right recs fanout depth len tab recBase rt0
      lensBase envBase srcBase nodesBase dataBase)
    (cells : CacheDownCells m₀ fanout depth len tab recBase recs.length F.length rt0 lensBase
      envBase srcBase nodesBase dataBase left R right)
    (hF : F = rankArcFlatNodes start stop fanout depth len recs)
    (inv : DownInv start stop center R left right recs F nodesBase dataBase rt0 m₀ k σ.memory)
    (at_k : F[k]? = some x)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) cacheDownBody σ := by
  obtain ⟨-, c157, c158, c101, c103, s150, s129, keep0, done, rt, q, c102, rtLow, hrt, pend⟩ := inv
  have routeCap : rt0 + 4 * (F.map fun x ↦ x.entries.length).sum ≤ lensBase := by
    rw [hF]; exact lay.routeCap
  have nodesBelow : nodesBase + 13 * F.length ≤ dataBase := by rw [hF]; exact lay.nodesBelow
  have dataFit : dataBase + (F.map (cacheDownData start stop center R left right)).sum +
      4 * recs.length < 2 ^ w := by rw [hF]; exact lay.dataFit
  have tabBelow := lay.tabBelow
  have tabLow := lay.tabLow
  have lensBelow := lay.lensBelow
  have srcAbove := lay.srcAbove
  have srcBelow := lay.srcBelow
  have lenFit := lay.lenFit
  have depthFit := lay.depthFit
  have kLt : k < F.length := (List.getElem?_eq_some_iff.mp at_k).1
  have kfc : k < bfsFirstChild (rankRouteKids start stop) F k := by
    rw [hF] at kLt ⊢; exact cacheDown74_lt_firstChild start stop _ recs kLt
  have fcLen : bfsFirstChild (rankRouteKids start stop) F F.length = F.length := by
    rw [hF]; exact cacheDown74_firstChild_length start stop _ recs
  have fcMono := cacheDown74_firstChild_mono (rankRouteKids start stop) F
    (show k + 1 ≤ F.length by omega)
  have slice : ∀ c < x.childCount start stop,
      F[bfsFirstChild (rankRouteKids start stop) F k + c]? = (rankRouteKids start stop x)[c]? := by
    intro c hc'
    rw [hF] at at_k ⊢
    exact rankRouteFlat_child start stop _ recs at_k hc'
  have mem : x ∈ rankArcFlatNodes start stop fanout depth len recs := by
    rw [← hF]; exact List.mem_of_getElem? at_k
  obtain ⟨lo, size, pos, fit, within, hd, sub, eq⟩ :=
    cacheDown74_shape start stop lay.fanoutPos lay.lenPos lay.capacity recs x mem
  obtain ⟨qLow, qTop, p0, p1, p7, p8, p9, prec⟩ := pend k x le_rfl kfc at_k
  have succ := bfsFirstChild_succ (rankRouteKids start stop) at_k
  have dstep := sum_take_step (cacheDownData start stop center R left right) at_k
  have dTot := take_sum_le_sum F (cacheDownData start stop center R left right) (k + 1)
  obtain ⟨h, tree, es⟩ := x
  change tree = canonicalRankLayout fanout h lo size at eq
  change size ≤ fanout ^ h at fit
  change h ≤ depth at hd
  change es.Sublist recs at sub
  change q k + 4 * es.length ≤ rt at qTop
  change σ.memory (BitVec.ofNat w (nodesBase + 13 * k + 8)) =
    some (.word (BitVec.ofNat w es.length)) at p8
  change σ.memory (BitVec.ofNat w (nodesBase + 13 * k + 9)) = some (.word (BitVec.ofNat w h)) at p9
  change CacheRecordWords σ.memory start stop center (q k) es at prec
  subst eq
  have hblock := canonicalRankLayout_block fanout h lo size
  have hcc := cacheDown74_childCount start stop fanout h lo size es
  have hown : (RankRouteNode.value start stop center R left right
      ⟨h, canonicalRankLayout fanout h lo size, es⟩).own =
      nodeDownOwnField start stop center es R left right lo size :=
    nodeDownOwnField_canonical start stop center R left right fanout h lo size es
  have hdata : cacheDownData start stop center R left right
      ⟨h, canonicalRankLayout fanout h lo size, es⟩ =
      3 * arcFieldPieceCount (nodeDownOwnField start stop center es R left right lo size) +
        nodeDownCount h size (fanout ^ (h - 1)) := by
    unfold cacheDownData; rw [hown, hcc]
  rw [show (rankRouteKids start stop ⟨h, canonicalRankLayout fanout h lo size, es⟩).length =
    nodeDownCount h size (fanout ^ (h - 1)) from hcc] at succ
  rw [hdata] at dstep
  have rowsE : ∀ c < nodeDownCount h size (fanout ^ (h - 1)), ∃ y : RankRouteNode A,
      F[bfsFirstChild (rankRouteKids start stop) F k + c]? = some y ∧
      nodeDownOffset start stop es lo size (fanout ^ (h - 1)) (c + 1) =
        nodeDownOffset start stop es lo size (fanout ^ (h - 1)) c + y.entries.length := by
    intro c hc'
    obtain ⟨y, hy, -, hent, -⟩ := cacheDown74_child start stop fanout h lo size es hc'
    refine ⟨y, by rw [slice c (by rw [hcc]; exact hc'), hy], ?_⟩
    rw [nodeDownOffset_succ, hent]
  have ePre := entryPrefix_slice (fun x : RankRouteNode A ↦ x.entries.length)
    (nodeDownOffset_zero start stop es lo size (fanout ^ (h - 1))) rowsE _ le_rfl
  have eTot := take_sum_le_sum F (fun x : RankRouteNode A ↦ x.entries.length)
    (bfsFirstChild (rankRouteKids start stop) F k + nodeDownCount h size (fanout ^ (h - 1)))
  have widthPos : 0 < fanout ^ (h - 1) := pow_pos lay.fanoutPos _
  have widthLe : fanout ^ (h - 1) ≤ fanout ^ depth :=
    Nat.pow_le_pow_right lay.fanoutPos (by omega)
  have esLe : es.length ≤ recs.length := sub.length_le
  have wholeLe : (wholeBlockList es start stop (lo, lo + size)).length ≤ es.length :=
    List.length_filter_le _ _
  have hDle : Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      Nat.clog 2 recs.length := Nat.clog_mono_right _ (by omega)
  have hNle : 2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      2 ^ Nat.clog 2 recs.length := Nat.pow_le_pow_right (by norm_num) hDle
  have mul1 : (Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length + 1) *
      2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      (Nat.clog 2 recs.length + 1) * 2 ^ Nat.clog 2 recs.length :=
    Nat.mul_le_mul (by omega) hNle
  have mul2 : Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length *
      (9 * 2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length) ≤
      Nat.clog 2 recs.length * (9 * 2 ^ Nat.clog 2 recs.length) :=
    Nat.mul_le_mul hDle (by omega)
  have wide : 256 < 2 ^ w := by omega
  have hw0 : h = 0 → fanout ^ (h - 1) = 1 := by intro h0; rw [h0]; simp
  unfold cacheDownBody
  refine gseq rfl (by rfl) (cacheDownLoad_spec (a := nodesBase + 13 * k) (tab := tab) (q := q k)
    (n := es.length) (lev := h) (wv := fanout ^ (h - 1)) wide (by omega) (by omega) tabLow
    (by omega) (by omega) c157 ((s150.read (by omega) (by omega) (by omega)).trans cells.tabCell)
    p7 p8 p9 hw0 ?_) ?_
  · intro h0
    exact (keep0.read (by omega) (by omega) (Or.inl (by omega))).trans
      (cells.table (h - 1) (by omega))
  rintro m₁ k₁ ⟨l96, l97, l98, l99, l100, fl, -⟩ σ₁ hm₁
  subst hm₁
  have r101 := (fl 101 (by omega) (by omega) (by omega)).trans c101
  have r102 := (fl 102 (by omega) (by omega) (by omega)).trans c102
  have r103 := (fl 103 (by omega) (by omega) (by omega)).trans c103
  have r129 := (fl 129 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.srcCell)
  have r130 := (fl 130 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.lensCell)
  have r131 := (fl 131 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.envCell)
  have r132 := (fl 132 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.leftCell)
  have r133 := (fl 133 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.radiusCell)
  have r134 := (fl 134 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.rightCell)
  have hdrLo : σ₁.memory (BitVec.ofNat w (nodesBase + 13 * k)) =
      some (.word (BitVec.ofNat w lo)) :=
    (fl _ (by omega) (by omega) (by omega)).trans (word_eq p0 (by simp [hblock]))
  have hdrHi : σ₁.memory (BitVec.ofNat w (nodesBase + 13 * k + 1)) =
      some (.word (BitVec.ofNat w (lo + size))) :=
    (fl _ (by omega) (by omega) (by omega)).trans (word_eq p1 (by simp [hblock]))
  have records₁ : CacheRecordWords σ₁.memory start stop center (q k) es :=
    CacheRecordWords.of_same (fun i fi li ui ↦ fl i fi (by omega) (by omega)) (by omega) prec
  exact GeneratesAt.seq (cacheNodeDown74_gen (recs := es) (a := nodesBase + 13 * k)
    (recBase := q k) (level := h) (width := fanout ^ (h - 1))
    (t := dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum)
    (rt := rt) (kb := nodesBase + 13 * bfsFirstChild (rankRouteKids start stop) F k)
    (lo := lo) (len := size) (S0 := srcBase) (Lbase := lensBase) (base := envBase)
    rfl rfl lay.positive (fun r hr ↦ lay.full r (sub.subset hr)) pos widthPos qLow qTop
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun r hr ↦ lay.recFits r (sub.subset hr))
    ⟨l96, l97, l98, l99, l100, r101, r102, r103, r129, r130, r131, r132, r133, r134⟩
    hdrLo hdrHi records₁ hS hR hE two four hlo (fun r hr ↦ hc r (sub.subset hr)) hhi)
    fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem cacheDown74_gen {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {recs : List A}
    {fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ} {m : Mem w}
    {σ : Store w} (hmem : σ.memory = m)
    (lay : CacheDownLayout w start stop center R left right recs fanout depth len tab recBase rt0
      lensBase envBase srcBase nodesBase dataBase)
    (cells : CacheDownCells m fanout depth len tab recBase recs.length
      (rankArcFlatNodes start stop fanout depth len recs).length rt0 lensBase envBase srcBase
      nodesBase dataBase left R right)
    (records : CacheRecordWords m start stop center recBase recs)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) cacheDown74 σ := by
  set F := rankArcFlatNodes start stop fanout depth len recs with hF
  have nodesBelow := lay.nodesBelow
  have dataFit := lay.dataFit
  have tLt : F.length < 2 ^ w := by rw [hF]; omega
  unfold cacheDown74
  refine gseq hmem (by rfl) (cacheDownSetup_spec lay cells records) ?_
  rintro m₁ k₁ ⟨inv0, -⟩ σ₁ hm₁
  refine whileCell_gen
    (Inv := fun i m' ↦ i ≤ F.length ∧
      DownInv start stop center R left right recs F nodesBase dataBase rt0 m (F.length - i) m')
    (fun i m' h ↦ ⟨by rw [h.2.2.2.1, show F.length - (F.length - i) = i by omega], by omega⟩)
    ?_ ?_ (N := F.length) ⟨le_rfl, by rw [hm₁, Nat.sub_self]; exact inv0⟩
  · rintro i m' ⟨hi, ig⟩
    obtain ⟨x, hx⟩ : ∃ x, F[F.length - (i + 1)]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine MemSpec.mono (cacheDownBody_step lay cells hF ig hx) ?_
    rintro c m'' ⟨ig', -⟩
    exact ⟨by omega, by rwa [show F.length - (i + 1) + 1 = F.length - i by omega] at ig'⟩
  · rintro i τ ⟨hi, ig⟩
    obtain ⟨x, hx⟩ : ∃ x, F[F.length - (i + 1)]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact cacheDownBody_gen lay cells hF ig hx hS hR hE two four hlo hc hhi

end Down

section Up

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem cacheUp74_canonical_gen {G H W nb t0 ae ac se sc oe oc scrCap outCap M n len : ℕ}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    {vb : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : left < right) (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) (count : 2 * M ≤ n ^ 2 + 3 * n)
    (outLe : rankArcExplicitCap M ≤ outCap) (scrLe : 4 * rankArcExplicitCap M ≤ scrCap)
    (dataAbove : nb + 13 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length ≤ t0)
    (dataRoom : t0 + 3 * rankArcExplicitCap M ≤ ae)
    (control : FoldControl σ.memory H left R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w G) = some (.word (BitVec.ofNat w
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length)))
    (baseCell : σ.memory (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M))[k]? = some x →
      UpNodeInput σ.memory start stop center R left right
        (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len (List.finRange M))
        nb t0 (vb k) k x)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ i, center i ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (cacheUp74 G H W) σ := by
  obtain ⟨capPiece, total, -, -, -, -, fold, -, -⟩ :=
    rankArcListCache74_size start stop center R left right positive proper full lenPos lenFit count
  have valid := buildRankArcCacheList_fieldsValid start stop center R left right positive
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)
    (fun r _ ↦ full r)
  have weights : ((rankRouteFlat start stop
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
      (List.finRange M)).map (upDataWeight start stop center R left right)).sum ≤
      rankArcExplicitCap M :=
    (upDataWeight_sum_le start stop center R left right
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)).trans
      total
  exact cacheUp74_gen (cap := rankArcExplicitCap M) (vb := vb) space ctrl loopAbove loopBelow
    nodesAbove positive dataAbove (by omega) ⟨capPiece, fold, valid⟩ outLe scrLe control countCell
    baseCell topCell input (fun r _ ↦ hc r) hhi hS hR hE two four hlo

public theorem cacheUp74_canonical_safe {G H W nb t0 ae ac se sc oe oc scrCap outCap M n len : ℕ}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    {vb : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : left < right) (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) (count : 2 * M ≤ n ^ 2 + 3 * n)
    (outLe : rankArcExplicitCap M ≤ outCap) (scrLe : 4 * rankArcExplicitCap M ≤ scrCap)
    (dataAbove : nb + 13 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length ≤ t0)
    (dataRoom : t0 + 3 * rankArcExplicitCap M ≤ ae)
    (control : FoldControl σ.memory H left R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w G) = some (.word (BitVec.ofNat w
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length)))
    (baseCell : σ.memory (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M))[k]? = some x →
      UpNodeInput σ.memory start stop center R left right
        (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len (List.finRange M))
        nb t0 (vb k) k x)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ i, center i ∈ S) (hhi : right ∈ E) :
    MemSpec (cacheUp74 G H W) σ.memory (fun k m' ↦ ∃ T, t0 ≤ T ∧
        T ≤ t0 + 3 * rankArcExplicitCap M ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w T)) ∧
      (∀ mutable : Set ℕ, Disjoint mutable (Ico nb T) →
        RankArcPackedTreeMemory mutable m' nb
          (buildRankArcCacheList start stop center R left right
            (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M))) ∧
      Keeps (G + 2) nb (oc + 2 * outCap) σ.memory m' ∧ Same 160 256 σ.memory m' ∧
      Same (nb + 13 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length) t0 σ.memory m' ∧
      Same 0 (H + 2) σ.memory m' ∧ Same (H + 8) (H + 14) σ.memory m' ∧
      Same (H + 32) W σ.memory m' ∧ Same (W + 17) G σ.memory m' ∧
      k ≤ ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
          (List.finRange M)).map (rankArcFlatUpCost start stop center R left right)).sum +
        20 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
          (List.finRange M)).length + 23) ∧
      GeneratesAt (Adm L (mergeDepth d e)) (cacheUp74 G H W) σ ∧
      GoodCache S E R (buildRankArcCacheList start stop center R left right
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) :=
  ⟨cacheUp74_canonical_spec space ctrl loopAbove loopBelow nodesAbove positive proper full lenPos
      lenFit count outLe scrLe dataAbove dataRoom control countCell baseCell topCell input,
    cacheUp74_canonical_gen space ctrl loopAbove loopBelow nodesAbove positive proper full lenPos
      lenFit count outLe scrLe dataAbove dataRoom control countCell baseCell topCell input
      hS hR hE two four hlo hc hhi,
    buildRankArcCacheList_good start stop center left right _ _ (fun r _ ↦ hc r) hhi⟩

end Up

section Build

variable {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

set_option maxHeartbeats 1600000 in

public theorem cacheBuild74_gen {n Δ M len recBase : ℕ} {m : Mem (wordWidth 96 n)}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    (count : 2 * M ≤ n ^ 2 + 3 * n) (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1)
    (proper : ∀ i, start i < stop i ∧ stop i ≤ len) (positive : left < right)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (dir : Dir74 m n Δ) (recLow : cstackBase ≤ recBase)
    (recBelow : recBase + 4 * M ≤ regionBase n .build + seg n / 8)
    (recCell : m (BitVec.ofNat (wordWidth 96 n) 152) =
      some (.word (BitVec.ofNat (wordWidth 96 n) recBase)))
    (countCell : m (BitVec.ofNat (wordWidth 96 n) 153) =
      some (.word (BitVec.ofNat (wordWidth 96 n) M)))
    (lenCell : m (BitVec.ofNat (wordWidth 96 n) 154) =
      some (.word (BitVec.ofNat (wordWidth 96 n) len)))
    (leftCell : m (BitVec.ofNat (wordWidth 96 n) 132) = some (.real left))
    (radiusCell : m (BitVec.ofNat (wordWidth 96 n) 133) = some (.real R))
    (rightCell : m (BitVec.ofNat (wordWidth 96 n) 134) = some (.real right))
    (records : CacheRecordWords m start stop center recBase (List.finRange M))
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ i, center i ∈ S) (hhi : right ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) cacheBuild74 σ := by
  have hB : regionBase n .build = 24 * seg n := rfl
  have hC : regionBase n .cache = 25 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have fit := segments_fit n
  have segDiv := cacheBuild74_seg_div n
  have quad := quadratic_le_seg n
  have cc := cacheCells_le_seg n
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have rl : 256 ≤ recBase := recLow
  have wide : 256 < 2 ^ wordWidth 96 n := by omega
  have segLt : seg n < 2 ^ wordWidth 96 n := by omega
  obtain ⟨wide4, lenW⟩ := cacheBuild74_word count lenFit lenPos
  have proper' : ∀ i, start i < stop i := fun i ↦ (proper i).1
  obtain ⟨-, -, -, -, cellsP, cells16, -, -, -⟩ := rankArcListCache74_size start stop center R
    left right positive proper' full lenPos lenFit count
  have capU := rankArcExplicitCap_le_mergeUnit count
  obtain ⟨f1, -, -, -, -⟩ := cache74_build_fits (m := M) count lenFit le_rfl
  have hT := rankArcFlatNodes_length_eq_total start stop (List.finRange M) lenPos
  have hdata : ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).map (cacheDownData start stop center R left right)).sum + 1 ≤
      3 * rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) +
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length :=
    cacheDown74_data_le start stop center R left right _ _
  have hnodes : (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length = rankArcCacheNodeCount (buildRankArcCacheList start stop center R
        left right (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
        (List.finRange M)) :=
    rankRouteFlat_length_eq_nodeCount start stop center R left right _ _
  have lay := cacheBuild74_layout count lenPos lenFit proper positive full rl
    (show recBase + 4 * M ≤ regionBase n .build + 4 * (seg n / 32) by omega)
  have tabBelow := lay.tabBelow
  obtain ⟨dn, dcl, ds, dd, db⟩ := dir
  have c195 : m (BitVec.ofNat (wordWidth 96 n) 195) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (seg n))) := ds
  have c248 : m (BitVec.ofNat (wordWidth 96 n) 248) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (regionBase n .build))) := db .build
  have c249 : m (BitVec.ofNat (wordWidth 96 n) 249) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (regionBase n .cache))) := db .cache
  obtain ⟨-, -, -, depthW, -, totalW⟩ := cacheParams74_values_lt wide4 lenPos
  unfold cacheBuild74

  refine gseq hmem (by rfl) (cacheBuildPre_spec wide segLt c195 c248 lenCell) ?_
  rintro m₁ k₁ ⟨a0, a1, a16, fr₁, hk₁⟩ σ₁ hm₁

  refine gseq hm₁ (by rfl) (cacheParams74_spec (C := 0)
    (tab := regionBase n .build + 4 * (seg n / 32)) wide4 lenPos (by omega) (by omega) a0 a1) ?_
  rintro m₂ k₂ ⟨-, -, -, -, p6, p7, ptab, pS, pK, hk₂⟩ σ₂ hm₂
  have p6' : m₂ (BitVec.ofNat (wordWidth 96 n) 6) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (rankArcDepth len))) := p6
  have p7' : m₂ (BitVec.ofNat (wordWidth 96 n) 7) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (rankArcNodeTotal len))) := p7
  have fr₂ : Keeps 17 (regionBase n .build + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1) m m₂ :=
    (cacheBuild74_widen fr₁).trans (pK.mono (by omega) le_rfl le_rfl)
  have rd₂ : ∀ i, i < 2 ^ wordWidth 96 n → 17 ≤ i →
      i < regionBase n .build + 4 * (seg n / 32) ∨
        regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1 ≤ i →
      m₂ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i fi li wi ↦ fr₂.read fi (by omega) wi

  refine gseq hm₂ (by rfl) (cacheBuildMid_spec wide
    ((pS.read (i := 1) (by omega) (by omega) (by omega)).trans a1) p6' p7'
    ((pK.read (i := 16) (by omega) (by omega) (Or.inl (by omega))).trans a16)
    ((rd₂ 249 (by omega) (by omega) (Or.inl (by omega))).trans c249)) ?_
  rintro m₃ k₃ ⟨b150, b151, b155, b156, b101, b102, b130, b131, b129, s132, s152, fr₃, hk₃⟩ σ₃
    hm₃
  have fr₁₃ : Keeps 157 (regionBase n .build + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1) m m₃ :=
    (fr₂.mono (by omega) le_rfl le_rfl).trans (cacheBuild74_widen fr₃)
  have rd₃ : ∀ i, i < 2 ^ wordWidth 96 n → 157 ≤ i →
      i < regionBase n .build + 4 * (seg n / 32) ∨
        regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1 ≤ i →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i fi li wi ↦ fr₁₃.read fi li wi
  have rdLow : ∀ i, i < 2 ^ wordWidth 96 n → 17 ≤ i → i < 157 → i ≠ 150 → i ≠ 151 →
      i ≠ 155 → i ≠ 156 → i ≠ 101 → i ≠ 102 → i ≠ 129 → i ≠ 130 → i ≠ 131 →
      (132 ≤ i ∧ i < 135 ∨ 152 ≤ i ∧ i < 155) →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) := by
    intro i fi li ui _ _ _ _ _ _ _ _ _ hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [s132.read fi h1 h2, rd₂ i fi (by omega) (Or.inl (by omega))]
    · rw [s152.read fi h1 h2, rd₂ i fi (by omega) (Or.inl (by omega))]
  have records₃ : CacheRecordWords m₃ start stop center recBase (List.finRange M) :=
    CacheRecordWords.of_same (fr₁₃.same (by omega) (Or.inl (by rw [List.length_finRange]; omega)))
      (by rw [List.length_finRange]; omega) records
  have hlen : (List.finRange M).length = M := List.length_finRange
  have cells : CacheDownCells m₃ (rankArcFanout len) (rankArcDepth len) len
      (regionBase n .build + 4 * (seg n / 32)) recBase (List.finRange M).length
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .cache) (regionBase n .cache + 13 * rankArcNodeTotal len) left R right := by
    refine ⟨b150, b151, ?_, ?_, ?_, b155, ?_, b101, b102, b129, b130, b131, ?_, ?_, ?_, ?_⟩
    · rw [rdLow 152 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨le_rfl, by omega⟩)]
      exact recCell
    · rw [hlen, rdLow 153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)]
      exact countCell
    · rw [rdLow 154 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)]
      exact lenCell
    · rw [hT]; exact b156
    · rw [rdLow 132 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨le_rfl, by omega⟩)]
      exact leftCell
    · rw [rdLow 133 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)]
      exact radiusCell
    · rw [rdLow 134 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)]
      exact rightCell
    · intro j hj
      have := ptab j hj
      rw [fr₃.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]
      exact this

  refine gseqG hm₃ (cacheDown74_gen hm₃ lay cells records₃ hS hR hE two four hlo
    (fun r _ ↦ hc r) hhi) (cacheDown74_spec lay cells records₃) ?_
  rintro m₄ k₄ ⟨done₄, d101, -, s150, s129, s160, keep₄, hk₄⟩ σ₄ hm₄
  have c195₄ : m₄ (BitVec.ofNat (wordWidth 96 n) 195) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (seg n))) := by
    rw [s160.read (by omega) (by omega) (by omega),
      rd₃ 195 (by omega) (by omega) (Or.inl (by omega))]
    exact c195

  refine gseq hm₄ (by rfl) (cacheBuildPost_spec wide segLt
    ((s129.read (i := 132) (by omega) (by omega) (by omega)).trans
      (cells.leftCell))
    ((s129.read (i := 133) (by omega) (by omega) (by omega)).trans cells.radiusCell)
    ((s150.read (i := 156) (by omega) (by omega) (by omega)).trans b156)
    ((s150.read (i := 150) (by omega) (by omega) (by omega)).trans b150) d101 c195₄) ?_
  rintro m₅ k₅ ⟨u96, u97, u145, u146, u118, u108, u109, u104, u105, u106, u107, fr₅, hk₅⟩ σ₅ hm₅
  subst hm₅
  have done₅ : ∀ j x, (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M))[j]? = some x →
      CacheDownDone σ₅.memory start stop center R left right (regionBase n .cache)
        (regionBase n .cache + 13 * j)
        (regionBase n .cache + 13 * rankArcNodeTotal len +
          (((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
            (List.finRange M)).take j).map (cacheDownData start stop center R left right)).sum)
        (bfsFirstChild (rankRouteKids start stop) (rankArcFlatNodes start stop (rankArcFanout len)
          (rankArcDepth len) len (List.finRange M)) j) x := by
    intro j x hx
    have jLt := (List.getElem?_eq_some_iff.mp hx).1
    have step := sum_take_step (cacheDownData start stop center R left right) hx
    have le := cacheBuild74_take_sum_le (rankArcFlatNodes start stop (rankArcFanout len)
      (rankArcDepth len) len (List.finRange M)) (cacheDownData start stop center R left right)
      (j + 1)
    exact (done₄ j x hx).of_same (fr₅.same (by omega) (Or.inr (Nat.zero_le _)))
      (fr₅.same (by omega) (Or.inr (Nat.zero_le _))) (by omega) (by omega)
  have blocks : ∀ x ∈ rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M), x.tree.block.1 < 2 ^ wordWidth 96 n ∧
        x.tree.block.2 < 2 ^ wordWidth 96 n := by
    intro x mem
    obtain ⟨lo, size, -, -, within, -, -, eq⟩ := cacheDown74_shape start stop lay.fanoutPos lenPos
      lay.capacity (List.finRange M) x mem
    rw [eq, canonicalRankLayout_block]
    dsimp only
    omega
  have input := cacheBuild74_upInput (m := σ₅.memory) (nb := regionBase n .cache)
    (dataBase := regionBase n .cache + 13 * rankArcNodeTotal len) (by omega) blocks done₅
  have space : FoldSpace (wordWidth 96 n) 96 128 (regionBase n .cache + seg n)
      (regionBase n .cache + seg n + seg n / 32)
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32) + seg n / 32)
      (4 * (seg n / 32)) (seg n / 32) :=
    ⟨by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have control : FoldControl σ₅.memory 96 left R (regionBase n .cache + seg n)
      (regionBase n .cache + seg n + seg n / 32)
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32) + seg n / 32) :=
    ⟨u96, u97, u104, u105, u106, u107, u108, u109⟩
  have u145' : σ₅.memory (BitVec.ofNat (wordWidth 96 n) 145) = some (.word (BitVec.ofNat
      (wordWidth 96 n) (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length)) := by
    rw [hT]; exact u145

  exact cacheUp74_canonical_gen (G := 145) (H := 96) (W := 128) (n := n)
    (vb := cacheBuildVb start stop center R left right (rankArcFlatNodes start stop
      (rankArcFanout len) (rankArcDepth len) len (List.finRange M))
      (regionBase n .cache + 13 * rankArcNodeTotal len))
    space (by norm_num) (by norm_num) (by norm_num) (by omega) positive proper' full lenPos lenFit
    count capU (by omega) (by omega) (by omega) control u145' u146 u118 input
    hS hR hE two four hlo hc hhi

public theorem cacheBuild74_safe {n Δ M len recBase : ℕ}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    {σ : Store (wordWidth 96 n)}
    (count : 2 * M ≤ n ^ 2 + 3 * n) (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1)
    (proper : ∀ i, start i < stop i ∧ stop i ≤ len) (positive : left < right)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (dir : Dir74 σ.memory n Δ) (recLow : cstackBase ≤ recBase)
    (recBelow : recBase + 4 * M ≤ regionBase n .build + seg n / 8)
    (recCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 152) =
      some (.word (BitVec.ofNat (wordWidth 96 n) recBase)))
    (countCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 153) =
      some (.word (BitVec.ofNat (wordWidth 96 n) M)))
    (lenCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 154) =
      some (.word (BitVec.ofNat (wordWidth 96 n) len)))
    (leftCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 132) = some (.real left))
    (radiusCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 133) = some (.real R))
    (rightCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 134) = some (.real right))
    (records : CacheRecordWords σ.memory start stop center recBase (List.finRange M))
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : left ∈ Adm L e)
    (hc : ∀ i, center i ∈ S) (hhi : right ∈ E) :
    MemSpec cacheBuild74 σ.memory (fun k m' ↦
      (∀ mutable : Set ℕ,
        Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
        RankArcPackedTreeMemory mutable m' (regionBase n .cache)
          (buildRankArcCacheList start stop center R left right
            (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
            (List.finRange M))) ∧
      Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) σ.memory m' ∧
        Same 160 256 σ.memory m' ∧
      k ≤ cacheBuild74Cost 300 start stop center R left right len (List.finRange M)) ∧
    GeneratesAt (Adm L (mergeDepth d e)) cacheBuild74 σ ∧
    GoodCache S E R (buildRankArcCacheList start stop center R left right
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) :=
  ⟨cacheBuild74_spec count lenPos lenFit proper positive full dir recLow recBelow recCell
      countCell lenCell leftCell radiusCell rightCell records,
    cacheBuild74_gen rfl count lenPos lenFit proper positive full dir recLow recBelow recCell
      countCell lenCell leftCell radiusCell rightCell records hS hR hE two four hlo hc hhi,
    buildRankArcCacheList_good start stop center left right _ _ (fun r _ ↦ hc r) hhi⟩

end Build

section Q5

variable {n : ℕ}

public theorem offset74_bounds {o : ℕ} (o25 : o < 25) :
    (-2 ≤ offsetI74 o ∧ offsetI74 o ≤ 2) ∧ (-2 ≤ offsetJ74 o ∧ offsetJ74 o ≤ 2) := by
  unfold offsetI74 offsetJ74
  omega

public theorem target74Cache_good (point : UDG.Spec.Input n) {P : Fin n → ℝ × ℝ}
    (hpt : P = fun v ↦ halfCoordinates (point v)) (xs : List ((ℕ × ℕ) × Fin n)) (D o : ℕ)
    (s : Fin n) :
    GoodCache (projClass point (offsetI74 o) (offsetJ74 o))
      (slabEnds point (offsetI74 o) (offsetJ74 o) s) (target74Radius o)
      (target74Cache P xs D o (P s)) := by
  subst hpt
  exact buildRankArcCacheList_good _ _ _ _ _ _ _
    (fun t _ ↦ target74Center_mem_projClass point xs o t) (Or.inr rfl)

public theorem target74_hS (point : UDG.Spec.Input n) {o : ℕ} (o25 : o < 25) :
    (∀ p ∈ projClass point (offsetI74 o) (offsetJ74 o),
      p.1 ∈ Adm (leaves point) 3 ∧ p.2 ∈ Adm (leaves point) 3) ∧
    target74Radius o ∈ Adm (leaves point) 3 ∧ (((0 : ℚ) : ℝ)) ∈ Adm (leaves point) 3 := by
  obtain ⟨hi, hj⟩ := offset74_bounds o25
  refine ⟨projClass_adm hi hj, radiusSq_adm hi hj, ?_⟩
  exact Adm.mono _ (Nat.zero_le 3) (rat_mem_leaves (by unfold constants15_8; norm_num))

set_option maxHeartbeats 1600000 in

public theorem query74ProjectBuild_safe (point : UDG.Spec.Input n)
    {σ : Store (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D src dst : ℕ}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) (o25 : o < 25)
    (st : Static74 σ.memory ctx L) (h12 : o ≠ 12)
    (nbr : L.groupNeighbour ctx.point (L.grpOf s) o = (g' : ℕ) + 1) (Dpos : 0 < D)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (srcLow : cstackBase ≤ src) (dstLow : cstackBase ≤ dst)
    (order : dst ≤ src ∨ src + 4 * (L.groupRecords74 g' row).length ≤ dst)
    (srcFit : src + 4 * (L.groupRecords74 g' row).length < 2 ^ wordWidth 96 n)
    (dstBelow : dst + 4 * (L.groupRecords74 g' row).length ≤ regionBase n .build + seg n / 8)
    (records : CacheRecordWords σ.memory
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStart74)
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStop74)
      (recCenter74 ctx.point) src (L.groupRecords74 g' row))
    (c152 : Holds σ.memory 152 dst) (c153 : Holds σ.memory 153 (L.groupRecords74 g' row).length)
    (c154 : Holds σ.memory 154 (target74Len (L.groupRecords74 g' row) D))
    (c155 : Holds σ.memory 155 src) (sCell : Holds σ.memory 160 s)
    (iCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : σ.memory (BitVec.ofNat (wordWidth 96 n) 162) =
      some (.real ((offsetJ74 o : ℤ) : ℝ))) :
    MemSpec (.seq query74Project cacheBuild74) σ.memory (fun k m' ↦
      (∀ mutable : Set ℕ,
        Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
        RankArcPackedTreeMemory mutable m' (regionBase n .cache)
          (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s))) ∧
      (∀ a, a < 2 ^ wordWidth 96 n → 160 ≤ a →
        (a < dst ∨ dst + 4 * (L.groupRecords74 g' row).length ≤ a) →
        (a < regionBase n .build + seg n / 8 ∨ segBase n 27 ≤ a) →
        m' (BitVec.ofNat _ a) = σ.memory (BitVec.ofNat _ a)) ∧
      Same 160 256 σ.memory m' ∧
      k ≤ 101 * (L.groupRecords74 g' row).length + 168 +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s)).1 (target74Slab o (ctx.point s)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length)) ∧
    GeneratesAt (Adm (leaves point) 19) (.seq query74Project cacheBuild74) σ ∧
    GoodCache (projClass point (offsetI74 o) (offsetJ74 o))
      (slabEnds point (offsetI74 o) (offsetJ74 o) s) (target74Radius o)
      (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s)) ∧
    (∀ p ∈ projClass point (offsetI74 o) (offsetJ74 o),
      p.1 ∈ Adm (leaves point) 3 ∧ p.2 ∈ Adm (leaves point) 3) ∧
    target74Radius o ∈ Adm (leaves point) 3 := by
  obtain ⟨hS3, hR3, -⟩ := target74_hS point o25
  refine ⟨query74ProjectBuild_spec st h12 nbr Dpos proper count srcLow dstLow order srcFit
      dstBelow records c152 c153 c154 c155 sCell iCell jCell, ?_,
    target74Cache_good point hpt _ D o s, hS3, hR3⟩

  set xs := L.groupRecords74 g' row with hxs
  obtain ⟨hi, hj⟩ := offset74_bounds o25
  obtain ⟨⟨gS, gR, gE, gtwo, gfour, glo⟩, -, ghi⟩ := geomPremises_uniform point hi hj s
  have fitW := segments_fit n
  have lowSeg := low_le_seg n
  have hB : regionBase n .build = 24 * seg n := rfl
  have hI : regionBase n .input = 1 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have cs : cstackBase = 256 := rfl
  have hs := s.isLt
  have dirs := st.dirs.dir
  have c225 : Holds σ.memory 225 (regionBase n .input) := dirs.2.2.2.2 .input
  have xC : σ.memory (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 1)) =
      some (.real (ctx.point s).1) := by
    have h0 := st.input.coords (2 * (s : ℕ)) (by omega)
    rw [inputCoord_two_mul] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 1 = regionBase n .input + 1 + 2 * (s : ℕ) by
      ring]
    exact h0
  have yC : σ.memory (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 2)) =
      some (.real (ctx.point s).2) := by
    have h0 := st.input.coords (2 * (s : ℕ) + 1) (by omega)
    rw [inputCoord_two_mul_add_one] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 2 =
      regionBase n .input + 1 + (2 * (s : ℕ) + 1) by ring]
    exact h0
  have domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩

  have lv : ∀ {x : ℝ}, x ∈ leaves point → x ∈ Adm (leaves point) 1 :=
    fun h ↦ Adm.mono _ (Nat.zero_le 1) h
  have hcR : ∀ a ∈ xs, (recCenter74 ctx.point a).1 ∈ Adm (leaves point) 1 ∧
      (recCenter74 ctx.point a).2 ∈ Adm (leaves point) 1 := by
    intro a _
    rw [hpt]
    exact half_adm a.2
  have hp : (ctx.point s).1 ∈ Adm (leaves point) 1 ∧ (ctx.point s).2 ∈ Adm (leaves point) 1 := by
    rw [hpt]
    exact half_adm s
  have hi1 : ((offsetI74 o : ℤ) : ℝ) ∈ Adm (leaves point) 1 :=
    lv (int_mem_leaves (by omega) (by omega))
  have hj1 : ((offsetJ74 o : ℤ) : ℝ) ∈ Adm (leaves point) 1 :=
    lv (int_mem_leaves (by omega) (by omega))
  have two1 : ((2 : ℚ) : ℝ) ∈ Adm (leaves point) 1 :=
    lv (rat_mem_leaves (by unfold constants15_8; norm_num))
  have half1 : ((1 / 2 : ℚ) : ℝ) ∈ Adm (leaves point) 1 :=
    lv (rat_mem_leaves (by unfold constants15_8; norm_num))
  have quarter1 : ((1 / 4 : ℚ) : ℝ) ∈ Adm (leaves point) 1 :=
    lv (rat_mem_leaves (by unfold constants15_8; norm_num))
  refine gseqG rfl ((query74Project_gen (p := ctx.point s) (i := offsetI74 o)
    (j := offsetJ74 o) (sv := s) rfl rfl (by omega) (by omega) (by omega) order srcFit
    (by omega) (by omega) (by omega) records c152 c153 c155 sCell c225 xC yC iCell jCell hcR
    hp.1 hp.2 hi1 hj1 two1 half1 quarter1).mono (Adm.mono _ (by norm_num)))
    (query74Project_spec (p := ctx.point s) (i := offsetI74 o)
    (j := offsetJ74 o) (sv := s) rfl (by omega) (by omega) (by omega) order srcFit
    (by omega) (by omega) (by omega) records c152 c153 c155 sCell c225 xC yC iCell jCell) ?_
  rintro m₁ k₁ ⟨recs₁, l1, r1, h1, keep1, same1, cost1⟩ σ₁ hm₁
  have rd (a : ℕ) (ha : 145 ≤ a) (fa : a < 2 ^ wordWidth 96 n) (wa : a < dst) :
      m₁ (BitVec.ofNat _ a) = σ.memory (BitVec.ofNat _ a) := keep1.read fa ha (Or.inl wa)
  have ld : low74Dir = 192 := rfl
  have sameDir : Same low74Dir cstackBase σ.memory m₁ := by
    intro a fa la ua
    exact rd a (by omega) fa (by omega)
  have dir₁ : Dir74 m₁ n ctx.Δ := Dir74.of_same dirs sameDir (by omega)
  have recsF := recs₁.finRange
  have proper' : ∀ t : Fin xs.length, target74Start xs D t < target74Stop xs D t ∧
      target74Stop xs D t ≤ target74Len xs D := fun t ↦
    ⟨denseCuts74_proper (List.getElem_mem t.isLt) (proper _ (List.getElem_mem t.isLt)).1,
      (denseCuts74_endpoint_le domain (List.getElem_mem t.isLt)).2⟩
  have full : ∀ t : Fin xs.length, ∀ a ∈ Icc (target74Slab o (ctx.point s)).1
      (target74Slab o (ctx.point s)).2,
      0 ≤ target74Radius o - (a - (target74Center ctx.point xs o t).1) ^ 2 :=
    fun t a ha ↦ st.valid.target74_full h12 nbr row t a ha
  have positive : (target74Slab o (ctx.point s)).1 < (target74Slab o (ctx.point s)).2 :=
    cellTransverseSlab_positive _ (offset74_distinct h12)
  have lenFit : target74Len xs D ≤ 2 * xs.length + 1 := denseCuts74_len_le domain
  have lenPos : 0 < target74Len xs D := denseCuts74_len_pos Dpos

  have hslab : target74Slab o (ctx.point s) = inputSlab point (offsetI74 o) (offsetJ74 o) s := by
    rw [hpt]; rfl
  have hcT : ∀ t, target74Center ctx.point xs o t ∈ projClass point (offsetI74 o) (offsetJ74 o) :=
    by rw [hpt]; exact target74Center_mem_projClass point xs o
  have hlo : (target74Slab o (ctx.point s)).1 ∈ Adm (leaves point) 8 := by rw [hslab]; exact glo
  have hhi : (target74Slab o (ctx.point s)).2 ∈ slabEnds point (offsetI74 o) (offsetJ74 o) s := by
    rw [hslab]; exact ghi
  exact cacheBuild74_gen (Δ := ctx.Δ) (recBase := dst) (d := 3) (e := 8) hm₁ count lenPos lenFit
    proper' positive full dir₁ dstLow dstBelow
    (by rw [rd 152 (by omega) (by omega) (by omega)]; exact c152)
    (by rw [rd 153 (by omega) (by omega) (by omega)]; exact c153)
    (by rw [rd 154 (by omega) (by omega) (by omega)]; exact c154)
    l1 r1 h1 recsF gS gR gE gtwo gfour hlo hcT hhi

end Q5

#print axioms target74Center_mem_projClass
#print axioms target74Cache_good
#print axioms target74_hS
#print axioms query74ProjectBuild_safe
#print axioms cacheBuild74_gen
#print axioms cacheBuild74_safe
#print axioms cacheUp74_canonical_gen
#print axioms cacheUp74_canonical_safe
#print axioms nodeDownOwn_gen
#print axioms cacheNodeDown74_gen
#print axioms cacheDown74_gen
#print axioms proj74Body_gen
#print axioms proj74Loop_gen
#print axioms proj74Slab_gen
#print axioms query74Project_gen

end UDG.Ram.BaseNPQ5Cache
