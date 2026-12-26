module

public import BeyondImp035NPCatalogueAudit
public import BeyondImp035SmallAudit
public import BeyondImp035FlagsAudit
public import BeyondImp033NPSafeAudit

set_option autoImplicit false

namespace BeyondImp035NPSmallSafe

open UDG.Ram BaselineAudit BeyondImp035Param BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags

@[expose] public def smCounters35 : Stmt := .seq (addConstCell 180 180 1) (subConstCell 176 176 1)

public theorem smBody35_eq_counters :
    smBody35 = .seq smTest35 (.seq (iteCell 187 skipStmt smPiece) smCounters35) := rfl

public theorem smCounters35_realFree : smCounters35.RealFree = true := rfl

public theorem smCounters35_gCheck :
    smCounters35.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by
  decide

public theorem smCounters35_safe {w : ℕ} {U : Catalogue w} {m : Mem w} :
    SafeAtG U smCounters35 m :=
  SafeAtG.of_realFree_check smCounters35_realFree smCounters35_gCheck

public theorem small74Setup_realFree : small74Setup.RealFree = true := rfl

public theorem skipStmt_realFree : skipStmt.RealFree = true := rfl

section Body

variable {n : ℕ} {point : UDG.Spec.Input n} {L : StaticData74 n}

private theorem ofNat_inj_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

public theorem smTest35_post {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv35 (main35Ctx point L) L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1)) :
    MemSpec smTest35 m fun k m1 ↦
      Holds m1 187 (if Small35 L (main35Ctx point L).Δ p then 1 else 0) ∧
      Static74 m1 (main35Ctx point L) L ∧
      Holds m1 180 p ∧ Holds m1 177 (segBase n 27) ∧
      Holds m1 178 (segBase n 27 + 9 * (n + 1)) ∧ Holds m1 179 (segBase n 27 + 8 * n + 9) ∧
      Holds m1 208 (smAcc35 (main35Ctx point L) L e0 (L.count - (i + 1))) ∧
      smAcc35 (main35Ctx point L) L e0 (L.count - (i + 1)) < 2 ^ wordWidth 96 n ∧
      FrameOn (smW n) m0 m1 ∧ k = 80 := by
  have h : Static74 m (main35Ctx point L) L := sm_static h0 I.frame fun x hx ↦ hx
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have cn := h.valid.count_le
  have ile := I.le
  have fit := segments_fit n
  have low := low_le_seg n
  have hacc := smAcc35_le (L := L) hc e0 (L.count - (i + 1))
  have hacc_lt : smAcc35 (main35Ctx point L) L e0 (L.count - (i + 1)) < 2 ^ wordWidth 96 n := by
    have : max e0 n < 2 ^ wordWidth 96 n := max_lt he (by omega)
    omega
  have c180m : Holds m 180 p := by
    rw [hp]
    exact I.c180
  refine MemSpec.mono (smTest35_spec h hΔ p I.c183 c180m) ?_
  rintro k m1 ⟨cell187, f1, hk⟩
  have F1 : FrameOn (smW n) m0 m1 := I.frame.trans (f1.mono fun x hx ↦ by unfold smW; omega)
  exact ⟨cell187, sm_static h0 F1 fun x hx ↦ hx, c180m.frameOn f1 (by omega) (by omega),
    I.c177.frameOn f1 (by omega) (by omega), I.c178.frameOn f1 (by omega) (by omega),
    I.c179.frameOn f1 (by omega) (by omega), I.c208.frameOn f1 (by omega) (by omega),
    hacc_lt, F1, hk⟩

public theorem smBranch35_safe {m1 : Mem (wordWidth 96 n)} {p : Fin L.count} {a : ℕ}
    (cell187 : Holds m1 187 (if Small35 L (main35Ctx point L).Δ p then 1 else 0))
    (h1 : Static74 m1 (main35Ctx point L) L) (c180 : Holds m1 180 p)
    (c177 : Holds m1 177 (segBase n 27)) (c178 : Holds m1 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m1 179 (segBase n 27 + 8 * n + 9)) (c208 : Holds m1 208 a)
    (fits : a < 2 ^ wordWidth 96 n) :
    SafeAtG (BaselineEntry35 point) (iteCell 187 skipStmt smPiece) m1 := by
  have fit := segments_fit n
  have low := low_le_seg n
  refine SafeAtG.iteCell (by omega) cell187 ?_ ?_
  · intro _
    exact SafeAtG.of_realFree_memSpec skipStmt_realFree (skipStmt_spec m1)
  · intro hnz
    have hs : Small35 L (main35Ctx point L).Δ p := by
      by_contra hs
      simp only [hs, ↓reduceIte] at hnz
      exact hnz rfl
    have e : SmEntryAt35 point m1 L p a :=
      smEntryAt35_of_hyps p h1 hs c180 c177 c178 c179 c208 fits
    exact SafeAtG.unit fun σ hσ ↦ .sm ⟨L, p, a, hσ ▸ e⟩

public theorem smBody35_safe {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv35 (main35Ctx point L) L m0 e0 (i + 1) m) :
    SafeAtG (BaselineEntry35 point) smBody35 m := by
  have cn := (sm_static h0 I.frame fun x hx ↦ hx).valid.count_le
  have ile := I.le
  obtain ⟨p, hp⟩ : ∃ p : Fin L.count, (p : ℕ) = L.count - (i + 1) :=
    ⟨⟨L.count - (i + 1), by omega⟩, rfl⟩
  rw [smBody35_eq_counters]

  refine SafeAtG.bind (smTest35_post h0 hΔ he I p hp) smTest35_safe ?_
  rintro k1 m1 ⟨cell187, h1, c180, c177, c178, c179, c208, fits, -, -⟩

  refine SafeAtG.seq (P := fun _ ↦ True)
    (smBranch35_safe cell187 h1 c180 c177 c178 c179 c208 fits)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ smCounters35_safe

end Body

section Loop

variable {n : ℕ} {point : UDG.Spec.Input n} {L : StaticData74 n}

public theorem smLoop35_safe {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv35 (main35Ctx point L) L m0 e0 i m) :
    SafeAtG (BaselineEntry35 point) (whileCell 176 smBody35) m := by
  have fit := segments_fit n
  have low := low_le_seg n

  have pred : ∀ (j : ℕ) (m' : Mem (wordWidth 96 n)) (v : BitVec (wordWidth 96 n)),
      SmInv35 (main35Ctx point L) L m0 e0 j m' →
      m' (BitVec.ofNat (wordWidth 96 n) 176) = some (.word v) → v ≠ 0 →
      ∃ j', j = j' + 1 := by
    intro j m' v J cell nz
    rcases j with _ | j'
    · have e := cell.symm.trans J.c176
      simp only [Option.some.injEq, Value.word.injEq] at e
      exact absurd (e.trans (by simp)) nz
    · exact ⟨j', rfl⟩
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ j, SmInv35 (main35Ctx point L) L m0 e0 j m')
    (by omega) (fun _ ⟨_, J⟩ ↦ ⟨_, J.c176⟩) ?_ ?_ ⟨i, I⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact (PostOn.of_memSpec (smStep35 h0 hΔ he j' m' J)).mono fun _ ⟨_, J', _⟩ ↦ ⟨j', J'⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact smBody35_safe h0 hΔ he J

public theorem small35_safe {m : Mem (wordWidth 96 n)} {e0 : ℕ}
    (h : Static74 m (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    SafeAtG (BaselineEntry35 point) small35 m := by
  unfold small35
  exact SafeAtG.bind (small74Setup_spec h c208)
    (SafeAtG.of_realFree_memSpec small74Setup_realFree (small74Setup_spec h c208))
    fun _ _ ⟨I1, _⟩ ↦ smLoop35_safe h hΔ he (smInv35_of_smInv I1)

public theorem small35_safe_spec {m : Mem (wordWidth 96 n)} {e0 : ℕ}
    (h : Static74 m (main35Ctx point L) L) (rdy : BfsReady74 (main35Ctx point L).point m)
    (hΔ : (main35Ctx point L).Δ ≤ n) (c208 : Holds m dir74Ans e0)
    (he : e0 < 2 ^ wordWidth 96 n) :
    SafeAtG (BaselineEntry35 point) small35 m ∧
      MemSpec small35 m fun c m' ↦
        Holds m' dir74Ans (max e0 (smallEccMax35 L (main35Ctx point L).graph
          (main35Ctx point L).Δ)) ∧
        Static74 m' (main35Ctx point L) L ∧ BfsReady74 (main35Ctx point L).point m' ∧
        FrameOn (smW n) m m' ∧
        c ≤ ∑ p : Fin L.count, (smStepCost35 (main35Ctx point L) L p + 4) + 115 :=
  ⟨small35_safe h hΔ c208 he, small35_spec h rdy hΔ c208 he⟩

end Loop

section Negative

variable {n : ℕ} {point : UDG.Spec.Input n} {L : StaticData74 n}

public theorem SmEntryAt35.small_of {m : Mem (wordWidth 96 n)} {p : Fin L.count} {a : ℕ}
    (e : SmEntryAt35 point m L p a) : Small35 L (p35Delta n) p :=
  e.small

public theorem not_smEntryAt35_of_not_small {m : Mem (wordWidth 96 n)} {p : Fin L.count}
    {a : ℕ} (hs : ¬ Small35 L (p35Delta n) p) : ¬ SmEntryAt35 point m L p a :=
  fun e ↦ hs e.small

public theorem smTest35_excludes_sm {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv35 (main35Ctx point L) L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1))
    (hs : ¬ Small35 L (main35Ctx point L).Δ p) :
    PostOn smTest35 m fun m1 ↦
      Holds m1 187 0 ∧ ∀ (p' : Fin L.count) (a : ℕ), ¬ SmEntryAt35 point m1 L p' a := by
  have cn := (sm_static h0 I.frame fun x hx ↦ hx).valid.count_le
  have fit := segments_fit n
  have low := low_le_seg n
  refine (PostOn.of_memSpec (smTest35_post h0 hΔ he I p hp)).mono ?_
  rintro m1 ⟨_, cell187, -, c180, -⟩
  simp only [hs, ↓reduceIte] at cell187
  refine ⟨cell187, fun p' a e ↦ ?_⟩
  have e180 := c180.symm.trans e.c180
  simp only [Option.some.injEq, Value.word.injEq] at e180
  have pp : (p : ℕ) = p' :=
    ofNat_inj_of_lt (by have := p.isLt; omega) (by have := p'.isLt; omega) e180
  obtain rfl : p = p' := Fin.ext pp
  exact hs e.small

public theorem baselineEntry35_sm_witness_ne {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main35Ctx point L) L) (hΔ : (main35Ctx point L).Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv35 (main35Ctx point L) L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1))
    (hs : ¬ Small35 L (main35Ctx point L).Δ p) :
    PostOn smTest35 m fun m1 ↦ ∀ σ : Store (wordWidth 96 n), σ.memory = m1 →
      BaselineEntry35 point smPiece σ →
      ∃ (L' : StaticData74 n) (p' : Fin L'.count) (a : ℕ),
        SmEntryAt35 point m1 L' p' a ∧ L' ≠ L := by
  refine (smTest35_excludes_sm h0 hΔ he I p hp hs).mono ?_
  rintro m1 ⟨-, no⟩ σ hσ hb
  obtain ⟨L', p', a, e⟩ := hb.sm_inv
  rw [hσ] at e
  refine ⟨L', p', a, e, ?_⟩
  rintro rfl
  exact no p' a e

end Negative

end BeyondImp035NPSmallSafe

#print axioms BeyondImp035NPSmallSafe.smBody35_eq_counters
#print axioms BeyondImp035NPSmallSafe.smCounters35_realFree
#print axioms BeyondImp035NPSmallSafe.smCounters35_gCheck
#print axioms BeyondImp035NPSmallSafe.smCounters35_safe
#print axioms BeyondImp035NPSmallSafe.small74Setup_realFree
#print axioms BeyondImp035NPSmallSafe.skipStmt_realFree
#print axioms BeyondImp035NPSmallSafe.smTest35_post
#print axioms BeyondImp035NPSmallSafe.smBranch35_safe
#print axioms BeyondImp035NPSmallSafe.smBody35_safe
#print axioms BeyondImp035NPSmallSafe.smLoop35_safe
#print axioms BeyondImp035NPSmallSafe.small35_safe
#print axioms BeyondImp035NPSmallSafe.small35_safe_spec
#print axioms BeyondImp035NPSmallSafe.SmEntryAt35.small_of
#print axioms BeyondImp035NPSmallSafe.not_smEntryAt35_of_not_small
#print axioms BeyondImp035NPSmallSafe.smTest35_excludes_sm
#print axioms BeyondImp035NPSmallSafe.baselineEntry35_sm_witness_ne
