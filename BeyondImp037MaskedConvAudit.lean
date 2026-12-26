module

public import BeyondImp037ConvRelocAudit
public import BeyondImp037NPSafeAudit
public import BeyondImp035ScAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037MaskedConv

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp035Partition BeyondImp035Conv31 BeyondImp035Conv BeyondImp035Sc BeyondImp037ConvMath
  BeyondImp037Level BeyondImp037Arena BeyondImp037Select BeyondImp037ConvEnd BeyondImp037ConvReloc
  BeyondImp037ConvCharge BeyondImp037Ledger
open BeyondImp037TreeBuild (tbS)
open BeyondImp037Decode (tRows)

section Layout

@[expose] public def mcU (n : ℕ) : ℕ := (n + 2) * (n + 2)

@[expose] public def mcP (n : ℕ) : ℕ := 32 * seg n

@[expose] public def mcQ (n : ℕ) : ℕ := mcP n + 2 * seg n

@[expose] public def mcAR (n : ℕ) : ℕ := mcP n + seg n

@[expose] public def mcRS (n : ℕ) : ℕ := mcP n + mcU n
@[expose] public def mcRT (n : ℕ) : ℕ := mcP n + 2 * mcU n
@[expose] public def mcS (n : ℕ) : ℕ := mcP n + 3 * mcU n
@[expose] public def mcDIR (n : ℕ) : ℕ := mcP n + 7 * mcU n
@[expose] public def mcET (n : ℕ) : ℕ := mcP n + 10 * mcU n
@[expose] public def mcEI (n : ℕ) : ℕ := mcP n + 11 * mcU n
@[expose] public def mcHS (n : ℕ) : ℕ := mcP n + 12 * mcU n
@[expose] public def mcHL (n : ℕ) : ℕ := mcP n + 13 * mcU n
@[expose] public def mcW0 (n : ℕ) : ℕ := mcP n + 14 * mcU n
@[expose] public def mcOB (n : ℕ) : ℕ := mcQ n + mcU n
@[expose] public def mcA (n : ℕ) : ℕ := mcQ n + 3 * mcU n
@[expose] public def mcB (n : ℕ) : ℕ := mcQ n + 5 * mcU n
@[expose] public def mcOut (n : ℕ) : ℕ := mcQ n + 7 * mcU n
@[expose] public def mcSout (n : ℕ) : ℕ := mcQ n + 10 * mcU n

@[expose] public def mcTB (n : ℕ) : ℕ := regionBase n .piece + 3 * n + 1

public theorem mc37_num (n : ℕ) :
    mcU n = (n + 2) ^ 2 ∧ n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) ∧ 2 ^ Nat.clog 2 (n + 2) ≤ 2 * n + 3 ∧
    0 < Nat.clog 2 (n + 2) ∧ Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) ∧
    2 ^ Nat.clog 2 (n + 2) + 1 ≤ mcU n ∧ n + 2 ≤ mcU n ∧ 4 ≤ mcU n ∧
    512 * mcU n ≤ seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n ∧
    Nat.clog 2 (n + 2) < wordWidth 96 n ∧
    2 ^ Nat.clog 2 (n + 2) < 2 ^ wordWidth 96 n ∧ wordWidth 6 n = 6 * Nat.clog 2 (n + 2) ∧
    mcP n = lay31Pos n ∧ mcP n = segBase n 32 ∧ mcQ n = segBase n 34 ∧
    mcAR n = segBase n 33 ∧ 2048 < 2 ^ wordWidth 96 n := by
  have eU : mcU n = (n + 2) ^ 2 := by unfold mcU; ring
  have hP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
  obtain ⟨l', hl'⟩ : ∃ l', Nat.clog 2 (n + 2) = l' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hp2 : 2 ^ l' < n + 2 := by rw [hl'] at hpred; simpa using hpred
  have hM : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * n + 3 := by rw [hl', pow_succ]; omega
  have hlt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
  have q := quadratic_le_seg n
  obtain ⟨-, -, -, -, -, -, -, ePos, e32, -, -, -, -, -, big, -⟩ := c31_lay n 0
  have sq : mcU n = n * n + 4 * n + 4 := by unfold mcU; ring
  have hw : wordWidth 96 n = 96 * Nat.clog 2 (n + 2) := by unfold wordWidth; rfl
  have hw6 : wordWidth 6 n = 6 * Nat.clog 2 (n + 2) := by unfold wordWidth; rfl
  have hHw : Nat.clog 2 (n + 2) < wordWidth 96 n := by rw [hw]; omega
  have hb := word_big n
  have hb2 : 2048 < 2 ^ wordWidth 96 n := by
    have := regionBase_lt n .input
    have e : regionBase n .input = 1 * seg n := by simp [regionBase, segBase, Region74.index]
    nlinarith
  refine ⟨eU, hP, hM, hpos, hlt, by omega, by omega, by omega, by rw [eU]; omega, by omega, hHw,
    Nat.pow_lt_pow_right (by norm_num) hHw, hw6, by unfold mcP; omega, by unfold mcP; rfl,
    by unfold mcQ mcP segBase; ring, by unfold mcAR mcP segBase; ring, hb2⟩

public theorem tbS_le_15U (n : ℕ) : tbS (mcU n) (2 ^ Nat.clog 2 (n + 2)) ≤ 15 * mcU n := by
  obtain ⟨-, -, hM, -, -, -, -, -, -⟩ := mc37_num n
  have sq : mcU n = n * n + 4 * n + 4 := by unfold mcU; ring
  unfold tbS
  omega

public theorem arena37_lt {n N : ℕ} {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (hNn : N ≤ n) :
    2 * arenaSz R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) < 10 * mcU n := by
  obtain ⟨-, -, hM, -, hlt, -⟩ := mc37_num n
  have ha := arenaSz_lt hR hN (Nat.clog 2 (n + 2))
  have e2 : 2 ^ (Nat.clog 2 (n + 2) + 1) = 2 * 2 ^ Nat.clog 2 (n + 2) := by rw [pow_succ]; ring
  rw [e2] at ha
  have m1 : 2 * 2 ^ Nat.clog 2 (n + 2) * (N + 1) ≤ (4 * n + 6) * (n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have sq : mcU n = n * n + 4 * n + 4 := by unfold mcU; ring
  have e3 : (4 * n + 6) * (n + 1) = 4 * (n * n) + 10 * n + 6 := by ring
  omega

public theorem convLayout37_real {n mr N : ℕ} {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ}
    (hmr : mr ≤ n) (hNn : N ≤ n) (hR : ∀ i, CanonicalRuns (R i))
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (hLs : 2 * Ls R mr + 2 ≤ mcU n)
    (hptr : ∀ t, t < mr → 469 ≤ ptr t ∧ ptr t + 3 * (R t).length ≤ cwTb n) :
    ConvLay37 (w := wordWidth 96 n) 256 (sd37 n) (mcHS n) (mcHL n) (mcET n) (mcEI n) 469
      (segBase n 32) (mcDIR n) (mcW0 n) (mcAR n) (mcU n) mr (2 ^ Nat.clog 2 (n + 2))
      (Nat.clog 2 (n + 2)) (mcRS n) N (mcTB n) (lay31Pos n) n (mcRS n) (mcRT n) (mcS n) (mcQ n)
      (mcOB n) (mcU n) (mcA n) (mcB n) (mcOut n) (mcSout n) R ptr ∧
    2 * arenaSz R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) < 10 * mcU n ∧
    mcSout n + mr + 1 + 3 * mcU n ≤ segBase n 35 := by
  obtain ⟨-, hP, hM, hpos, hlt, hMU, hnU, h4U, hseg, big, -, -, -, ePos, e32, eQ, eAR, -⟩ :=
    mc37_num n
  have har := arena37_lt hR hN hNn
  obtain ⟨-, -, -, -, -, -, -, -, l32, -, -, -, -, -, -, -⟩ := c31_lay n 0
  obtain ⟨eSD, -, -, -, sdTop, -⟩ := sd37_facts n
  have lP : regionBase n .piece = 11 * seg n := (c31_lay n 0).1
  have eTb : cwTb n = 31 * seg n + 73 * (2 * n + 1) := (c31_lay n 0).2.2.2.2.2.2.1
  have e35 : segBase n 35 = 35 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have e34 : segBase n 34 = 34 * seg n := rfl
  have hS : tbS (mcU n) (2 ^ Nat.clog 2 (n + 2)) =
      11 * mcU n + 2 * 2 ^ Nat.clog 2 (n + 2) + 6 := rfl
  have dP : mcP n = 32 * seg n := rfl
  unfold mcRS mcRT mcS mcDIR mcET mcEI mcHS mcHL mcW0 mcOB mcA mcB mcOut mcSout mcTB
  refine ⟨⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, Or.inl (by omega), fun t ht ↦ ?_⟩, by omega, by omega, by omega, by omega,
    by rw [hS]; omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩, har, by omega⟩
  obtain ⟨a1, a2⟩ := hptr t ht
  exact ⟨a1, by omega⟩

end Layout

section Setup

variable {w : ℕ}

private theorem hold_tr {W : ℕ → Prop} {m m' : Mem w} {a v : ℕ} (F : FrameOn W m m')
    (h : Holds m a v) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a v :=
  (F.read fa wa).trans h

@[expose] public def mcSetA : Stmt :=
  .seq (storeConstCell 32 443) (.seq (mulCells 444 443 195) (.seq (addConstCell 445 193 2)
  (.seq (mulCells 446 445 445) (.seq (bumpCell 447 444 195 2) (.seq (storeConstCell 1 449)
  (.seq (wordOpCells .shiftLeft 452 449 194) (.seq (storeConstCell 31 453)
  (.seq (mulCells 454 453 195) (.seq (storeConstCell 73 455) (.seq (bumpCell 456 449 193 2)
  (.seq (mulCells 457 455 456) (.seq (bumpCell 463 454 457 1) (.seq (bumpCell 458 447 446 10)
  (.seq (bumpCell 459 444 446 14) (.seq (bumpCell 460 459 446 11) (.seq (bumpCell 461 460 452 2)
  (.seq (addConstCell 462 461 6) (.seq (bumpCell 464 235 193 3) (.seq (addConstCell 465 464 1)
  (.seq (storeConstCell 6 450) (mulCells 466 450 194)))))))))))))))))))))

public theorem mcSetA_spec {m : Mem w} {n H s B : ℕ} (hw : 2048 < 2 ^ w) (hH : H < w)
    (hM : 2 ^ H < 2 ^ w) (c193 : Holds m 193 n) (c194 : Holds m 194 H) (c195 : Holds m 195 s)
    (c235 : Holds m 235 B) :
    MemSpec mcSetA m fun k m' ↦
      Holds m' 444 (32 * s) ∧ Holds m' 446 ((n + 2) * (n + 2)) ∧
      Holds m' 447 (32 * s + 2 * s) ∧ Holds m' 452 (2 ^ H) ∧
      Holds m' 458 (32 * s + 2 * s + 10 * ((n + 2) * (n + 2))) ∧
      Holds m' 459 (32 * s + 14 * ((n + 2) * (n + 2))) ∧
      Holds m' 462 (32 * s + 14 * ((n + 2) * (n + 2)) + 11 * ((n + 2) * (n + 2)) + 2 * 2 ^ H + 6) ∧
      Holds m' 463 (31 * s + 73 * (1 + 2 * n)) ∧ Holds m' 465 (B + 3 * n + 1) ∧
      Holds m' 466 (6 * H) ∧
      FrameOn (fun a ↦ 443 ≤ a ∧ a < 469) m m' ∧ k ≤ 300 := by
  unfold Holds at c193 c194 c195 c235
  unfold mcSetA
  mstep storeConstCell_spec (k := 32) (dst := 443)
  mstep mulCells_spec (dst := 444) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 445) (k := 2) (by cell_read)
  mstep mulCells_spec (dst := 446) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 447) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 1) (dst := 449)
  mstep wordOpCells_spec (dst := 452) (by cell_read) (by cell_read)
    (eval_shiftLeft_one hH hM (by omega))
  mstep storeConstCell_spec (k := 31) (dst := 453)
  mstep mulCells_spec (dst := 454) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 73) (dst := 455)
  mstep bumpCell_spec (mult := 2) (dst := 456) (by cell_read) (by cell_read)
  mstep mulCells_spec (dst := 457) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 463) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 10) (dst := 458) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 14) (dst := 459) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 11) (dst := 460) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 461) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 462) (k := 6) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 464) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 465) (k := 1) (by cell_read)
  mstep storeConstCell_spec (k := 6) (dst := 450)
  mlast mulCells_spec (dst := 466) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def mcSetB : Stmt :=
  .seq (copyWordCell 463 257) (.seq (bumpCell 258 444 446 12) (.seq (bumpCell 259 444 446 13)
  (.seq (bumpCell 261 444 446 10) (.seq (bumpCell 262 444 446 11) (.seq (copyWordCell 194 332)
  (.seq (copyWordCell 459 338) (.seq (copyWordCell 446 339) (.seq (copyWordCell 452 340)
  (.seq (copyWordCell 446 341) (.seq (copyWordCell 466 342) (.seq (bumpCell 343 444 446 7)
  (.seq (copyWordCell 462 354) (bumpCell 355 444 195 1)))))))))))))

public theorem mcSetB_spec {m : Mem w} {P U M W0 T SD Rd H s : ℕ} (hw : 2048 < 2 ^ w)
    (c444 : Holds m 444 P) (c446 : Holds m 446 U) (c452 : Holds m 452 M)
    (c459 : Holds m 459 W0) (c462 : Holds m 462 T) (c463 : Holds m 463 SD)
    (c466 : Holds m 466 Rd) (c194 : Holds m 194 H) (c195 : Holds m 195 s) :
    MemSpec mcSetB m fun k m' ↦
      Holds m' 257 SD ∧ Holds m' 258 (P + 12 * U) ∧ Holds m' 259 (P + 13 * U) ∧
      Holds m' 261 (P + 10 * U) ∧ Holds m' 262 (P + 11 * U) ∧ Holds m' 332 H ∧
      Holds m' 338 W0 ∧ Holds m' 339 U ∧ Holds m' 340 M ∧ Holds m' 341 U ∧ Holds m' 342 Rd ∧
      Holds m' 343 (P + 7 * U) ∧ Holds m' 354 T ∧ Holds m' 355 (P + s) ∧
      FrameOn (fun a ↦ (257 ≤ a ∧ a < 263) ∨ (332 ≤ a ∧ a < 356)) m m' ∧ k ≤ 200 := by
  unfold Holds at c444 c446 c452 c459 c462 c463 c466 c194 c195
  unfold mcSetB
  mstep copyWordCell_spec (dst := 257) (by cell_read)
  mstep bumpCell_spec (mult := 12) (dst := 258) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 13) (dst := 259) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 10) (dst := 261) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 11) (dst := 262) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 332) (by cell_read)
  mstep copyWordCell_spec (dst := 338) (by cell_read)
  mstep copyWordCell_spec (dst := 339) (by cell_read)
  mstep copyWordCell_spec (dst := 340) (by cell_read)
  mstep copyWordCell_spec (dst := 341) (by cell_read)
  mstep copyWordCell_spec (dst := 342) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 343) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 354) (by cell_read)
  mlast bumpCell_spec (mult := 1) (dst := 355) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def mcSetC : Stmt :=
  .seq (copyWordCell 175 356) (.seq (bumpCell 362 444 446 1) (.seq (copyWordCell 465 367)
  (.seq (copyWordCell 444 368) (.seq (bumpCell 369 444 446 2) (.seq (bumpCell 374 444 446 7)
  (.seq (copyWordCell 447 375) (.seq (bumpCell 376 447 446 1) (.seq (storeConstCell 0 377)
  (.seq (storeConstCell 0 378) (.seq (storeConstCell 0 395) (.seq (addConstCell 396 175 1)
  (.seq (bumpCell 397 444 446 2) (.seq (bumpCell 398 444 446 3) (copyWordCell 194 399))))))))))))))

public theorem mcSetC_spec {m : Mem w} {N P U Q TB H : ℕ} (hw : 2048 < 2 ^ w)
    (c175 : Holds m 175 N) (c444 : Holds m 444 P) (c446 : Holds m 446 U) (c447 : Holds m 447 Q)
    (c465 : Holds m 465 TB) (c194 : Holds m 194 H) :
    MemSpec mcSetC m fun k m' ↦
      Holds m' 356 N ∧ Holds m' 362 (P + U) ∧ Holds m' 367 TB ∧ Holds m' 368 P ∧
      Holds m' 369 (P + 2 * U) ∧ Holds m' 374 (P + 7 * U) ∧ Holds m' 375 Q ∧
      Holds m' 376 (Q + U) ∧ Holds m' 377 0 ∧ Holds m' 378 0 ∧ Holds m' 395 0 ∧
      Holds m' 396 (N + 1) ∧ Holds m' 397 (P + 2 * U) ∧ Holds m' 398 (P + 3 * U) ∧
      Holds m' 399 H ∧ FrameOn (fun a ↦ 356 ≤ a ∧ a < 400) m m' ∧ k ≤ 200 := by
  unfold Holds at c175 c444 c446 c447 c465 c194
  unfold mcSetC
  mstep copyWordCell_spec (dst := 356) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 362) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 367) (by cell_read)
  mstep copyWordCell_spec (dst := 368) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 369) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 374) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 375) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 376) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 377)
  mstep storeConstCell_spec (k := 0) (dst := 378)
  mstep storeConstCell_spec (k := 0) (dst := 395)
  mstep addConstCell_spec (dst := 396) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 397) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 398) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (dst := 399) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def mcSetD : Stmt :=
  .seq (storeConstCell 0 405) (.seq (copyWordCell 447 406) (.seq (copyWordCell 447 407)
  (.seq (copyWordCell 466 408) (.seq (bumpCell 409 447 446 3) (.seq (bumpCell 410 447 446 5)
  (.seq (bumpCell 411 447 446 7) (.seq (bumpCell 419 447 446 7) (.seq (bumpCell 420 447 446 1)
  (.seq (bumpCell 421 458 256 1) (.seq (addConstCell 421 421 1) (.seq (addConstCell 427 256 1)
  (.seq (storeConstCell 0 428) (.seq (storeConstCell 0 429) (.seq (copyWordCell 458 432)
  (.seq (storeConstCell 2 433) (.seq (copyWordCell 256 437) (copyWordCell 458 438)))))))))))))))))

public theorem mcSetD_spec {m : Mem w} {mr Q U So Rd : ℕ} (hw : 2048 < 2 ^ w)
    (c256 : Holds m 256 mr) (c446 : Holds m 446 U) (c447 : Holds m 447 Q)
    (c458 : Holds m 458 So) (c466 : Holds m 466 Rd) :
    MemSpec mcSetD m fun k m' ↦
      Holds m' 405 0 ∧ Holds m' 406 Q ∧ Holds m' 407 Q ∧ Holds m' 408 Rd ∧
      Holds m' 409 (Q + 3 * U) ∧ Holds m' 410 (Q + 5 * U) ∧ Holds m' 411 (Q + 7 * U) ∧
      Holds m' 419 (Q + 7 * U) ∧ Holds m' 420 (Q + U) ∧ Holds m' 421 (So + mr + 1) ∧
      Holds m' 427 (mr + 1) ∧ Holds m' 428 0 ∧ Holds m' 429 0 ∧ Holds m' 432 So ∧
      Holds m' 433 2 ∧ Holds m' 437 mr ∧ Holds m' 438 So ∧
      FrameOn (fun a ↦ 405 ≤ a ∧ a < 439) m m' ∧ k ≤ 250 := by
  unfold Holds at c256 c446 c447 c458 c466
  unfold mcSetD
  mstep storeConstCell_spec (k := 0) (dst := 405)
  mstep copyWordCell_spec (dst := 406) (by cell_read)
  mstep copyWordCell_spec (dst := 407) (by cell_read)
  mstep copyWordCell_spec (dst := 408) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 409) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 5) (dst := 410) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 411) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 419) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 420) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 421) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 421) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 427) (k := 1) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 428)
  mstep storeConstCell_spec (k := 0) (dst := 429)
  mstep copyWordCell_spec (dst := 432) (by cell_read)
  mstep storeConstCell_spec (k := 2) (dst := 433)
  mstep copyWordCell_spec (dst := 437) (by cell_read)
  mlast copyWordCell_spec (dst := 438) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by vr_frame, by omega⟩

end Setup

section SetupAll

@[expose] public def setupConv37 : Stmt := .seq mcSetA (.seq mcSetB (.seq mcSetC mcSetD))

@[expose] public def setupW37 (a : ℕ) : Prop := (257 ≤ a ∧ a < 263) ∨ (332 ≤ a ∧ a < 469)

set_option maxHeartbeats 400000 in

public theorem setupConv37_spec {n N mr : ℕ} {m : Mem (wordWidth 96 n)}
    (c175 : Holds m 175 N) (c193 : Holds m 193 n) (c194 : Holds m 194 (Nat.clog 2 (n + 2)))
    (c195 : Holds m 195 (seg n)) (c235 : Holds m 235 (regionBase n .piece))
    (c256 : Holds m 256 mr) :
    MemSpec setupConv37 m fun k m' ↦
      ConvCtl37 m' 256 (sd37 n) (mcHS n) (mcHL n) (mcET n) (mcEI n) (mcDIR n) (mcW0 n) (mcAR n)
        (mcU n) mr (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) (mcU n) (wordWidth 6 n) N
        (mcRS n) (mcRT n) (mcTB n) (lay31Pos n) (mcS n) (mcQ n) (mcOB n) (mcA n) (mcB n)
        (mcOut n) (mcSout n) ∧
      Holds m' 437 mr ∧ Holds m' 438 (mcSout n) ∧ FrameOn setupW37 m m' ∧ k ≤ 950 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHw, hMw, hw6, ePos, -, -, -, hb⟩ := mc37_num n
  have eSD : 31 * seg n + 73 * (1 + 2 * n) = sd37 n := by rw [(sd37_facts n).2.1]; ring
  have eT : mcW0 n + tbS (mcU n) (2 ^ Nat.clog 2 (n + 2)) = 32 * seg n + 14 * ((n + 2) * (n + 2)) +
      11 * ((n + 2) * (n + 2)) + 2 * 2 ^ Nat.clog 2 (n + 2) + 6 := by
    unfold mcW0 mcP mcU tbS; ring
  unfold setupConv37
  refine MemSpec.bind (mcSetA_spec hb hHw hMw c193 c194 c195 c235) ?_
  rintro k₁ m₁ ⟨a444, a446, a447, a452, a458, a459, a462, a463, a465, a466, F₁, hk₁⟩
  have t1 : ∀ {a v : ℕ}, Holds m a v → a < 443 → Holds m₁ a v := fun h ha ↦
    hold_tr F₁ h (by omega) (by omega)
  refine MemSpec.bind (mcSetB_spec hb a444 a446 a452 a459 a462 a463 a466 (t1 c194 (by omega))
    (t1 c195 (by omega))) ?_
  rintro k₂ m₂ ⟨b257, b258, b259, b261, b262, b332, b338, b339, b340, b341, b342, b343, b354, b355,
    F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → (a < 257 ∨ (263 ≤ a ∧ a < 332) ∨ 356 ≤ a) → a < 2048 →
      Holds m₂ a v := fun h h1 h2 ↦ hold_tr F₂ h (by omega) (by omega)
  refine MemSpec.bind (mcSetC_spec hb (t2 (t1 c175 (by omega)) (by omega) (by omega))
    (t2 a444 (by omega) (by omega)) (t2 a446 (by omega) (by omega))
    (t2 a447 (by omega) (by omega)) (t2 a465 (by omega) (by omega))
    (t2 (t1 c194 (by omega)) (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨c356, c362, c367, c368, c369, c374, c375, c376, c377, c378, c395, c396, c397, c398,
    c399, F₃, hk₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → (a < 356 ∨ 400 ≤ a) → a < 2048 → Holds m₃ a v :=
    fun h h1 h2 ↦ hold_tr F₃ h (by omega) (by omega)
  have t12 : ∀ {a v : ℕ}, Holds m₁ a v → 443 ≤ a → a < 469 → Holds m₃ a v := fun h h1 h2 ↦
    t3 (t2 h (by omega) (by omega)) (by omega) (by omega)
  refine MemSpec.mono (mcSetD_spec hb
    (t3 (t2 (t1 c256 (by omega)) (by omega) (by omega)) (by omega) (by omega))
    (t12 a446 (by omega) (by omega)) (t12 a447 (by omega) (by omega))
    (t12 a458 (by omega) (by omega)) (t12 a466 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨d405, d406, d407, d408, d409, d410, d411, d419, d420, d421, d427, d428, d429, d432,
    d433, d437, d438, F₄, hk₄⟩
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → (a < 405 ∨ 439 ≤ a) → a < 2048 → Holds m₄ a v :=
    fun h h1 h2 ↦ hold_tr F₄ h (by omega) (by omega)
  have tB : ∀ {a v : ℕ}, Holds m₂ a v → a < 356 → Holds m₄ a v := fun h h1 ↦
    t4 (t3 h (by omega) (by omega)) (by omega) (by omega)
  have tC : ∀ {a v : ℕ}, Holds m₃ a v → a < 400 → Holds m₄ a v := fun h h1 ↦
    t4 h (by omega) (by omega)
  refine ⟨⟨⟨tB (t2 (t1 c256 (by omega)) (by omega) (by omega)) (by omega),
      tB (by rw [← eSD]; exact b257) (by omega), tB b258 (by omega), tB b259 (by omega),
      tB b261 (by omega), tB b262 (by omega), tB b332 (by omega), tB b338 (by omega),
      tB b339 (by omega), tB b340 (by omega), tB b341 (by omega),
      tB (by rw [hw6]; exact b342) (by omega), tB b343 (by omega),
      tB (by rw [eT]; exact b354) (by omega), tB b355 (by omega)⟩,
    ⟨tC c356 (by omega), tC c362 (by omega), tC c367 (by omega),
      tC (by rw [← ePos]; exact c368) (by omega), tC c369 (by omega)⟩,
    ⟨tC c374 (by omega), tC c375 (by omega), tC c376 (by omega), tC c377 (by omega),
      tC c378 (by omega), tC c395 (by omega), tC c396 (by omega), tC c397 (by omega),
      tC c398 (by omega), tC c399 (by omega)⟩,
    ⟨d405, d406, d407, by rw [hw6]; exact d408, d409, d410, d411, d419, d420, d421, d427, d428,
      d429, d432, d433⟩⟩, d437, d438, ?_, by omega⟩
  exact (F₁.mono fun i h ↦ by unfold setupW37; omega).trans
    ((F₂.mono fun i h ↦ by unfold setupW37; omega).trans
    ((F₃.mono fun i h ↦ by unfold setupW37; omega).trans
    (F₄.mono fun i h ↦ by unfold setupW37; omega)))

end SetupAll

section Frames

variable {n : ℕ}

@[expose] public def mcMidW (n : ℕ) (dst : Fin 10) (a : ℕ) : Prop :=
  a < 128 ∨ (256 ≤ a ∧ a < 469) ∨ (regionBase n .leg ≤ a ∧ a < regionBase n .leg + n) ∨
    (cwTb n ≤ a ∧ a < segBase n 32) ∨ (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n) ∨
    (segBase n 32 + n ≤ a ∧ a < segBase n 37)

public theorem mcMidW_sub (dst : Fin 10) {a : ℕ} (h : mcMidW n dst a) : conv31Writes n dst a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  unfold mcMidW at h
  unfold conv31Writes cstackBase
  omega

public theorem c31SelW_mid (dst : Fin 10) {a : ℕ} (h : c31SelW n a) : mcMidW n dst a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  unfold c31SelW cstackBase at h
  unfold mcMidW
  omega

public theorem setupW37_mid (dst : Fin 10) {a : ℕ} (h : setupW37 a) : mcMidW n dst a := by
  unfold setupW37 at h; unfold mcMidW; omega

public theorem c31ScW_mid (dst : Fin 10) {a : ℕ} (h : c31ScW n dst a) : mcMidW n dst a := by
  unfold c31ScW at h; unfold mcMidW; omega

public theorem relocW37_mid (dst : Fin 10) {cells a : ℕ} (hc : cells ≤ seg n)
    (h : relocW37 439 (slotBase74 n dst) cells a) : mcMidW n dst a := by
  unfold relocW37 at h; unfold mcMidW; omega

public theorem convW37_mid (dst : Fin 10) {mr N : ℕ} {R : ℕ → List (ℕ × ℕ)} (hmr : mr ≤ n)
    (hN : N ≤ n) (har : 2 * arenaSz R (Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) < 10 * mcU n)
    {x : ℕ} (h : ConvW37 256 (mcDIR n) (mcAR n) (Nat.clog 2 (n + 2)) (mcRS n) N (mcRT n) (mcS n)
      (mcQ n) (mcOB n) (mcU n) (mcA n) (mcOut n) (mcSout n) mr R x) : mcMidW n dst x := by
  obtain ⟨-, -, -, -, hlt, hMU, hnU, h4U, hseg, -⟩ := mc37_num n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  unfold ConvW37 at h
  simp only [mcDIR, mcAR, mcRS, mcRT, mcS, mcOB, mcA, mcOut, mcSout, mcQ, mcP] at h
  unfold mcMidW
  omega

public theorem mid_keep (dst : Fin 10) {a : ℕ}
    (h : (128 ≤ a ∧ a < 256) ∨ (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n) ∨
      (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) : ¬ mcMidW n dst a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  have sl := low_le_seg n
  unfold mcMidW
  omega

public theorem gmW_sub (dst : Fin 10) {a : ℕ}
    (h : c31PrepW n a ∨ (360 ≤ a ∧ a < 366) ∨ (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) :
    conv31Writes n dst a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  unfold c31PrepW at h
  unfold conv31Writes cstackBase
  omega

public theorem conv31Writes_static (dst : Fin 10) {i : ℕ} (h : conv31Writes n dst i) :
    i < 176 ∨ (256 ≤ i ∧ i < regionBase n .input) ∨ regionBase n .bfsWork ≤ i := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, l27, lV, lB, lI, big, room⟩ :=
    c31_lay n dst
  have q := low_le_seg n
  unfold conv31Writes cstackBase segBase at h
  omega

public theorem invPos_frame {w P np z N : ℕ} {ids : ℕ → ℕ} {W : ℕ → Prop} {m m' : Mem w}
    (h : InvPosWords P np z N ids m) (F : FrameOn W m m')
    (off : ∀ i, P ≤ i → i < P + np → ¬ W i) (fit : P + np ≤ 2 ^ w) :
    InvPosWords P np z N ids m' := fun q hq ↦
  (F _ (by omega) (off _ (by omega) (by omega))).trans (h q hq)

public theorem select37Out_setup {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {rowIn : Fin n → List (ℕ × ℕ)} {Ssrc N : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : Select37Out L p I rowIn Ssrc N m) (F : FrameOn setupW37 m m') :
    Select37Out L p I rowIn Ssrc N m' := by
  obtain ⟨c31, rows, c256, c264, c265, c270, c271⟩ := h
  have hM : (cs33 L I).length ≤ n := by simpa using (cs33_nodup L I).length_le_card
  obtain ⟨-, lL, -, -, -, -, lTb, -, -, -, -, -, -, -, big, room⟩ := c31_lay n 0
  obtain ⟨-, eSD, -, -, sdTop, sdW⟩ := sd37_facts n
  have hb := word_big n
  have sl := low_le_seg n
  have tr : ∀ {a v : ℕ}, Holds m a v → ¬ setupW37 a → a < 2 ^ wordWidth 96 n → Holds m' a v :=
    fun h wa fa ↦ holds_frame F h fa wa
  have e32 : segBase n 32 = 32 * seg n := rfl
  refine ⟨tr c31 (by unfold setupW37; omega) (by omega), fun t ht ↦ ?_,
    tr c256 (by unfold setupW37; omega) (by omega), tr c264 (by unfold setupW37; omega) (by omega),
    tr c265 (by unfold setupW37; omega) (by omega), tr c270 (by unfold setupW37; omega) (by omega),
    tr c271 (by unfold setupW37; omega) (by omega)⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rows t ht
  refine ⟨tr r1 (by unfold setupW37; omega) (by omega), tr r2 (by unfold setupW37; omega)
    (by omega), tr r3 (by unfold setupW37; omega) (by omega),
    cw_rpw_frame F r4 (fun i a b ↦ by unfold setupW37; omega) (by omega), r5, r6, r7⟩

public theorem selPtr37_bounds {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {rowIn : Fin n → List (ℕ × ℕ)} {Ssrc N : ℕ} {m : Mem (wordWidth 96 n)}
    (h : Select37Out L p I rowIn Ssrc N m) :
    ∀ t, t < (cs33 L I).length → 469 ≤ selPtr37 L p rowIn Ssrc I t ∧
      selPtr37 L p rowIn Ssrc I t + 3 * (selRows (cs33 L I) rowIn t).length ≤ cwTb n := by
  intro t ht
  obtain ⟨-, rows, -⟩ := h
  obtain ⟨-, -, -, -, r5, -, r7⟩ := rows t ht
  unfold selPtr37
  rw [List.getElem?_eq_getElem ht, selRows_of_lt _ _ ht]
  exact ⟨r5, r7⟩

end Frames

section Program

variable {n : ℕ}

@[expose] public def maskedConv37 : Stmt :=
  .seq groundMap37 (.seq select37 (.seq setupConv37 (.seq (conv37Core 256)
    (.seq (relocateRows37 439 437 438 188) (.seq c33Sc groundMap37Clear)))))

@[expose] public def MaskedConvSpec37 (Sel : SelRep33) (prog : Stmt) (cg c : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (so ta : Fin n ≃ Fin n) (kSo kTa : ℕ) (I : Finset (Fin n))
    (p : Fin L.count) (src : Region74) (dst : Fin 10) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    fi < 73 → kSo ≤ 72 → kTa ≤ 72 → I ⊆ L.piece p →
    p ∈ selected35 ctx L → Static74 m ctx L → Dir31Extra m n →
    (∀ r : Fin n, Holds m (lay31OrdSlot n kSo + r) (so.symm r)) →
    (∀ r : Fin n, Holds m (lay31OrdSlot n kTa + r) (ta.symm r)) →
    CleanWords (lay31Pos n) n n m →
    ConvSource74 j src dst → regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) →
    (∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' → Sel n ctx L p I m') →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcOrd kSo → Holds m ctl31ConvDstOrd kTa →
    Holds m ctl31ConvSrcRow Ssrc → Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    Holds m ctl31ConvFamily fi →
    MemSpec prog m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p out) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧
        ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ I, LocalRuns ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v)) ∧
      (∀ v ∈ L.piece p, v ∉ I → out v = []) ∧
      PieceScratch74 ctx L p ta m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      CleanWords (lay31Pos n) n n m' ∧ FrameOn (conv31Writes n dst) m m' ∧
      k ≤ conv37Charge cg c ctx L j p f I so ta

public theorem conv31Writes_dir (dst : Fin 10) {a : ℕ} (h1 : 176 ≤ a) (h2 : a < 256) :
    ¬ conv31Writes n dst a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  have sl := low_le_seg n
  unfold conv31Writes cstackBase
  omega

public theorem pieceScratch_frame {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {ta : Fin n ≃ Fin n} {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (ps : PieceScratch74 ctx L p ta m) (F : FrameOn W m m')
    (off : ∀ a, regionBase n .piece ≤ a → a < regionBase n .piece + seg n → ¬ W a) :
    PieceScratch74 ctx L p ta m' := by
  obtain ⟨lP, -, -, -, -, -, -, -, -, -, -, -, -, -, big, room⟩ := c31_lay n 0
  have pf : pieceMem74 n = regionBase n .piece := rfl
  have pr : pieceRankB74 n = regionBase n .piece + 4 * n + 2 := rfl
  obtain ⟨ps1, ps2⟩ := ps
  exact ⟨holdsFin_frame F ps1 (by omega) fun i h1 h2 ↦ off i (by omega) (by omega),
    holdsFin_frame F ps2 (by omega) fun i h1 h2 ↦ off i (by omega) (by omega)⟩

set_option maxHeartbeats 400000 in

public theorem mc37_front {ctx : Section74Context n} {L : StaticData74 n} {j : Fin ctx.rounds}
    {so ta : Fin n ≃ Fin n} {kSo kTa : ℕ} {I : Finset (Fin n)} {p : Fin L.count}
    {src : Region74} {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {rest : Stmt} {Q : ℕ → Mem (wordWidth 96 n) → Prop}
    (hkS : kSo ≤ 72) (hkT : kTa ≤ 72) (hIP : I ⊆ L.piece p) (hp : p ∈ selected35 ctx L)
    (st : Static74 m ctx L) (dir : Dir31Extra m n)
    (ordS : ∀ r : Fin n, Holds m (lay31OrdSlot n kSo + r) (so.symm r))
    (ordT : ∀ r : Fin n, Holds m (lay31OrdSlot n kTa + r) (ta.symm r))
    (clean : CleanWords (lay31Pos n) n n m) (hcs : ConvSource74 j src dst)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (selOk : ∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c185 : Holds m ctl31ConvSrcOrd kSo)
    (c186 : Holds m ctl31ConvDstOrd kTa) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (cont : ∀ k m₃, Select37Out L p I rowIn Ssrc (pieceGround74 ctx L p).card m₃ →
      PositionWords (mcTB n) ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) m₃ →
      (∀ x ∈ pieceGround74 ctx L p,
        Holds m₃ (lay31Pos n + x) (localRank so (pieceGround74 ctx L p) x)) →
      ConvCtl37 m₃ 256 (sd37 n) (mcHS n) (mcHL n) (mcET n) (mcEI n) (mcDIR n) (mcW0 n) (mcAR n)
        (mcU n) (cs33 L I).length (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) (mcU n)
        (wordWidth 6 n) (pieceGround74 ctx L p).card (mcRS n) (mcRT n) (mcTB n) (lay31Pos n)
        (mcS n) (mcQ n) (mcOB n) (mcA n) (mcB n) (mcOut n) (mcSout n) →
      Holds m₃ 437 (cs33 L I).length → Holds m₃ 438 (mcSout n) →
      PositionWords (regionBase n .piece + 2 * n)
        ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val) m₃ →
      InvPosWords (lay31Pos n) n n (pieceGround74 ctx L p).card
        (gm37Ids ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val)) m₃ →
      Holds m₃ 175 (pieceGround74 ctx L p).card → PieceScratch74 ctx L p ta m₃ →
      FrameOn (conv31Writes n dst) m m₃ →
      k ≤ (300 * n + 450 + (44 * (pieceGround74 ctx L p).card + 43)) + ((308 * n + 400) + 950) →
      MemSpec rest m₃ fun k' m' ↦ Q (k + k') m') :
    MemSpec (.seq groundMap37 (.seq select37 (.seq setupConv37 rest))) m Q := by
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  obtain ⟨hd0, hsv, hplace⟩ := convSource_place n j hcs
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, l27, lV, lB, lI, big, room⟩ :=
    c31_lay n dst
  have srcTop : regionBase n src + seg n ≤ segBase n 27 := by
    have := src.index_lt
    unfold region74Count at this
    simp only [regionBase, segBase]
    nlinarith
  have s0 : slotBase74 n 0 = 13 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have eTB : mcTB n = regionBase n .piece + 3 * n + 1 := rfl
  refine MemSpec.bind (groundMap37_spec st hp c178 dir hkS hkT c185 c186 ordS ordT clean) ?_
  rintro k₁ m₁ ⟨ps₁, pwA₁, pwB₁, c175₁, st₁, inv₁, pos₁, F₁, hk₁⟩
  have Fg₁ : FrameOn (conv31Writes n dst) m m₁ := F₁.mono fun a h ↦ gmW_sub dst h
  have list₁ : RowList74 m₁ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₁ list fun i h1 h2 ↦ by
      unfold c31PrepW
      rcases hplace with h | ⟨h, -⟩ <;> omega
  have tg : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a < 256 → Holds m₁ a v := fun h a1 a2 ↦
    holds_frame Fg₁ h (by omega) (conv31Writes_dir dst a1 a2)
  refine MemSpec.bind (select37_spec hIP st₁ hsv srcTop (c31_src_leg n j hcs) srcLo srcHi list₁
    (selOk m₁ Fg₁) (tg c178 (by decide) (by decide)) (tg c187 (by decide) (by decide)) c175₁) ?_
  rintro k₂ m₂ ⟨out₂, F₂, hk₂⟩
  obtain ⟨dN0, dC0, dS0, -, dB⟩ := st₁.dirs.dir
  have dN : Holds m₁ 193 n := dN0
  have dC : Holds m₁ 194 (Nat.clog 2 (n + 2)) := dC0
  have dS : Holds m₁ 195 (seg n) := dS0
  have dP : Holds m₁ 235 (regionBase n .piece) := dB .piece
  have t12 : ∀ {a v : ℕ}, Holds m₁ a v → 128 ≤ a → a < 256 → Holds m₂ a v := fun h a1 a2 ↦
    holds_frame F₂ h (by omega) (by unfold c31SelW cstackBase; omega)
  refine MemSpec.bind (setupConv37_spec (t12 c175₁ (by omega) (by omega))
    (t12 dN (by omega) (by omega)) (t12 dC (by omega) (by omega)) (t12 dS (by omega) (by omega))
    (t12 dP (by omega) (by omega)) out₂.2.2.1) ?_
  rintro k₃ m₃ ⟨ctl, s437, s438, F₃, hk₃⟩
  have F13 : FrameOn (mcMidW n dst) m₁ m₃ :=
    (F₂.mono fun a h ↦ c31SelW_mid dst h).trans (F₃.mono fun a h ↦ setupW37_mid dst h)
  have lenA : ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val).length =
      (pieceGround74 ctx L p).card := by simp [restrictOrder_length]
  have lenB : ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val).length =
      (pieceGround74 ctx L p).card := by simp [restrictOrder_length]
  have kp : ∀ a, regionBase n .piece ≤ a → a < regionBase n .piece + seg n → ¬ mcMidW n dst a :=
    fun a h1 h2 ↦ mid_keep dst (Or.inr (Or.inl ⟨h1, h2⟩))
  refine MemSpec.mono (cont (k₁ + (k₂ + k₃)) m₃ (select37Out_setup out₂ F₃)
    (posWords_frame F13 pwB₁ (by rw [lenB]; omega)
      fun i h1 h2 ↦ kp i (by omega) (by rw [lenB] at h2; omega))
    (fun x hx ↦ holds_frame F13 (pos₁ x hx) (by have := x.isLt; omega)
      (mid_keep dst (Or.inr (Or.inr ⟨by omega, by have := x.isLt; omega⟩))))
    ctl s437 s438
    (posWords_frame F13 pwA₁ (by rw [lenA]; omega)
      fun i h1 h2 ↦ kp i (by omega) (by rw [lenA] at h2; omega))
    (invPos_frame inv₁ F13 (fun i h1 h2 ↦ mid_keep dst (Or.inr (Or.inr ⟨h1, h2⟩))) (by omega))
    (holds_frame F13 c175₁ (by omega) (mid_keep dst (Or.inl ⟨by omega, by omega⟩)))
    (pieceScratch_frame ps₁ F13 kp)
    (Fg₁.trans (F13.mono fun a h ↦ mcMidW_sub dst h)) (by omega)) ?_
  intro k' m' h
  simpa only [Nat.add_assoc] using h

end Program

section Back

variable {n : ℕ}

public theorem convW37_split {mr N : ℕ} {R : ℕ → List (ℕ × ℕ)} {x : ℕ}
    (h : ConvW37 256 (mcDIR n) (mcAR n) (Nat.clog 2 (n + 2)) (mcRS n) N (mcRT n) (mcS n)
      (mcQ n) (mcOB n) (mcU n) (mcA n) (mcOut n) (mcSout n) mr R x) :
    (256 ≤ x ∧ x < 437) ∨ mcRS n ≤ x := by
  have hU := (mc37_num n).2.2.2.2.2.2.2.1
  have hs := (mc37_num n).2.2.2.2.2.2.2.2.1
  unfold ConvW37 at h
  simp only [mcDIR, mcAR, mcRS, mcRT, mcS, mcOB, mcA, mcOut, mcSout, mcQ, mcP] at h
  unfold mcRS mcP
  omega

set_option maxHeartbeats 400000 in

public theorem mc37_back {ctx : Section74Context n} {L : StaticData74 n} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {I : Finset (Fin n)} {p : Fin L.count}
    {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)} {m m₃ : Mem (wordWidth 96 n)}
    (hn : 0 < n) (hIP : I ⊆ L.piece p) (hp : p ∈ selected35 ctx L) (hd0 : 0 < dst.val)
    (st : Static74 m ctx L)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (selOk : ∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c188 : Holds m ctl31ConvDstSlot (slotBase74 n dst))
    (sel : Select37Out L p I rowIn Ssrc (pieceGround74 ctx L p).card m₃)
    (tw : PositionWords (mcTB n) ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) m₃)
    (pos : ∀ x ∈ pieceGround74 ctx L p,
      Holds m₃ (lay31Pos n + x) (localRank so (pieceGround74 ctx L p) x))
    (ctl : ConvCtl37 m₃ 256 (sd37 n) (mcHS n) (mcHL n) (mcET n) (mcEI n) (mcDIR n) (mcW0 n)
      (mcAR n) (mcU n) (cs33 L I).length (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) (mcU n)
      (wordWidth 6 n) (pieceGround74 ctx L p).card (mcRS n) (mcRT n) (mcTB n) (lay31Pos n)
      (mcS n) (mcQ n) (mcOB n) (mcA n) (mcB n) (mcOut n) (mcSout n))
    (s437 : Holds m₃ 437 (cs33 L I).length) (s438 : Holds m₃ 438 (mcSout n))
    (pwA : PositionWords (regionBase n .piece + 2 * n)
      ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val) m₃)
    (inv : InvPosWords (lay31Pos n) n n (pieceGround74 ctx L p).card
      (gm37Ids ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val)) m₃)
    (c175 : Holds m₃ 175 (pieceGround74 ctx L p).card) (ps : PieceScratch74 ctx L p ta m₃)
    (F : FrameOn (conv31Writes n dst) m m₃) :
    MemSpec (.seq (conv37Core 256) (.seq (relocateRows37 439 437 438 188)
      (.seq c33Sc groundMap37Clear))) m₃ fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p out) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧
        ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ I, LocalRuns ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v)) ∧
      (∀ v ∈ L.piece p, v ∉ I → out v = []) ∧
      PieceScratch74 ctx L p ta m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      CleanWords (lay31Pos n) n n m' ∧ FrameOn (conv31Writes n dst) m m' ∧
      k ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 *
          (1 + ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v)) +
        ((36 * ((cs33 L I).length + 1) + 50 * ∑ v ∈ I, ch31Runs ctx L j p f ta v + 55) +
          (300 * (n + 1 + ∑ v ∈ I, ch31Runs ctx L j p f ta v) +
            (44 * (pieceGround74 ctx L p).card + 43))) := by
  classical
  have cardI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have hlen : (cs33 L I).length = I.card := BeyondImp033Conv.cs33_length L I
  have hmr : (cs33 L I).length ≤ n := by omega
  have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hH : I.card ≤ 2 ^ Nat.clog 2 (n + 2) := by omega
  have hm : (cs33 L I).length ≤ 2 ^ Nat.clog 2 (n + 2) := by omega
  have hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card := fun v hv ↦ canon v (hIP hv)
  obtain ⟨hok, hLs, hLt, -, -, -, -⟩ :=
    conv37_math ctx L j p f so ta I rowIn (Nat.clog 2 (n + 2)) hH hcan lr
  obtain ⟨w1, w2, w3, w4, w5⟩ := conv37Core_runs_widths ctx L j p f so ta I rowIn hcan lr
  obtain ⟨-, eB⟩ := conv37_endpoints_sel ctx L j p f so ta I rowIn hcan lr
  have hgl := glTot_targetRuns37_sel ctx L j p f so ta I rowIn (Nat.clog 2 (n + 2)) hH hcan lr
  have hR : ∀ i, CanonicalRuns (selRows (cs33 L I) rowIn i) :=
    selRows_canonical fun v hv ↦ (hcan v ((mem_cs33 L I v).mp hv)).1
  have hN : ∀ i, ∀ r ∈ selRows (cs33 L I) rowIn i, r.2 ≤ (pieceGround74 ctx L p).card := by
    intro i r hr
    by_cases hi : i < (cs33 L I).length
    · rw [selRows_of_lt _ _ hi] at hr
      exact (hcan _ ((mem_cs33 L I _).mp (List.getElem_mem hi))).2 r hr
    · rw [selRows_pad _ _ i (by omega)] at hr
      simp at hr
  obtain ⟨eU, -, -, -, -, -, hnU, -, hsegU, -⟩ := mc37_num n
  obtain ⟨lay, har, hSo⟩ := convLayout37_real hmr cardG hR hN (by rw [hLs, eU]; exact w2)
    (selPtr37_bounds sel)
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * (n + 1) + 3 * n + 4 := by ring
  have kp : ∀ {m₁ m₂ : Mem (wordWidth 96 n)} {a v : ℕ}, FrameOn (mcMidW n dst) m₁ m₂ →
      Holds m₁ a v → ((128 ≤ a ∧ a < 256) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n) ∨
        (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) → Holds m₂ a v := fun F' h ha ↦
    holds_frame F' h (by omega) (mid_keep dst ha)
  have tg : ∀ {m' : Mem (wordWidth 96 n)} {a v : ℕ}, FrameOn (conv31Writes n dst) m m' →
      Holds m a v → 176 ≤ a → a < 256 → Holds m' a v := fun F' h a1 a2 ↦
    holds_frame F' h (by omega) (conv31Writes_dir dst a1 a2)

  refine MemSpec.bind (conv37Core_runs sel hcan lr tw pos lay (by rw [eU]; exact w1)
    (by rw [eU]; exact w2) (by rw [eU]; exact w3) (by rw [eU]; exact w4) w5 ctl) ?_
  rintro k₄ m₄ ⟨rl₄, rows₄, F₄, hk₄⟩
  have F34 : FrameOn (mcMidW n dst) m₃ m₄ := F₄.mono fun x h ↦ convW37_mid dst hmr cardG har h
  have eRS : mcRS n = 32 * seg n + mcU n := rfl
  have cM : Holds m₄ 437 (cs33 L I).length := holds_frame F₄ s437 (by omega) fun h ↦ by
    rcases convW37_split h with h | h <;> omega
  have cS : Holds m₄ 438 (mcSout n) := holds_frame F₄ s438 (by omega) fun h ↦ by
    rcases convW37_split h with h | h <;> omega
  have cD : Holds m₄ 188 (slotBase74 n dst) :=
    kp F34 (tg F c188 (by decide) (by decide)) (Or.inl ⟨by omega, by omega⟩)

  obtain ⟨r1, -, r3⟩ := reloc37_addr dst (n := n) (Sout := mcSout n)
    (by unfold mcSout mcQ mcP segBase; omega)
  refine MemSpec.bind (relocateRows37_tRows (C := 439) (aM := 437) (aS := 438) (aD := 188) hR hm
    rl₄ r3 r1 (by norm_num) (by norm_num) (by norm_num) cM cS cD) ?_
  rintro k₅ m₅ ⟨rl₅, F₅, hk₅⟩
  rw [hLt] at F₅ hk₅
  have hcells : (cs33 L I).length + 1 + 3 * ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ seg n := by
    omega
  have F35 : FrameOn (mcMidW n dst) m₃ m₅ :=
    F34.trans (F₅.mono fun x h ↦ relocW37_mid dst hcells h)
  have Fg5 : FrameOn (conv31Writes n dst) m m₅ := F.trans (F35.mono fun a h ↦ mcMidW_sub dst h)

  refine MemSpec.bind (scatter35_spec ctx L I p dst (targetRuns (selRows (cs33 L I) rowIn)
    (Nat.clog 2 (n + 2)) (tgtList so ta (pieceGround74 ctx L p))) m₅ hn hp
    (c31_static_frame st Fg5 fun i h ↦ conv31Writes_static dst h) hd0 hIP (selOk m₅ Fg5)
    (tg Fg5 c178 (by decide) (by decide)) (tg Fg5 c188 (by decide) (by decide)) rl₅
    (reloc37_slot_fit hmr (by rw [hgl]; exact eB))) ?_
  rintro k₆ m₆ ⟨rl₆, F₆, hk₆⟩
  rw [hgl] at hk₆
  have F36 : FrameOn (mcMidW n dst) m₃ m₆ := F35.trans (F₆.mono fun x h ↦ c31ScW_mid dst h)
  have Fg6 : FrameOn (conv31Writes n dst) m m₆ := F.trans (F36.mono fun a h ↦ mcMidW_sub dst h)

  have lenA : ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val).length =
      (pieceGround74 ctx L p).card := by simp [restrictOrder_length]
  obtain ⟨dN0, -, dS0, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 195 (seg n) := dS0
  have dP : Holds m 235 (regionBase n .piece) := dB .piece
  refine MemSpec.mono (groundMap37Clear_spec (so := so) (G := pieceGround74 ctx L p)
    (posWords_frame F36 pwA (by rw [lenA]; omega) fun i h1 h2 ↦
      mid_keep dst (Or.inr (Or.inl ⟨by omega, by rw [lenA] at h2; omega⟩)))
    (invPos_frame inv F36 (fun i h1 h2 ↦ mid_keep dst (Or.inr (Or.inr ⟨h1, h2⟩))) (by omega))
    (kp F36 c175 (Or.inl ⟨by omega, by omega⟩)) (tg Fg6 dN (by decide) (by decide))
    (tg Fg6 dS (by decide) (by decide)) (tg Fg6 dP (by decide) (by decide))) ?_
  rintro k₇ m₇ ⟨clean₇, F₇, hk₇⟩
  have F37 : FrameOn (fun a ↦ mcMidW n dst a ∨ (lay31Pos n ≤ a ∧ a < lay31Pos n + n)) m₃ m₇ :=
    (F36.mono fun a h ↦ Or.inl h).trans (F₇.mono fun a h ↦ by
      rcases h with h | h
      · left; unfold mcMidW; omega
      · right; exact h)
  have Fg7 : FrameOn (conv31Writes n dst) m m₇ :=
    F.trans (F37.mono fun a h ↦ h.elim (mcMidW_sub dst) fun h ↦ gmW_sub dst (Or.inr (Or.inr h)))
  have hv := st.valid
  have eM : (cs33 L I).length = ss31Cnt L I (L.pieceStart p + (L.piece p).card) := by
    rw [(ss33Cnt_block L hv hIP).2, BeyondImp033Conv.cs33_length]
  have cellsOut : rowListCells (L.pieceRows74 p (c31Out (cs33 L I)
      (targetRuns (selRows (cs33 L I) rowIn) (Nat.clog 2 (n + 2))
        (tgtList so ta (pieceGround74 ctx L p))))) =
      (L.piece p).card + 1 + 3 * ∑ v ∈ I, ch31Runs ctx L j p f ta v := by
    unfold rowListCells
    rw [L.pieceRows74_length, ss33_newRunsBefore L hv hIP _ _ le_rfl, ← eM, hgl]
  refine ⟨c31Out (cs33 L I) (targetRuns (selRows (cs33 L I) rowIn) (Nat.clog 2 (n + 2))
    (tgtList so ta (pieceGround74 ctx L p))),
    rowList_frame F₇ rl₆ fun i h1 h2 ↦ by rw [cellsOut] at h2; omega, ?_, ?_, ?_,
    pieceScratch_frame ps F37 (fun a h1 h2 h ↦ h.elim (mid_keep dst (Or.inr (Or.inl ⟨h1, h2⟩)))
      fun h ↦ by omega),
    (holds_frame F37 c175 (by omega) (fun h ↦ h.elim (mid_keep dst (Or.inl ⟨by omega, by omega⟩))
      fun h ↦ by omega) : Holds m₇ 175 _),
    c31_static_frame st Fg7 fun i h ↦ conv31Writes_static dst h, clean₇, Fg7, by omega⟩
  · intro v hv
    unfold c31Out
    split_ifs with hc
    · have ok := rows₄ _ (List.idxOf_lt_length_of_mem hc)
      exact ⟨ok.1, ok.2.1⟩
    · simp [CanonicalRuns]
  · intro v hv
    have hc : v ∈ cs33 L I := (mem_cs33 L I v).mpr hv
    have ok := rows₄ _ (List.idxOf_lt_length_of_mem hc)
    rw [List.getElem_idxOf] at ok
    unfold c31Out
    simp only [hc, ↓reduceIte]
    exact ok.2.2
  · intro v hv hn'
    have hc : v ∉ cs33 L I := fun hc ↦ hn' ((mem_cs33 L I v).mp hc)
    unfold c31Out
    simp only [hc, ↓reduceIte]

end Back

section Meets

set_option maxHeartbeats 400000 in

public theorem maskedConv37_meets : MaskedConvSpec37 selWords33 maskedConv37 convCoef37 2 := by
  intro n ctx L j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP hp st dir
    ordS ordT clean hcs srcLo srcHi list canon lr selOk c178 c185 c186 c187 c188 c189
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; exact (L.rep p).elim0
  obtain ⟨hd0, -, -⟩ := convSource_place n j hcs
  unfold maskedConv37
  refine mc37_front hkS hkT hIP hp st dir ordS ordT clean hcs srcLo srcHi list selOk c178 c185
    c186 c187 ?_
  intro k m₃ sel tw pos ctl s437 s438 pwA inv c175 ps F hk
  refine MemSpec.mono (mc37_back hn hIP hp hd0 st canon lr selOk c178 c188 sel tw pos ctl s437
    s438 pwA inv c175 ps F) ?_
  rintro k' m' ⟨out, a1, a2, a3, a4, a5, a6, a7, a8, a9, hk'⟩
  refine ⟨out, a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  have hc := convCall37FullRuns_le_charge ctx L j p f I so ta (le_refl (308 * n + 400))
    (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _) (show 950 ≤ 10000 by norm_num)
  omega

end Meets

section Safe

public theorem mcSetA_realFree : mcSetA.RealFree = true := rfl
public theorem mcSetB_realFree : mcSetB.RealFree = true := rfl
public theorem mcSetC_realFree : mcSetC.RealFree = true := rfl
public theorem mcSetD_realFree : mcSetD.RealFree = true := rfl
public theorem setupConv37_realFree : setupConv37.RealFree = true := rfl

public theorem c33Sc_realFree : c33Sc.RealFree = true := rfl

public theorem maskedConv37_realFree : maskedConv37.RealFree = true := rfl

public theorem maskedConv37_safe {w : ℕ} {Cat : Catalogue w} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (hs : MemSpec maskedConv37 m Q) : SafeAtG Cat maskedConv37 m :=
  SafeAtG.of_realFree_memSpec maskedConv37_realFree hs

public theorem maskedConv37_safe_spec {n : ℕ} {Cat : Catalogue (wordWidth 96 n)}
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (so ta : Fin n ≃ Fin n) (kSo kTa : ℕ) (I : Finset (Fin n))
    (p : Fin L.count) (src : Region74) (dst : Fin 10) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n))
    (hfi : fi < 73) (hkS : kSo ≤ 72) (hkT : kTa ≤ 72) (hIP : I ⊆ L.piece p)
    (hp : p ∈ selected35 ctx L) (st : Static74 m ctx L) (dir : Dir31Extra m n)
    (ordS : ∀ r : Fin n, Holds m (lay31OrdSlot n kSo + r) (so.symm r))
    (ordT : ∀ r : Fin n, Holds m (lay31OrdSlot n kTa + r) (ta.symm r))
    (clean : CleanWords (lay31Pos n) n n m) (hcs : ConvSource74 j src dst)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (selOk : ∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c185 : Holds m ctl31ConvSrcOrd kSo)
    (c186 : Holds m ctl31ConvDstOrd kTa) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (c188 : Holds m ctl31ConvDstSlot (slotBase74 n dst)) (c189 : Holds m ctl31ConvFamily fi) :
    SafeAtG Cat maskedConv37 m :=
  maskedConv37_safe (maskedConv37_meets ctx L j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi
    hkS hkT hIP hp st dir ordS ordT clean hcs srcLo srcHi list canon lr selOk c178 c185 c186 c187
    c188 c189)

end Safe

end BeyondImp037MaskedConv

#print axioms BeyondImp037MaskedConv.mc37_num
#print axioms BeyondImp037MaskedConv.tbS_le_15U
#print axioms BeyondImp037MaskedConv.arena37_lt
#print axioms BeyondImp037MaskedConv.convLayout37_real
#print axioms BeyondImp037MaskedConv.mcSetA_spec
#print axioms BeyondImp037MaskedConv.mcSetB_spec
#print axioms BeyondImp037MaskedConv.mcSetC_spec
#print axioms BeyondImp037MaskedConv.mcSetD_spec
#print axioms BeyondImp037MaskedConv.setupConv37_spec
#print axioms BeyondImp037MaskedConv.mcMidW_sub
#print axioms BeyondImp037MaskedConv.c31SelW_mid
#print axioms BeyondImp037MaskedConv.setupW37_mid
#print axioms BeyondImp037MaskedConv.c31ScW_mid
#print axioms BeyondImp037MaskedConv.relocW37_mid
#print axioms BeyondImp037MaskedConv.convW37_mid
#print axioms BeyondImp037MaskedConv.mid_keep
#print axioms BeyondImp037MaskedConv.gmW_sub
#print axioms BeyondImp037MaskedConv.conv31Writes_static
#print axioms BeyondImp037MaskedConv.invPos_frame
#print axioms BeyondImp037MaskedConv.select37Out_setup
#print axioms BeyondImp037MaskedConv.selPtr37_bounds
#print axioms BeyondImp037MaskedConv.conv31Writes_dir
#print axioms BeyondImp037MaskedConv.pieceScratch_frame
#print axioms BeyondImp037MaskedConv.mc37_front
#print axioms BeyondImp037MaskedConv.convW37_split
#print axioms BeyondImp037MaskedConv.mc37_back
#print axioms BeyondImp037MaskedConv.maskedConv37_meets
#print axioms BeyondImp037MaskedConv.mcSetA_realFree
#print axioms BeyondImp037MaskedConv.mcSetB_realFree
#print axioms BeyondImp037MaskedConv.mcSetC_realFree
#print axioms BeyondImp037MaskedConv.mcSetD_realFree
#print axioms BeyondImp037MaskedConv.setupConv37_realFree
#print axioms BeyondImp037MaskedConv.c33Sc_realFree
#print axioms BeyondImp037MaskedConv.maskedConv37_realFree
#print axioms BeyondImp037MaskedConv.maskedConv37_safe
#print axioms BeyondImp037MaskedConv.maskedConv37_safe_spec
