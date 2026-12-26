module

public import BeyondImp037ArenaAudit
public import BeyondImp037DecodeAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037ConvEnd

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath BeyondImp037PairRank
  BeyondImp033Conv BeyondImp037Level BeyondImp037Arena
open BeyondImp037TreeBuild (tbS rootScan37 rootScan37_spec rootScan37_cid RootLayout37 rtVal
  lvl_vals rootTarget_inputs)
open BeyondImp037Decode (ArenaIn37 diff37 diff37_spec regroup37 regroup37_spec decode37
  decode37_spec DfLay DsLay RgLay tRows FrameD37)

section Arena

variable {w : ℕ}

public theorem arenaOk37_iff {m : Mem w} {DIR : ℕ} {R : ℕ → List (ℕ × ℕ)} {H : ℕ} :
    BeyondImp037TreeBuild.ArenaOk37 m DIR R H ↔ BeyondImp037Decode.ArenaOk37 m DIR R H := Iff.rfl

public theorem arenaIn37_of_C {m : Mem w} {DIR AR H : ℕ} {R : ℕ → List (ℕ × ℕ)}
    (h : ArenaC37 m DIR AR R H H) (hd : DIR + 2 * H ≤ AR) :
    ArenaIn37 m DIR R H DIR (AR + 2 * arenaSz R H H) := by
  refine ⟨le_rfl, by omega, fun h' hh ↦ ?_⟩
  obtain ⟨a, b, c⟩ := h h' hh
  have hs := arenaSz_succ R H h'
  have hm := arenaSz_mono R H (show h' + 1 ≤ H by omega)
  exact ⟨_, _, a, b, by omega, by omega, by omega, by omega, c⟩

end Arena

section DecodeFrame

variable {w : ℕ}

@[expose] public def DecW37 (C S H OR OB a out Sout K mr L : ℕ) (i : ℕ) : Prop :=
  (C ≤ i ∧ i < C + 65) ∨ (S ≤ i ∧ i < S + 4 * (H + 2)) ∨ (OR ≤ i ∧ i < OR + K) ∨
    (OB ≤ i ∧ i < OB + K) ∨ (a - 1 ≤ i ∧ i < out + 3 * K) ∨
    (Sout ≤ i ∧ i < Sout + mr + 1 + 3 * L)

set_option maxHeartbeats 400000 in

public theorem decode37_spec_frame {R : ℕ → List (ℕ × ℕ)}
    {H mr C S OR OB DIR RT alo ahi a b out Sout Rd : ℕ}
    {μ : List ℕ} {m : Mem w} (hR : ∀ i, CanonicalRuns (R i)) (hpad : ∀ i, mr ≤ i → R i = [])
    (hm : mr ≤ 2 ^ H)
    (lay : DfLay w C RT S OR OB (targetEvents R H μ).length H alo ahi μ.length)
    (ctl : C + 65 ≤ RT)
    (rlay : RgLay w (C + 32) OR OB a b out Sout (targetEvents R H μ).length mr (Lt R mr μ))
    (digits : Rd ≤ w) (keys : (mr + 1) * ((targetEvents R H μ).length + 1) ≤ 2 ^ Rd)
    (bdFit : μ.length < 2 ^ w)
    (arena : ArenaIn37 m DIR R H alo ahi)
    (rt : ∀ t, t ≤ μ.length + 1 → Holds m (RT + t) (cid R H H 0 (tcol μ t)))
    (c2 : Holds m (C + 2) DIR) (c3 : Holds m (C + 3) OR) (c4 : Holds m (C + 4) OB)
    (c5 : Holds m (C + 5) 0) (c6 : Holds m (C + 6) 0) (c23 : Holds m (C + 23) 0)
    (c24 : Holds m (C + 24) (μ.length + 1)) (c25 : Holds m (C + 25) RT)
    (c26 : Holds m (C + 26) S) (c27 : Holds m (C + 27) H)
    (s0 : Holds m (C + 32) (targetEvents R H μ).length) (s1 : Holds m (C + 32 + 1) 0)
    (s2 : Holds m (C + 32 + 2) OR) (s3 : Holds m (C + 32 + 3) OR) (s4 : Holds m (C + 32 + 4) Rd)
    (s5 : Holds m (C + 32 + 5) a) (s6 : Holds m (C + 32 + 6) b) (s7 : Holds m (C + 32 + 7) out)
    (p0 : Holds m (C + 32 + 14) (Lt R mr μ)) (p1 : Holds m (C + 32 + 15) out)
    (p2 : Holds m (C + 32 + 16) OB) (p3 : Holds m (C + 32 + 17) (Sout + mr + 1))
    (h0 : Holds m (C + 32 + 23) (mr + 1)) (h1 : Holds m (C + 32 + 24) 0)
    (h2 : Holds m (C + 32 + 25) 0) (h3 : Holds m (C + 32 + 26) (targetEvents R H μ).length)
    (h4 : Holds m (C + 32 + 27) (out + 2 * (targetEvents R H μ).length))
    (h5 : Holds m (C + 32 + 28) Sout) (h6 : Holds m (C + 32 + 29) 2) :
    MemSpec (decode37 C) m fun cost m' ↦
      RowList74 m' Sout (tRows R H μ mr) ∧ Same 0 C m m' ∧
      FrameOn (DecW37 C S H OR OB a out Sout (targetEvents R H μ).length mr (Lt R mr μ)) m m' ∧
      Same alo ahi m m' ∧
      cost ≤ 240 * totalVisits R H μ + 79 * (μ.length + 1) + 3 +
        ((20 * (targetEvents R H μ).length + 23) * Rd + 186 * (targetEvents R H μ).length +
          41 + (78 * Lt R mr μ + 3) + (64 * (mr + 1 + (targetEvents R H μ).length) + 3)) := by
  have lay' := lay
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, r1, r2⟩ := lay'
  have rlay' := rlay
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := rlay'
  unfold decode37
  refine MemSpec.bind (diff37_spec lay hR arena le_rfl rt c2 c3 c4 c5 c6 c23 c24 c25 c26 c27) ?_
  rintro c1 m1 ⟨evs, -, fr, same, cost1⟩
  have tr (x v : ℕ) (hx : x < 33) (h : Holds m (C + 32 + x) v) : Holds m1 (C + 32 + x) v :=
    (fr _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans h
  refine MemSpec.mono (regroup37_spec hR hpad hm rlay digits keys bdFit evs
    (tr 0 _ (by omega) s0) (tr 1 _ (by omega) s1) (tr 2 _ (by omega) s2) (tr 3 _ (by omega) s3)
    (tr 4 _ (by omega) s4) (tr 5 _ (by omega) s5) (tr 6 _ (by omega) s6) (tr 7 _ (by omega) s7)
    (tr 14 _ (by omega) p0) (tr 15 _ (by omega) p1) (tr 16 _ (by omega) p2)
    (tr 17 _ (by omega) p3) (tr 23 _ (by omega) h0) (tr 24 _ (by omega) h1)
    (tr 25 _ (by omega) h2) (tr 26 _ (by omega) h3) (tr 27 _ (by omega) h4)
    (tr 28 _ (by omega) h5) (tr 29 _ (by omega) h6)) ?_
  rintro c2' m2 ⟨rows, same2, fr2, cost2⟩
  have hF : FrameOn (DecW37 C S H OR OB a out Sout (targetEvents R H μ).length mr (Lt R mr μ))
      m m2 := by
    intro i fi hW
    unfold DecW37 at hW
    rcases Nat.lt_or_ge i C with lt | ge
    · exact (same2.read fi (Nat.zero_le _) (by omega)).trans (same.read fi (Nat.zero_le _) lt)
    · exact (fr2 i fi (by omega) (by omega) (by omega)).trans
        (fr i fi (by omega) (by omega) (by omega) (by omega))
  refine ⟨rows, fun i fi li ui ↦ (same2.read fi li (by omega)).trans (same.read fi li ui), hF,
    hF.same fun i h1 h2 ↦ ?_, by omega⟩
  unfold DecW37
  omega

end DecodeFrame

section Glue

variable {w : ℕ}

@[expose] public def rsGlue37 (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 81) 0 (C + 101))
  (.seq (addConstCell (C + 102) (C + 78) 1) (addConstCell (C + 103) (C + 79) 1))

public theorem rsGlue37_spec {C b b' hdr q : ℕ} {mm : Mem w} (fC : C + 104 < 2 ^ w)
    (c78 : Holds mm (C + 78) b) (c79 : Holds mm (C + 79) b')
    (c81 : Holds mm (C + 81) hdr) (hq : Holds mm hdr q) :
    MemSpec (rsGlue37 C) mm fun c m' ↦
      Holds m' (C + 101) q ∧ Holds m' (C + 102) (b + 1) ∧ Holds m' (C + 103) (b' + 1) ∧
      FrameOn (fun x ↦ C + 101 ≤ x ∧ x < C + 104) mm m' ∧ c = 19 := by
  unfold rsGlue37
  mstep derefWordCell_spec (dst := C + 101) (off := 0) c81 (by simpa using hq)
  mstep addConstCell_spec (dst := C + 102) (k := 1) (by cell_read)
  mlast addConstCell_spec (dst := C + 103) (k := 1) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, rfl⟩
  refine FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega

@[expose] public def rgGlue37 (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 122) (C + 148))
  (.seq (copyWordCell (C + 122) (C + 174))
  (.seq (halveCell (C + 162) (C + 122)) (bumpCell (C + 175) (C + 155) (C + 122) 2)))

public theorem rgGlue37_spec {C K out : ℕ} {mm : Mem w} (fC : C + 181 < 2 ^ w) (fK : K < 2 ^ w)
    (hK : Holds mm (C + 122) K) (hout : Holds mm (C + 155) out) :
    MemSpec (rgGlue37 C) mm fun c m' ↦
      Holds m' (C + 148) K ∧ Holds m' (C + 174) K ∧ Holds m' (C + 162) (K / 2) ∧
      Holds m' (C + 175) (out + 2 * K) ∧
      FrameOn (fun x ↦ x = C + 148 ∨ x = C + 162 ∨ x = C + 174 ∨ x = C + 175) mm m' ∧
      c = 23 := by
  unfold rgGlue37
  mstep copyWordCell_spec (dst := C + 148) hK
  mstep copyWordCell_spec (dst := C + 174) (by cell_read)
  mstep halveCell_spec (dst := C + 162) (a := K) (by cell_read)
  mlast bumpCell_spec (dst := C + 175) (mult := 2) (a := out) (b := K) (by cell_read)
    (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, rfl⟩
  refine FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.refl _ _)
    ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega

end Glue

section Core

variable {w : ℕ}

@[expose] public def conv37Core (C : ℕ) : Stmt :=
  .seq (treeBuild37c C) (.seq (rsGlue37 C) (.seq (rootScan37 (C + 100))
    (.seq (diff37 (C + 116)) (.seq (rgGlue37 C) (regroup37 (C + 148))))))

@[expose] public def ConvLay37 {w : ℕ} (C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H Z N TB P np
    RS RT S OR OB Ecap a b out Sout : ℕ) (R : ℕ → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : Prop :=
  TcLayout (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H R ptr ∧
  C + 181 ≤ ilo ∧ ihi ≤ Z ∧ C + 181 ≤ TB ∧ TB + N ≤ Z ∧ C + 181 ≤ P ∧ P + np ≤ Z ∧
  Z ≤ RS ∧ RS + N ≤ RT ∧ RT + N + 2 ≤ S ∧ S + 4 * (H + 2) ≤ DIR ∧
  AR + 2 * arenaSz R H H ≤ OR ∧ OR + Ecap ≤ OB ∧ OB + Ecap + 1 ≤ a ∧ a + Ecap + 3 ≤ b ∧
  b + Ecap + 2 ≤ out ∧ out + 3 * Ecap ≤ Sout ∧ Sout + mr + 1 + 3 * Ecap < 2 ^ w

@[expose] public def ConvCtl37 {w : ℕ} (m : Mem w) (C SD HS HL ET EI DIR W0 AR cap mr M H U Rd N
    RS RT TB P S OR OB a b out Sout : ℕ) : Prop :=

  (Holds m C mr ∧ Holds m (C + 1) SD ∧ Holds m (C + 2) HS ∧ Holds m (C + 3) HL ∧
    Holds m (C + 5) ET ∧ Holds m (C + 6) EI ∧ Holds m (C + 76) H ∧ Holds m (C + 82) W0 ∧
    Holds m (C + 83) cap ∧ Holds m (C + 84) M ∧ Holds m (C + 85) U ∧ Holds m (C + 86) Rd ∧
    Holds m (C + 87) DIR ∧ Holds m (C + 98) (W0 + tbS cap M) ∧ Holds m (C + 99) AR) ∧

  (Holds m (C + 100) N ∧ Holds m (C + 106) RS ∧ Holds m (C + 111) TB ∧ Holds m (C + 112) P ∧
    Holds m (C + 113) RT) ∧

  (Holds m (C + 118) DIR ∧ Holds m (C + 119) OR ∧ Holds m (C + 120) OB ∧ Holds m (C + 121) 0 ∧
    Holds m (C + 122) 0 ∧ Holds m (C + 139) 0 ∧ Holds m (C + 140) (N + 1) ∧
    Holds m (C + 141) RT ∧ Holds m (C + 142) S ∧ Holds m (C + 143) H) ∧

  (Holds m (C + 149) 0 ∧ Holds m (C + 150) OR ∧ Holds m (C + 151) OR ∧ Holds m (C + 152) Rd ∧
    Holds m (C + 153) a ∧ Holds m (C + 154) b ∧ Holds m (C + 155) out ∧
    Holds m (C + 163) out ∧ Holds m (C + 164) OB ∧ Holds m (C + 165) (Sout + mr + 1) ∧
    Holds m (C + 171) (mr + 1) ∧ Holds m (C + 172) 0 ∧ Holds m (C + 173) 0 ∧
    Holds m (C + 176) Sout ∧ Holds m (C + 177) 2)

@[expose] public def ConvW37 (C DIR AR H RS N RT S OR OB Ecap a out Sout mr : ℕ)
    (R : ℕ → List (ℕ × ℕ)) (x : ℕ) : Prop :=
  (C ≤ x ∧ x < C + 181) ∨ (RS ≤ x ∧ x < RS + N) ∨ (RT ≤ x ∧ x < RT + N + 2) ∨
    (S ≤ x ∧ x < S + 4 * (H + 2)) ∨ (DIR ≤ x ∧ x < AR + 2 * arenaSz R H H) ∨
    (OR ≤ x ∧ x < OR + Ecap) ∨ (OB ≤ x ∧ x < OB + Ecap) ∨ (a - 1 ≤ x ∧ x < out + 3 * Ecap) ∨
    (Sout ≤ x ∧ x < Sout + mr + 1 + 3 * Ecap)

@[expose] public def conv37Cost (M mr N H Rd Ls Lt : ℕ) : ℕ :=
  262 * M + 70 * Ls + H * ((40 * Ls + 43) * Rd + 1144 * Ls + 913) + 100 * Ls + 435 * N +
    960 * (H * Lt) + (40 * Lt + 23) * Rd + 578 * Lt + 64 * mr + 572

public theorem conv37_cost_sum {c₁ c₃ c₄ c₆ M mr N H Rd Ls Lt q TV K : ℕ}
    (h1 : c₁ ≤ 262 * M + 70 * Ls + H * ((40 * Ls + 43) * Rd + 1144 * Ls + 913) + 51)
    (h3 : c₃ ≤ 116 * N + 50 * q + 46) (hq : q ≤ 2 * Ls)
    (h4 : c₄ ≤ 240 * TV + 79 * (N + 1) + 3) (hTV : TV ≤ N + 1 + 4 * H * Lt) (hK : K = 2 * Lt)
    (h6 : c₆ ≤ (20 * K + 23) * Rd + 186 * K + 41 + (78 * Lt + 3) + (64 * (mr + 1 + K) + 3)) :
    c₁ + (19 + (c₃ + (c₄ + (23 + c₆)))) ≤ conv37Cost M mr N H Rd Ls Lt := by
  subst hK
  unfold conv37Cost
  have e1 : 4 * H * Lt = 4 * (H * Lt) := by ring
  have e3 : (20 * (2 * Lt) + 23) * Rd = (40 * Lt + 23) * Rd := by ring
  rw [e1] at hTV
  rw [e3] at h6
  generalize H * Lt = X at *
  generalize (40 * Lt + 23) * Rd = Y at *
  generalize H * ((40 * Ls + 43) * Rd + 1144 * Ls + 913) = Z at *
  omega

set_option maxHeartbeats 400000 in

public theorem conv37Core_spec {C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H U Rd Z N TB P np
    RS RT S OR OB Ecap a b out Sout : ℕ} {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {μ : List ℕ}
    {tv : ℕ → ℕ} {mm : Mem w}
    (lay : ConvLay37 (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H Z N TB P np RS RT S
      OR OB Ecap a b out Sout R ptr)
    (hH : 0 < H) (hM : M = 2 ^ H) (hcap : 2 * Ls R mr + 1 ≤ cap)
    (hR : ∀ i, CanonicalRuns (R i)) (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N)
    (hpad : ∀ t, mr ≤ t → R t = []) (hU : 2 * Ls R mr + 2 ≤ U)
    (room : U * U * (2 * Ls R mr + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (hEcap : 2 * Lt R mr μ ≤ Ecap) (keys : (mr + 1) * (2 * Lt R mr μ + 1) ≤ 2 ^ Rd)
    (dir : ∀ t, t < mr → Holds mm (SD + 2 * t) (ptr t) ∧
      Holds mm (SD + 2 * t + 1) (R t).length ∧ RunPairWords mm (ptr t) (R t))
    (hμ : μ.length = N) (hμN : ∀ j (hj : j < μ.length), μ[j] < N)
    (inp : ∀ j (hj : j < μ.length), Holds mm (TB + j) (tv j) ∧ tv j < np ∧
      Holds mm (P + tv j) μ[j])
    (ctl : ConvCtl37 mm C SD HS HL ET EI DIR W0 AR cap mr M H U Rd N RS RT TB P S OR OB a b out
      Sout) :
    MemSpec (conv37Core C) mm fun c m' ↦
      RowList74 m' Sout (tRows R H μ mr) ∧
      FrameOn (ConvW37 C DIR AR H RS N RT S OR OB Ecap a out Sout mr R) mm m' ∧
      c ≤ conv37Cost M mr N H Rd (Ls R mr) (Lt R mr μ) := by
  have lay' := lay
  obtain ⟨tc, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17⟩ := lay'
  have tc' := tc
  obtain ⟨lf, t1, t2, t3, t4, t5, t6⟩ := tc'
  obtain ⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩ := lf
  obtain ⟨⟨c0, c1, c2, c3, c5, c6, c76, c82, c83, c84, c85, c86, c87, c98, c99⟩,
    ⟨e0, e6, e11, e12, e13⟩, ⟨d2, d3, d4, d5, d6, d23, d24, d25, d26, d27⟩,
    ⟨s1, s2, s3, s4, s5, s6, s7, p1, p2, p3, h0, h1, h2, h5, h6⟩⟩ := ctl
  have hm : mr ≤ 2 ^ H := hM ▸ hmM
  have hNw : N < 2 ^ w := by omega
  have hS : tbS cap M = 11 * cap + 2 * M + 6 := rfl
  have h2H : 2 ^ H ≤ 2 ^ w := by rw [← hM]; omega
  have hq : (lvl R H H 0).length ≤ 2 * Ls R mr := by
    have := level_records_le hpad hm (le_refl H)
    simpa using this
  have hK : (targetEvents R H μ).length = 2 * Lt R mr μ := targetEvents_length hR hpad hm μ
  have vals := lvl_vals hR hN hpad hm hU hNw
  unfold conv37Core

  refine MemSpec.bind (treeBuild37c_spec tc hH hM hcap hpad (by omega) vals room digits dir c0 c1
    c2 c3 c5 c6 c76 c82 c83 c84 c85 c86 c87 c98 c99) ?_
  rintro c₁ m₁ ⟨str, hlen, d78, d79, d81, -, arC, kp₁, sa₁, hc₁⟩
  have hB : W0 ≤ tcW W0 (tbS cap M) (H + 1) ∧
      tcW W0 (tbS cap M) (H + 1) ≤ W0 + tbS cap M := by
    unfold tcW; split_ifs <;> omega
  generalize tcW W0 (tbS cap M) (H + 1) = B at hB str hlen d78 d79 d81

  refine MemSpec.bind (rsGlue37_spec (C := C) (by omega) d78 d79 d81 hlen) ?_
  rintro c₂ m₂ ⟨g1, g2, g3, fr₂, rfl⟩
  have keep₂ : ∀ x, x < 2 ^ w → C + 100 ≤ x → x < DIR → ¬ (C + 101 ≤ x ∧ x < C + 104) →
      m₂ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) := fun x fx l u n ↦
    (fr₂.read fx n).trans (kp₁.read fx l (Or.inl u))
  have str₂ : Stream37 m₂ (B + 1) (B + 5 * cap + 2 * M + 6 + 1) (lvl R H H 0) := by
    intro j hj
    obtain ⟨o1, o2⟩ := str j hj
    have e : B + 5 * cap + 2 * M + 6 + 1 + j = B + 5 * cap + 2 * M + 7 + j := by omega
    rw [e]
    exact ⟨(fr₂.read (by omega) (by omega)).trans o1, (fr₂.read (by omega) (by omega)).trans o2⟩
  have rl : RootLayout37 (w := w) (C + 100) N (B + 1) (B + 5 * cap + 2 * M + 6 + 1) RS RT TB P
      (lvl R H H 0).length np := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩ <;> (try unfold BeyondImp037TreeBuild.Disj37) <;> omega
  have inp₂ : ∀ j (hj : j < μ.length), Holds m₂ (TB + j) (tv j) ∧ tv j < np ∧
      Holds m₂ (P + tv j) μ[j] := fun j hj ↦ by
    obtain ⟨a1, a2, a3⟩ := inp j hj
    exact ⟨(keep₂ _ (by omega) (by omega) (by omega) (by omega)).trans a1, a2,
      (keep₂ _ (by omega) (by omega) (by omega) (by omega)).trans a3⟩
  have rd₂ (x v : ℕ) (l : C + 100 ≤ x) (u : x < C + 181) (n : ¬ (C + 101 ≤ x ∧ x < C + 104))
      (h : Holds mm x v) : Holds m₂ x v := (keep₂ x (by omega) l (by omega) n).trans h

  refine MemSpec.bind (rootScan37_spec (E := C + 100) (μ := μ) (tv := tv) rl str₂
    (fun e he ↦ lt_of_le_of_lt (lvl_pos_le hR hN H H 0 e he) hNw) hμ hμN inp₂
    (rd₂ _ _ (by omega) (by omega) (by omega) e0) g1 g2 g3
    (rd₂ _ _ (by omega) (by omega) (by omega) e6) (rd₂ _ _ (by omega) (by omega) (by omega) e11)
    (rd₂ _ _ (by omega) (by omega) (by omega) e12)
    (rd₂ _ _ (by omega) (by omega) (by omega) e13)) ?_
  rintro c₃ m₃ ⟨-, tgt, sa₃, fr₃, hc₃⟩
  have keep₃ : ∀ x, x < 2 ^ w → C + 116 ≤ x → x < DIR → (x < RS ∨ RS + N ≤ x) →
      (x < RT ∨ RT + N + 2 ≤ x) → m₃ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) :=
    fun x fx l u a b ↦ (fr₃ x fx (by omega) a b).trans (keep₂ x fx (by omega) u (by omega))
  have rd₃ (x v : ℕ) (l : C + 116 ≤ x) (u : x < C + 181) (h : Holds mm x v) : Holds m₃ x v :=
    (keep₃ x (by omega) l (by omega) (by omega) (by omega)).trans h
  have arena₃ : ArenaIn37 m₃ DIR R H DIR (AR + 2 * arenaSz R H H) :=
    (arenaIn37_of_C arC (by omega)).of_same (fun i fi li ui ↦
      (fr₃ i fi (by omega) (by omega) (by omega)).trans (fr₂.read fi (by omega))) (by omega)
  have rt₃ : ∀ t, t ≤ μ.length + 1 → Holds m₃ (RT + t) (cid R H H 0 (tcol μ t)) := by
    intro t ht
    rw [← (rootScan37_cid R H μ 0 t).2]
    exact tgt t (by omega)

  have dlay : DfLay w (C + 116) RT S OR OB Ecap H DIR (AR + 2 * arenaSz R H H) μ.length :=
    ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, h2H⟩, by omega, by omega⟩
  refine MemSpec.bind (diff37_spec dlay hR arena₃ (by omega) rt₃
    (rd₃ _ _ (by omega) (by omega) d2) (rd₃ _ _ (by omega) (by omega) d3)
    (rd₃ _ _ (by omega) (by omega) d4) (rd₃ _ _ (by omega) (by omega) d5)
    (rd₃ _ _ (by omega) (by omega) d6) (rd₃ _ _ (by omega) (by omega) d23)
    (rd₃ _ _ (by omega) (by omega) (hμ ▸ d24)) (rd₃ _ _ (by omega) (by omega) d25)
    (rd₃ _ _ (by omega) (by omega) d26) (rd₃ _ _ (by omega) (by omega) d27)) ?_
  rintro c₄ m₄ ⟨evs, hK₄, fr₄, sa₄, hc₄⟩
  have rd₄ (x v : ℕ) (l : C + 148 ≤ x) (u : x < C + 181) (h : Holds mm x v) : Holds m₄ x v :=
    (fr₄ x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (rd₃ x v (by omega) u h)

  refine MemSpec.bind (rgGlue37_spec (C := C) (by omega) (by omega) hK₄
    (rd₄ _ _ (by omega) (by omega) s7)) ?_
  rintro c₅ m₅ ⟨g148, g174, g162, g175, fr₅, rfl⟩
  have rd₅ (x v : ℕ) (l : C + 148 ≤ x) (u : x < C + 181)
      (n : ¬ (x = C + 148 ∨ x = C + 162 ∨ x = C + 174 ∨ x = C + 175)) (h : Holds mm x v) :
      Holds m₅ x v := (fr₅.read (by omega) n).trans (rd₄ x v l u h)
  have evs₅ : Stream37 m₅ OR OB (targetEvents R H μ) := fun j hj ↦ by
    obtain ⟨o1, o2⟩ := evs j hj
    exact ⟨(fr₅.read (by omega) (by omega)).trans o1, (fr₅.read (by omega) (by omega)).trans o2⟩
  have rlay : RgLay w (C + 148) OR OB a b out Sout (targetEvents R H μ).length mr (Lt R mr μ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hL : (targetEvents R H μ).length / 2 = Lt R mr μ := by omega

  refine MemSpec.mono (regroup37_spec (C := C + 148) hR hpad hm rlay digits (by rw [hK]; exact keys)
    (by omega) evs₅ g148 (rd₅ _ _ (by omega) (by omega) (by omega) s1)
    (rd₅ _ _ (by omega) (by omega) (by omega) s2) (rd₅ _ _ (by omega) (by omega) (by omega) s3)
    (rd₅ _ _ (by omega) (by omega) (by omega) s4) (rd₅ _ _ (by omega) (by omega) (by omega) s5)
    (rd₅ _ _ (by omega) (by omega) (by omega) s6) (rd₅ _ _ (by omega) (by omega) (by omega) s7)
    (hL ▸ g162) (rd₅ _ _ (by omega) (by omega) (by omega) p1)
    (rd₅ _ _ (by omega) (by omega) (by omega) p2) (rd₅ _ _ (by omega) (by omega) (by omega) p3)
    (rd₅ _ _ (by omega) (by omega) (by omega) h0) (rd₅ _ _ (by omega) (by omega) (by omega) h1)
    (rd₅ _ _ (by omega) (by omega) (by omega) h2) g174 g175
    (rd₅ _ _ (by omega) (by omega) (by omega) h5) (rd₅ _ _ (by omega) (by omega) (by omega) h6))
    ?_
  rintro c₆ m₆ ⟨rows, sa₆, fr₆, hc₆⟩
  refine ⟨rows, ?_, ?_⟩
  · intro x fx hW
    unfold ConvW37 at hW
    rcases Nat.lt_or_ge x C with lt | ge
    · rw [sa₆.read fx (Nat.zero_le _) (by omega), fr₅.read fx (by omega),
        sa₄.read fx (Nat.zero_le _) (by omega), sa₃.read fx (Nat.zero_le _) (by omega),
        fr₂.read fx (by omega), sa₁.read fx (Nat.zero_le _) lt]
    · rw [fr₆ x fx (by omega) (by omega) (by omega), fr₅.read fx (by omega),
        fr₄ x fx (by omega) (by omega) (by omega) (by omega), fr₃ x fx (by omega) (by omega)
          (by omega), fr₂.read fx (by omega), kp₁.read fx (by omega) (by omega)]
  · have hTV := totalVisits_le hR hpad hm μ
    rw [hμ] at hTV hc₄
    exact conv37_cost_sum hc₁ hc₃ hq hc₄ hTV hK hc₆

public theorem conv37Core_cost_le {n mr N Ls Lt c : ℕ} (hN : N ≤ n)
    (hmr : mr ≤ 2 ^ Nat.clog 2 (n + 2))
    (h : c ≤ conv37Cost (2 ^ Nat.clog 2 (n + 2)) mr N (Nat.clog 2 (n + 2)) (wordWidth 6 n) Ls Lt) :
    c ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (1 + Ls + Lt)) := by
  have ht := treeBuild37c_cost_ell (n := n) (L := Ls) (le_refl (262 * 2 ^ Nat.clog 2 (n + 2) +
    70 * Ls + Nat.clog 2 (n + 2) * ((40 * Ls + 43) * wordWidth 6 n + 1144 * Ls + 913) + 51))
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
  obtain ⟨l', hl'⟩ : ∃ l', Nat.clog 2 (n + 2) = l' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hp2 : 2 ^ l' < n + 2 := by rw [hl'] at hpred; simpa using hpred
  have hM : 2 ^ Nat.clog 2 (n + 2) < 2 * (n + 2) := by rw [hl', pow_succ]; omega
  have hw : wordWidth 6 n = 6 * Nat.clog 2 (n + 2) := by unfold wordWidth; rfl
  unfold conv37Cost at h
  generalize 262 * 2 ^ Nat.clog 2 (n + 2) + 70 * Ls + Nat.clog 2 (n + 2) *
    ((40 * Ls + 43) * wordWidth 6 n + 1144 * Ls + 913) = T at h ht
  rw [hw] at h
  generalize Nat.clog 2 (n + 2) = l at h ht hM hmr
  generalize 2 ^ l = M at h hM hmr
  have e1 : (40 * Lt + 23) * (6 * l) = 240 * (l * Lt) + 138 * l := by ring
  have e2 : (l + 1) ^ 2 * (1 + Ls + Lt) = (l + 1) ^ 2 + (l + 1) ^ 2 * Ls + (l + 1) ^ 2 * Lt := by
    ring
  have e3 : (l + 1) ^ 2 * (Ls + 1) = (l + 1) ^ 2 * Ls + (l + 1) ^ 2 := by ring
  rw [e1] at h
  rw [e2]
  rw [e3] at ht
  have hP : l + 1 ≤ (l + 1) ^ 2 := by nlinarith
  have a1 : l * Lt ≤ (l + 1) ^ 2 * Lt := Nat.mul_le_mul_right _ (by omega)
  have a2 : Ls ≤ (l + 1) ^ 2 * Ls := Nat.le_mul_of_pos_left _ (by positivity)
  have a3 : Lt ≤ (l + 1) ^ 2 * Lt := Nat.le_mul_of_pos_left _ (by positivity)
  generalize (l + 1) ^ 2 = Q at *
  generalize Q * Ls = A at *
  generalize Q * Lt = B at *
  generalize l * Lt = X at *
  omega

end Core

section Selected

variable {n : ℕ}

public theorem tRows_length (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (mr : ℕ) :
    (tRows R H μ mr).length = mr := by simp [tRows]

public theorem tRows_getElem (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (mr i : ℕ)
    (hi : i < (tRows R H μ mr).length) : (tRows R H μ mr)[i] = targetRuns R H μ i := by
  simp [tRows]

set_option maxHeartbeats 400000 in

public theorem conv37Core_runs {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
    {p : Fin L.count} {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {I : Finset (Fin n)}
    {rowIn : Fin n → List (ℕ × ℕ)} {Ssrc N0 : ℕ}
    {C HS HL ET EI ilo ihi DIR W0 AR cap U Z TB P RS RT S OR OB Ecap a b out Sout : ℕ}
    {mm : Mem (wordWidth 96 n)}
    (sel : BeyondImp037Select.Select37Out L p I rowIn Ssrc N0 mm)
    (hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (tw : PositionWords TB ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) mm)
    (pos : ∀ x ∈ pieceGround74 ctx L p,
      Holds mm (P + x) (localRank so (pieceGround74 ctx L p) x))
    (lay : ConvLay37 (w := wordWidth 96 n) C (BeyondImp037Select.sd37 n) HS HL ET EI ilo ihi DIR
      W0 AR cap (cs33 L I).length (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) Z
      (pieceGround74 ctx L p).card TB P n RS RT S OR OB Ecap a b out Sout
      (selRows (cs33 L I) rowIn) (selPtr37 L p rowIn Ssrc I))
    (hcap : 2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 1 ≤ cap)
    (hU : 2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 2 ≤ U)
    (room : U * U * (2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 1) ≤ 2 ^ wordWidth 6 n)
    (hEcap : 2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ Ecap)
    (keys : (I.card + 1) * (2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v + 1) ≤ 2 ^ wordWidth 6 n)
    (ctl : ConvCtl37 mm C (BeyondImp037Select.sd37 n) HS HL ET EI DIR W0 AR cap (cs33 L I).length
      (2 ^ Nat.clog 2 (n + 2)) (Nat.clog 2 (n + 2)) U (wordWidth 6 n) (pieceGround74 ctx L p).card
      RS RT TB P S OR OB a b out Sout) :
    MemSpec (conv37Core C) mm fun c m' ↦
      RowList74 m' Sout (tRows (selRows (cs33 L I) rowIn) (Nat.clog 2 (n + 2))
        (tgtList so ta (pieceGround74 ctx L p)) (cs33 L I).length) ∧
      (∀ i (hi : i < (cs33 L I).length),
        RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f (cs33 L I)[i])
          (targetRuns (selRows (cs33 L I) rowIn) (Nat.clog 2 (n + 2))
            (tgtList so ta (pieceGround74 ctx L p)) i)) ∧
      FrameOn (ConvW37 C DIR AR (Nat.clog 2 (n + 2)) RS (pieceGround74 ctx L p).card RT S OR OB
        Ecap a out Sout (cs33 L I).length (selRows (cs33 L I) rowIn)) mm m' ∧
      c ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 *
        (1 + ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v)) := by
  classical
  have cardI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hlen : (cs33 L I).length = I.card := BeyondImp037ConvMath.cs33_length L I
  have hH : I.card ≤ 2 ^ Nat.clog 2 (n + 2) := by omega
  obtain ⟨hok, hLs, hLt, -, -, -, -⟩ :=
    conv37_math ctx L j p f so ta I rowIn (Nat.clog 2 (n + 2)) hH hcan hloc
  have hR : ∀ i, CanonicalRuns (selRows (cs33 L I) rowIn i) :=
    selRows_canonical fun v hv ↦ (hcan v ((mem_cs33 L I v).mp hv)).1
  have hN : ∀ i, ∀ r ∈ selRows (cs33 L I) rowIn i, r.2 ≤ (pieceGround74 ctx L p).card := by
    intro i r hr
    by_cases hi : i < (cs33 L I).length
    · rw [selRows_of_lt _ _ hi] at hr
      exact (hcan _ ((mem_cs33 L I _).mp (List.getElem_mem hi))).2 r hr
    · rw [selRows_pad _ _ i (by omega)] at hr
      simp at hr
  obtain ⟨hμ, hμN, inp⟩ := rootTarget_inputs (so := so) tw pos
  have hww : wordWidth 6 n ≤ wordWidth 96 n := by
    unfold wordWidth; exact Nat.mul_le_mul_right _ (by norm_num)
  refine MemSpec.mono (conv37Core_spec (tv := fun j ↦ ((restrictOrder ta
      (pieceGround74 ctx L p)).map Fin.val).getD j 0) lay
    (Nat.clog_pos (by norm_num) (by omega)) rfl (by rw [hLs]; exact hcap) hR hN
    (selRows_pad _ _) (by rw [hLs]; exact hU) (by rw [hLs]; exact room) hww
    (by rw [hLt]; exact hEcap) (by rw [hLt, hlen]; exact keys)
    (leaf37_dir_of_select sel) hμ hμN inp ctl) ?_
  rintro c m' ⟨rows, fr, hc⟩
  refine ⟨rows, hok, fr, ?_⟩
  rw [← hLs, ← hLt]
  exact conv37Core_cost_le cardG (by omega) hc

end Selected

end BeyondImp037ConvEnd

#print axioms BeyondImp037ConvEnd.arenaOk37_iff
#print axioms BeyondImp037ConvEnd.arenaIn37_of_C
#print axioms BeyondImp037ConvEnd.decode37_spec_frame
#print axioms BeyondImp037ConvEnd.rsGlue37_spec
#print axioms BeyondImp037ConvEnd.rgGlue37_spec
#print axioms BeyondImp037ConvEnd.conv37_cost_sum
#print axioms BeyondImp037ConvEnd.conv37Core_spec
#print axioms BeyondImp037ConvEnd.conv37Core_cost_le
#print axioms BeyondImp037ConvEnd.tRows_length
#print axioms BeyondImp037ConvEnd.tRows_getElem
#print axioms BeyondImp037ConvEnd.conv37Core_runs
