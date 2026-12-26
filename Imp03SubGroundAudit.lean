module

public import Imp03ConversionAudit

namespace ImproveAudit

open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

public structure SubGround (lam mu : ℕ → α) (N N' : ℕ) (pos : α → ℕ) : Prop where
  pos_mu : ∀ j < N', pos (mu j) = j
  lam_inj : ∀ i i', i < N → i' < N → lam i = lam i' → i = i'
  pos_lam : ∀ i < N, pos (lam i) < N' → mu (pos (lam i)) = lam i
  mu_in : ∀ j < N', ∃ i < N, lam i = mu j

@[expose] public def keptExc (lam : ℕ → α) (N N' : ℕ) (pos : α → ℕ) (pr : α → α) (S : Finset α) :
    Finset ℕ :=
  (excPos lam N pr S).filter (fun i => pos (lam i) < N')

public theorem excPos_remap_sub {lam mu : ℕ → α} {N N' : ℕ} {pos : α → ℕ}
    (g : SubGround lam mu N N' pos) (pr : α → α) (S : Finset α) :
    (keptExc lam N N' pos pr S).image (fun i => pos (lam i)) = excPos mu N' pr S := by
  ext j
  simp only [keptExc, mem_image, excPos, posSet, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨⟨hi, he⟩, hk⟩, rfl⟩
    exact ⟨hk, (g.pos_lam i hi hk).symm ▸ he⟩
  · rintro ⟨hj, he⟩
    obtain ⟨i, hi, hlam⟩ := g.mu_in j hj
    refine ⟨i, ⟨⟨hi, hlam ▸ he⟩, ?_⟩, ?_⟩
    · rw [hlam, g.pos_mu j hj]; exact hj
    · rw [hlam, g.pos_mu j hj]

omit [DecidableEq α] in
public theorem pos_lam_injOn_sub {lam mu : ℕ → α} {N N' : ℕ} {pos : α → ℕ}
    (g : SubGround lam mu N N' pos) {i i' : ℕ} (hi : i < N) (hi' : i' < N)
    (hk : pos (lam i) < N') (hk' : pos (lam i') < N') (h : pos (lam i) = pos (lam i')) : i = i' := by
  apply g.lam_inj i i' hi hi'
  rw [← g.pos_lam i hi hk, ← g.pos_lam i' hi' hk', h]

public theorem card_excPos_sub_le {lam mu : ℕ → α} {N N' : ℕ} {pos : α → ℕ}
    (g : SubGround lam mu N N' pos) (pr : α → α) (S : Finset α) :
    (excPos mu N' pr S).card ≤ (excPos lam N pr S).card := by
  rw [← excPos_remap_sub g pr S]
  exact card_image_le.trans (card_le_card (filter_subset _ _))

public theorem conversion_exact_sub {lam mu : ℕ → α} {N N' : ℕ} {pos : α → ℕ}
    (g : SubGround lam mu N N' pos) (pr : α → α) (S : Finset α) (X : Finset ℕ)
    (hX : bd X = bd (predPos lam N pr S) ∆ bd (exactPos lam N S)) :
    oddPart ((bd (predPos mu N' pr S)).toList ++
        ((X.filter (fun i => pos (lam i) < N')).toList.map (fun i => pos (lam i))).flatMap
          (fun e => [e, e + 1])) =
      bd (exactPos mu N' S) := by
  have hXe := excPos_unique hX
  subst hXe
  apply conversion_exact
  · refine List.Nodup.map_on (fun i hi i' hi' h => ?_) (nodup_toList _)
    have hi2 := mem_filter.mp (mem_toList.mp hi)
    have hi2' := mem_filter.mp (mem_toList.mp hi')
    exact pos_lam_injOn_sub g (mem_range.mp (posSet_subset _ _ _ hi2.1))
      (mem_range.mp (posSet_subset _ _ _ hi2'.1)) hi2.2 hi2'.2 h
  · rw [← excPos_remap_sub g]
    ext j
    simp [List.mem_map, mem_image, keptExc]

#print axioms excPos_remap_sub
#print axioms card_excPos_sub_le
#print axioms conversion_exact_sub

end ImproveAudit
