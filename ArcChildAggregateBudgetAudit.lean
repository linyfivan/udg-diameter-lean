module

public import ArcChildFieldAggregateAudit

namespace BaselineAudit

@[expose] public def arcChainSizeBound (k : ℕ) : ℕ :=
  let digits := Nat.clog 2 (2 * k + 1)
  (2 * k + 1 + k * (1 + 2 * digits * 2)) * (digits + 1)

public theorem arcChainSizeBound_mono : Monotone arcChainSizeBound := by
  intro a b le
  have cuts := Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 1
  have digits := Nat.clog_mono_right 2 cuts
  have replication := Nat.add_le_add_left (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 digits)) 1
  exact Nat.mul_le_mul (Nat.add_le_add cuts (Nat.mul_le_mul le replication))
    (Nat.add_le_add_right digits 1)

private theorem arcFieldPieceCount_getD (f : Option (List (ℝ × (ℝ × ℝ)))) :
    arcFieldPieceCount f = (f.getD []).length := by
  cases f <;> rfl

public theorem aggregateArcChildFields_size {I : Type*}
    (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (children : Finset I) (fields : I → Option (List (ℝ × (ℝ × ℝ)))) (value : I → ℝ → WithTop ℝ)
    (sound : ∀ i ∈ children, arcFieldRepresents R lo hi (fields i) (value i)) :
    arcFieldPieceCount (aggregateArcChildFields wantMin R lo hi children fields) ≤
      arcChainSizeBound (∑ i ∈ children, arcFieldPieceCount (fields i)) := by
  classical
  let finite := children.filter (fun i ↦ (fields i).isSome)
  have realize (i : I) : ∃ g : ℝ → ℝ, i ∈ finite → Continuous g ∧
      arcEndListValid (representsLowerHeight R g) lo hi ((fields i).getD []) := by
    by_cases mem : i ∈ finite
    · obtain ⟨original, tag⟩ := Finset.mem_filter.mp mem
      have valid := sound i original
      cases eq : fields i with
      | none => exact False.elim (by simp [eq] at tag)
      | some ps =>
        rw [eq] at valid
        obtain ⟨g, cg, chain, _⟩ := valid
        exact ⟨g, fun _ ↦ ⟨cg, by simpa [eq] using chain⟩⟩
    · exact ⟨fun _ ↦ 0, fun inside ↦ False.elim (mem inside)⟩
  choose g cert using realize
  change arcFieldPieceCount (if finite.Nonempty ∧ (wantMin = true ∨ finite = children) then
    some (finiteArcChainEnvelope wantMin R lo hi finite (fun i ↦ (fields i).getD [])) else none) ≤ _
  by_cases needed : finite.Nonempty ∧ (wantMin = true ∨ finite = children)
  · have result := (finiteArcChainEnvelope_spec wantMin R lo hi positive finite needed.1
      (fun i ↦ (fields i).getD []) g (fun i mem ↦ (cert i mem).1) (fun i mem ↦ (cert i mem).2)).2
    have count : (∑ i ∈ finite, ((fields i).getD []).length) ≤
        ∑ i ∈ children, arcFieldPieceCount (fields i) := by
      simp only [← arcFieldPieceCount_getD, finite, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact Nat.zero_le _
    rw [ite_eq_left needed]
    exact result.trans (arcChainSizeBound_mono count)
  · rw [ite_eq_right needed]
    exact Nat.zero_le _

public theorem arcChainSizeBound_le {k digits : ℕ}
    (enough : Nat.clog 2 (2 * k + 1) ≤ digits) :
    arcChainSizeBound k ≤ 4 * (digits + 1)^2 * (k + 1) := by
  have first : 2 * k + 1 + k * (1 + 2 * digits * 2) ≤ 4 * (digits + 1) * (k + 1) := by
    rw [show 2 * k + 1 + k * (1 + 2 * digits * 2) = 4 * digits * k + 3 * k + 1 by ring,
      show 4 * (digits + 1) * (k + 1) = 4 * digits * k + 4 * digits + 4 * k + 4 by ring]
    omega
  have rep := Nat.mul_le_mul_left k
    (Nat.add_le_add_left (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 enough)) 1)
  calc
    _ ≤ (2 * k + 1 + k * (1 + 2 * digits * 2)) * (digits + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_left rep _) (Nat.add_le_add_right enough 1)
    _ ≤ (4 * (digits + 1) * (k + 1)) * (digits + 1) := Nat.mul_le_mul_right _ first
    _ = _ := by ring

#print axioms arcChainSizeBound_le

#print axioms arcChainSizeBound_mono
#print axioms aggregateArcChildFields_size

end BaselineAudit
